import MathLibrary.Analysis.MetricCurveLength
import Mathlib.Analysis.Calculus.Deriv.Slope

namespace MathLibrary.Analysis

open Filter MeasureTheory Set
open scoped Topology

/-- At an interior time, differentiability of the control primitive gives an upper
bound on the two-sided distance quotient. Scalar readouts whose absolute derivatives
have the control value as their least upper bound give the matching lower bound. -/
theorem metric_distance_quotient_tendsto_from_readouts {X ι : Type*} [PseudoMetricSpace X]
    {γ : ℝ → X} {m : ℝ → ℝ} {a b t : ℝ} (ht : t ∈ Ioo a b)
    (hControl : HasIntervalIntegralControlOn γ a b m)
    (hPrimitive : HasDerivAt (fun s => ∫ r in a..s, m r) (m t) t)
    (u : ι → ℝ → ℝ) (d : ι → ℝ)
    (hReadout : ∀ i, ∀ s ∈ Icc a b, |u i s - u i t| ≤ dist (γ s) (γ t))
    (hDeriv : ∀ i, HasDerivAt (u i) (d i) t)
    (hSup : IsLUB (range fun i => |d i|) (m t)) :
    Tendsto (fun h : ℝ => dist (γ (t + h)) (γ t) / |h|)
      (𝓝[{h : ℝ | h ≠ 0 ∧ t + h ∈ Icc a b}] 0) (𝓝 (m t)) := by
  let F (s : ℝ) := ∫ r in a..s, m r
  let admissible := {h : ℝ | h ≠ 0 ∧ t + h ∈ Icc a b}
  let l := 𝓝[admissible] (0 : ℝ)
  let q (h : ℝ) := dist (γ (t + h)) (γ t) / |h|
  change Tendsto q l (𝓝 (m t))
  have hAdmissible : ∀ᶠ h in l, h ∈ admissible := self_mem_nhdsWithin
  have hRestrict : l ≤ 𝓝[≠] (0 : ℝ) := nhdsWithin_mono _ fun _ hh => hh.1
  have signedSlopeLimit {f : ℝ → ℝ} {c : ℝ} (hf : HasDerivAt f c t) :
      Tendsto (fun h : ℝ => (f (t + h) - f t) / h) l (𝓝 c) := by
    simpa only [smul_eq_mul, div_eq_mul_inv, mul_comm] using hf.tendsto_slope_zero.mono_left hRestrict
  have hSlopeF : Tendsto (fun h : ℝ => (F (t + h) - F t) / h) l (𝓝 (m t)) :=
    signedSlopeLimit hPrimitive
  have htIcc : t ∈ Icc a b := ⟨ht.1.le, ht.2.le⟩
  have hab : a ≤ b := htIcc.1.trans htIcc.2
  have intTo {s : ℝ} (hs : s ∈ Icc a b) : IntervalIntegrable m volume a s := by
    apply hControl.integrable.mono_set
    rw [uIcc_of_le hs.1, uIcc_of_le hab]
    exact Icc_subset_Icc_right hs.2
  have hUpper : ∀ᶠ h in l, q h ≤ (F (t + h) - F t) / h := by
    filter_upwards [hAdmissible] with h hh
    obtain ⟨hne, hs⟩ := hh
    rcases lt_or_gt_of_ne hne with hneg | hpos
    · have hChord := hControl.dist_le hs htIcc (show t + h ≤ t by linarith)
      have hIntegral : F t - F (t + h) = ∫ r in t + h..t, m r :=
        intervalIntegral.integral_interval_sub_left (intTo htIcc) (intTo hs)
      rw [← hIntegral] at hChord
      calc
        q h ≤ (F t - F (t + h)) / (-h) := by
          change dist (γ (t + h)) (γ t) / |h| ≤ _
          rw [abs_of_neg hneg]
          exact div_le_div_of_nonneg_right hChord (neg_nonneg.mpr hneg.le)
        _ = _ := by rw [div_neg, ← neg_div, neg_sub]
    · have hChord := hControl.dist_le htIcc hs (show t ≤ t + h by linarith)
      have hIntegral : F (t + h) - F t = ∫ r in t..t + h, m r :=
        intervalIntegral.integral_interval_sub_left (intTo hs) (intTo htIcc)
      rw [dist_comm, ← hIntegral] at hChord
      change dist (γ (t + h)) (γ t) / |h| ≤ _
      rw [abs_of_pos hpos]
      exact div_le_div_of_nonneg_right hChord hpos.le
  refine tendsto_order.mpr ⟨?_, ?_⟩
  · intro c hc
    obtain ⟨_, ⟨i, rfl⟩, hi, _⟩ := hSup.exists_between hc
    have hSlope : Tendsto (fun h : ℝ => |(u i (t + h) - u i t) / h|) l (𝓝 |d i|) :=
      (signedSlopeLimit (hDeriv i)).abs
    have hBelow := (tendsto_order.mp hSlope).1 c hi
    filter_upwards [hAdmissible, hBelow] with h hh hlt
    have hLe : |(u i (t + h) - u i t) / h| ≤ q h := by
      rw [abs_div]
      exact div_le_div_of_nonneg_right (hReadout i _ hh.2) (abs_nonneg _)
    exact hlt.trans_le hLe
  · intro c hc
    have hAbove := (tendsto_order.mp hSlopeF).2 c hc
    filter_upwards [hUpper, hAbove] with h hle hlt
    exact hle.trans_lt hlt

end MathLibrary.Analysis
