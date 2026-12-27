import MathLibrary.Analysis.MetricCurveLength
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

namespace MathLibrary.Analysis.HasIntervalIntegralControlOn

open Set Filter MeasureTheory
open scoped NNReal Topology

variable {X : Type*} [PseudoMetricSpace X] {γ : ℝ → X} {g : ℝ → ℝ} {a b : ℝ}

/-- Composing a curve with a Lipschitz map scales its interval-integral control by the
Lipschitz constant. -/
theorem comp_lipschitzWith {Y : Type*} [PseudoMetricSpace Y] {φ : X → Y} {K : ℝ≥0}
    (h : HasIntervalIntegralControlOn γ a b g) (hφ : LipschitzWith K φ) :
    HasIntervalIntegralControlOn (φ ∘ γ) a b (fun t => (K : ℝ) * g t) := by
  refine ⟨h.integrable.const_mul (K : ℝ), ?_, ?_⟩
  · filter_upwards [h.nonneg] with t ht
    exact mul_nonneg K.2 ht
  · intro s t hs ht hst
    rw [intervalIntegral.integral_const_mul]
    exact (hφ.dist_le_mul (γ s) (γ t)).trans (mul_le_mul_of_nonneg_left (h.dist_le hs ht hst) K.2)

/-- A real Lipschitz observable along a curve satisfying interval-integral control is
differentiable almost everywhere in the interior. The original control times the
Lipschitz constant bounds the absolute derivative. -/
theorem ae_deriv_comp_lipschitzWith_le {φ : X → ℝ} {K : ℝ≥0}
    (h : HasIntervalIntegralControlOn γ a b g) (hφ : LipschitzWith K φ) :
    ∀ᵐ t ∂volume.restrict (Ioo a b),
      HasDerivAt (φ ∘ γ) (deriv (φ ∘ γ) t) t ∧ |deriv (φ ∘ γ) t| ≤ (K : ℝ) * g t := by
  rw [ae_restrict_iff' measurableSet_Ioo]
  by_cases hab : a ≤ b
  · let u := φ ∘ γ
    let control (t : ℝ) := (K : ℝ) * g t
    have hComp : HasIntervalIntegralControlOn u a b control := h.comp_lipschitzWith hφ
    have hInt (s : ℝ) (hs : s ∈ Icc a b) : IntervalIntegrable control volume a s := by
      refine hComp.integrable.mono_set ?_
      rw [uIcc_of_le hs.1, uIcc_of_le hab]
      exact Icc_subset_Icc_right hs.2
    filter_upwards [(hComp.absolutelyContinuousOnInterval hab).ae_differentiableAt,
      hComp.integrable.ae_hasDerivAt_integral] with t hDiff hPrimitive
    intro ht
    have htClosed : t ∈ Icc a b := ⟨ht.1.le, ht.2.le⟩
    have htUnordered : t ∈ uIcc a b := by rwa [uIcc_of_le hab]
    have hDeriv : HasDerivAt u (deriv u t) t := (hDiff htUnordered).hasDerivAt
    have hPrimitiveDeriv : HasDerivAt (fun s => ∫ r in a..s, control r) (control t) t :=
      hPrimitive htUnordered a left_mem_uIcc
    refine ⟨hDeriv, le_of_tendsto_of_tendsto hDeriv.tendsto_slope_zero_right.abs
      hPrimitiveDeriv.tendsto_slope_zero_right ?_⟩
    have hSmall : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), r < b - t :=
      nhdsWithin_le_nhds (gt_mem_nhds (sub_pos.mpr ht.2))
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ)), hSmall] with r hr hrSmall
    have hrPos : 0 < r := hr
    have htr : t + r ∈ Icc a b := ⟨by linarith [ht.1], by linarith⟩
    have hChord := hComp.dist_le htClosed htr (by linarith : t ≤ t + r)
    rw [dist_comm, Real.dist_eq] at hChord
    simp only [smul_eq_mul, abs_mul, abs_of_nonneg (inv_nonneg.mpr hrPos.le),
      intervalIntegral.integral_interval_sub_left (hInt (t + r) htr) (hInt t htClosed)]
    exact mul_le_mul_of_nonneg_left hChord (inv_nonneg.mpr hrPos.le)
  · exact Eventually.of_forall fun t ht => (hab (ht.1.le.trans ht.2.le)).elim

end MathLibrary.Analysis.HasIntervalIntegralControlOn
