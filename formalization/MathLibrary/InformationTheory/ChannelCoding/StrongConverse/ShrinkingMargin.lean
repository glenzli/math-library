import MathLibrary.InformationTheory.ChannelCoding.StrongConverse.StrongBound
import Mathlib.Data.Real.Sqrt

/-!
# A shrinking excess rate and the critical square-root scale
-/

open scoped BigOperators ENNReal Topology
open Classical Filter

namespace MathLibrary.InformationTheory.ChannelCoding

open BlockCoding

noncomputable section

variable {α β : Type*} [Fintype α] [Fintype β] [Nonempty α]

theorem ChannelCode.shrinking_gap_bound {n M : ℕ} [NeZero M] (C : ChannelCode α β n M)
    (W : α → PMF β) (p : PMF α)
    (hopt : mutualInformation (channelJoint p W) = channelCapacity W)
    (hn : 0 < n) (r : ℝ) (hr : 0 < r) (hRate : channelCapacity W + r ≤ C.rate) :
    C.successProbability W ≤ 4 * referenceVarianceMaximum W (p.bind W) / ((n:ℝ) * r^2) +
      (2:ℝ)^(-(n:ℝ)*r/2) := by
  have h := C.strong_converse_bound W p hopt hn (r/2) (by positivity)
    (by linarith)
  have hnr : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have hfirst : referenceVarianceMaximum W (p.bind W) / ((n:ℝ) * (r/2)^2) =
      4 * referenceVarianceMaximum W (p.bind W) / ((n:ℝ) * r^2) := by
    field_simp [hnr.ne', hr.ne']
    ring
  rw [hfirst, ← mul_div_assoc] at h
  exact h

theorem rate_margin_linear_growth (r : ℕ → ℝ) (hr : ∀ n, 0 < r n)
    (hrZero : Tendsto r atTop (𝓝 0))
    (hQuad : Tendsto (fun n : ℕ => (n:ℝ) * (r n)^2) atTop atTop) :
    Tendsto (fun n : ℕ => (n:ℝ) * r n) atTop atTop := by
  refine tendsto_atTop.2 fun b => ?_
  filter_upwards [hrZero.eventually (Iic_mem_nhds (by norm_num : (0:ℝ) < 1)),
    (tendsto_atTop.1 hQuad) b] with n hsmall hlarge
  refine hlarge.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg n))
  nlinarith [mul_nonneg (hr n).le (sub_nonneg.mpr hsmall)]

/-- Math Workspace anchor: #h-394e2604296d0e8f

The same finite bound forces error to one at a vanishing excess rate whose
squared size times the blocklength diverges. -/
theorem strong_converse_shrinking_gap (M : ℕ → ℕ) (hM : ∀ n, 0 < M n)
    (C : ∀ n, ChannelCode α β n (M n)) (W : α → PMF β)
    (r : ℕ → ℝ) (hr : ∀ n, 0 < r n) (hrZero : Tendsto r atTop (𝓝 0))
    (hQuad : Tendsto (fun n : ℕ => (n:ℝ) * (r n)^2) atTop atTop)
    (hRate : ∀ᶠ n in atTop, channelCapacity W + r n ≤ (C n).rate) :
    Tendsto (successSequence M hM C W) atTop (𝓝 0) ∧
      Tendsto (averageErrorSequence M hM C W) atTop (𝓝 1) ∧
      Tendsto (maximumErrorSequence M hM C W) atTop (𝓝 1) := by
  obtain ⟨p, hp⟩ := channelCapacity_attained W
  have hLinear := rate_margin_linear_growth r hr hrZero hQuad
  have hHalfQuad : Tendsto (fun n : ℕ => (n:ℝ) * (r n / 2)^2) atTop atTop := by
    convert hQuad.atTop_mul_const (show (0:ℝ) < 1/4 by norm_num) using 1
    ext n
    ring
  have hHalfLinear : Tendsto (fun n : ℕ => (n:ℝ) * (r n / 2)) atTop atTop := by
    convert hLinear.atTop_mul_const (show (0:ℝ) < 1/2 by norm_num) using 1
    ext n
    ring
  have hHalfRate : ∀ᶠ n in atTop, channelCapacity W + 2 * (r n / 2) ≤ (C n).rate := by
    filter_upwards [hRate] with n hn
    linarith only [hn]
  have hs := strong_converse_with_margins M hM C W p hp (fun n => r n / 2)
    (Eventually.of_forall fun n => by have := hr n; positivity) hHalfRate hHalfQuad hHalfLinear
  exact ⟨hs, error_sequences_of_vanishing_success M hM C W hs⟩

/-- Critical excess rate. The value at zero is irrelevant to the asymptotic bound. -/
def criticalMargin (n : ℕ) : ℝ := (Real.sqrt (n:ℝ))⁻¹

theorem criticalMargin_positive {n : ℕ} (hn : 0 < n) : 0 < criticalMargin n :=
  inv_pos.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn))

theorem criticalMargin_squared_scale {n : ℕ} (hn : 0 < n) :
    (n:ℝ) * (criticalMargin n)^2 = 1 := by
  rw [criticalMargin, inv_pow, Real.sq_sqrt (Nat.cast_nonneg n),
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hn.ne')]

theorem criticalMargin_linear_scale (n : ℕ) :
    (n:ℝ) * criticalMargin n = Real.sqrt (n:ℝ) := by
  by_cases hn : n = 0
  · simp [hn, criticalMargin]
  have hn' : 0 < Real.sqrt (n:ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))
  rw [criticalMargin, ← div_eq_mul_inv]
  apply (div_eq_iff hn'.ne').2
  rw [← pow_two, Real.sq_sqrt (Nat.cast_nonneg n)]

theorem critical_gap_positive_variance_bound_does_not_vanish (V : ℝ) (hV : 0 < V) :
    ¬ Tendsto (fun n : ℕ => 4*V / ((n:ℝ)*(criticalMargin n)^2) +
      (2:ℝ)^(-(n:ℝ)*criticalMargin n/2)) atTop (𝓝 0) := by
  intro h
  have hlower : ∀ᶠ n : ℕ in atTop, 4*V ≤ 4*V / ((n:ℝ)*(criticalMargin n)^2) +
      (2:ℝ)^(-(n:ℝ)*criticalMargin n/2) := by
    filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
    rw [criticalMargin_squared_scale hn, div_one]
    exact le_add_of_nonneg_right (by positivity)
  have hlim : 4*V ≤ 0 := le_of_tendsto_of_tendsto tendsto_const_nhds h hlower
  linarith

theorem critical_gap_zero_variance (M : ℕ → ℕ) (hM : ∀ n, 0 < M n)
    (C : ∀ n, ChannelCode α β n (M n)) (W : α → PMF β) (p : PMF α)
    (hp : mutualInformation (channelJoint p W) = channelCapacity W)
    (hV : referenceVarianceMaximum W (p.bind W) = 0)
    (hRate : ∀ᶠ n in atTop, channelCapacity W + criticalMargin n ≤ (C n).rate) :
    Tendsto (averageErrorSequence M hM C W) atTop (𝓝 1) := by
  have hSqrt : Tendsto (fun n : ℕ => Real.sqrt (n:ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hDecay : Tendsto (fun n : ℕ => (2:ℝ)^(-(n:ℝ)*criticalMargin n/2)) atTop (𝓝 0) := by
    have h := binaryDecay_tendsto_zero _ (hSqrt.atTop_mul_const (show (0:ℝ) < 1/2 by norm_num))
    simpa only [neg_mul, criticalMargin_linear_scale, mul_one_div, neg_div] using h
  have hs : Tendsto (successSequence M hM C W) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall (fun n => ?_)) ?_ hDecay
    · letI : NeZero (M n) := ⟨(hM n).ne'⟩
      exact eventProb_nonneg _ _
    · filter_upwards [eventually_ge_atTop (1:ℕ), hRate] with n hn hr
      letI : NeZero (M n) := ⟨(hM n).ne'⟩
      simpa only [hV, mul_zero, zero_div, zero_add] using
        (C n).shrinking_gap_bound W p hp hn _ (criticalMargin_positive hn) hr
  exact (error_sequences_of_vanishing_success M hM C W hs).1

end

end MathLibrary.InformationTheory.ChannelCoding
