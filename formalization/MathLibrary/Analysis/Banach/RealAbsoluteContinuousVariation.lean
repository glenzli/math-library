import MathLibrary.Analysis.MetricSpeedLength

namespace MathLibrary.Analysis

open Filter MeasureTheory Set
open scoped ENNReal Topology

/-- The extended variation of a real absolutely continuous function on a closed
interval is the interval integral of the absolute value of its derivative.

Math Workspace anchor: h-34d29645737852e3 The Banach indicatrix formula and its absolutely continuous case.
-/
theorem real_eVariationOn_eq_integral_abs_deriv {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : AbsolutelyContinuousOnInterval f a b) :
    eVariationOn f (Icc a b) = ENNReal.ofReal (∫ x in a..b, |deriv f x|) := by
  have hControl : HasIntervalIntegralControlOn f a b (fun x => |deriv f x|) := by
    refine ⟨hf.intervalIntegrable_deriv.abs, Filter.Eventually.of_forall fun x => abs_nonneg _, ?_⟩
    intro s t hs ht hst
    have hSub : uIcc s t ⊆ uIcc a b := by
      rw [uIcc_of_le hst, uIcc_of_le hab]
      exact Icc_subset_Icc hs.1 ht.2
    rw [Real.dist_eq, abs_sub_comm, ← (hf.mono hSub).integral_deriv_eq_sub]
    exact intervalIntegral.abs_integral_le_integral_abs hst
  have hSpeed : ∀ᵐ t ∂volume.restrict (Ioo a b),
      Tendsto (fun r : ℝ => dist (f (t + r)) (f t) / |r|)
        (𝓝[{r : ℝ | r ≠ 0 ∧ t + r ∈ Icc a b}] 0) (𝓝 |deriv f t|) := by
    rw [ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [hf.ae_differentiableAt] with t hDiff
    intro ht
    have htUnordered : t ∈ uIcc a b := by
      rw [uIcc_of_le hab]
      exact ⟨ht.1.le, ht.2.le⟩
    have hDeriv : HasDerivAt f (deriv f t) t := (hDiff htUnordered).hasDerivAt
    have hSlope : Tendsto (fun r : ℝ => (f (t + r) - f t) / r) (𝓝[≠] 0) (𝓝 (deriv f t)) := by
      simpa only [smul_eq_mul, div_eq_mul_inv, mul_comm] using hDeriv.tendsto_slope_zero
    have hRestrict : 𝓝[{r : ℝ | r ≠ 0 ∧ t + r ∈ Icc a b}] 0 ≤ 𝓝[≠] (0 : ℝ) :=
      nhdsWithin_mono _ fun _ hr => hr.1
    simpa only [Real.dist_eq, abs_div] using hSlope.abs.mono_left hRestrict
  exact hControl.eVariationOn_eq_integral_of_ae_metric_speed hSpeed
    (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab

end MathLibrary.Analysis
