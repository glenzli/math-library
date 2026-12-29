import MathLibrary.GeometricMeasureTheory.CompactTransportPlanFlatBounds.CompactTransportCurrentCore
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution

/-! # Smoothing compactly supported bounded Lipschitz tests -/

open ContinuousLinearMap MeasureTheory Metric Set
open scoped ContDiff Convolution NNReal

noncomputable section

namespace MathLibrary.GeometricMeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Mollification by a nonnegative, normalized smooth kernel preserves the
unit bound and the Lipschitz constant, and gives uniform approximation by
genuine smooth compactly supported tests. -/
theorem exists_euclideanZeroTest_of_bounded_lipschitz {L : ℝ≥0} {g : E → ℝ}
    (hSupport : HasCompactSupport g) (hLip : LipschitzWith L g) (hUnit : ∀ x, |g x| ≤ 1)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ φ : EuclideanZeroTest E,
      (∀ x, |φ x| ≤ 1) ∧ (∀ x, ‖fderiv ℝ (φ : E → ℝ) x‖ ≤ (L : ℝ)) ∧
        ∀ x, |φ x - g x| ≤ δ := by
  borelize E
  let μ : Measure E := Measure.addHaar
  letI : μ.IsAddHaarMeasure := inferInstance
  let r := δ / ((L : ℝ) + 1)
  have hDen : 0 < (L : ℝ) + 1 := by positivity
  have hr : 0 < r := div_pos hδ hDen
  have hRadius : (L : ℝ) * r ≤ δ := calc
    _ ≤ ((L : ℝ) + 1) * r := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hr.le
    _ = δ := by rw [mul_comm]; exact div_mul_cancel₀ δ hDen.ne'
  let bump : ContDiffBump (0 : E) := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  let k := bump.normed μ
  let f := k ⋆[lsmul ℝ ℝ, μ] g
  have hKernel (t : E) : 0 ≤ k t := bump.nonneg_normed t
  have hMass : (∫ t, k t ∂μ) = 1 := bump.integral_normed
  have hKernelInt : Integrable k μ := bump.integrable_normed
  have hSmooth : ContDiff ℝ ∞ f :=
    bump.hasCompactSupport_normed.contDiff_convolution_left _ bump.contDiff_normed
      (hLip.continuous.locallyIntegrable (μ := μ))
  have hCompact : HasCompactSupport f := bump.hasCompactSupport_normed.convolution _ hSupport
  have hEval (x : E) : f x = ∫ t, k t * g (x - t) ∂μ := by
    simp only [f, convolution_def, lsmul_apply, smul_eq_mul]
  have hInt (x : E) : Integrable (fun t => k t * g (x - t)) μ :=
    hKernelInt.mul_bdd (hLip.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun t => by simpa only [Real.norm_eq_abs] using hUnit (x - t))
  have hBound (x : E) : |f x| ≤ 1 := by
    rw [hEval x, ← hMass]
    refine abs_integral_le_integral_abs.trans (integral_mono (hInt x).abs hKernelInt fun t => ?_)
    rw [abs_mul, abs_of_nonneg (hKernel t)]
    exact mul_le_of_le_one_right (hKernel t) (hUnit (x - t))
  have hLipF : LipschitzWith L f := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [Real.dist_eq, hEval x, hEval y, ← integral_sub (hInt x) (hInt y)]
    calc
      _ ≤ ∫ t, |k t * g (x - t) - k t * g (y - t)| ∂μ := abs_integral_le_integral_abs
      _ ≤ ∫ t, k t * ((L : ℝ) * dist x y) ∂μ := by
        refine integral_mono ((hInt x).sub (hInt y)).abs (hKernelInt.mul_const _) fun t => ?_
        rw [← mul_sub, abs_mul, abs_of_nonneg (hKernel t)]
        exact mul_le_mul_of_nonneg_left
          (by simpa only [Real.dist_eq, dist_sub_right] using hLip.dist_le_mul (x - t) (y - t))
          (hKernel t)
      _ = _ := by rw [integral_mul_const, hMass, one_mul]
  refine ⟨⟨f, hSmooth, hCompact, subset_univ _⟩, hBound, ?_, ?_⟩
  · intro x
    exact norm_fderiv_le_of_lipschitz ℝ hLipF
  · intro x
    change |f x - g x| ≤ δ
    rw [← Real.dist_eq]
    exact bump.dist_normed_convolution_le hLip.continuous.aestronglyMeasurable (fun y hy =>
      (hLip.dist_le_mul y x).trans
        ((mul_le_mul_of_nonneg_left (Metric.mem_ball.mp hy).le L.coe_nonneg).trans hRadius))

end MathLibrary.GeometricMeasureTheory
