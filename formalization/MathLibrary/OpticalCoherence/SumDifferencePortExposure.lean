import MathLibrary.OpticalCoherence.DisplacedGaussianIntensity

open MeasureTheory ProbabilityTheory InnerProductSpace
open scoped ComplexConjugate ProbabilityTheory

noncomputable section
namespace MathLibrary.OpticalCoherence

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- The normalized port intensity for the fixed displacement `a`.
The difference port uses the displacement `-a`. -/
def sumDifferencePortExposure (a : ℂ) (Z : Ω → ℂ) (ω : Ω) : ℝ := ‖a + Z ω‖ ^ 2 / 2

private theorem port_unscaled_normsq (a z : ℂ) :
    ‖a + z‖ ^ 2 = ‖a‖ ^ 2 + 2 * (innerSL ℝ a) z + ‖z‖ ^ 2 :=
  norm_add_sq_real a z

theorem sumDifferencePortExposure_memLp {Z : Ω → ℂ} (hZ : HasGaussianLaw Z μ) (a : ℂ) :
    MemLp (sumDifferencePortExposure a Z) 2 μ := by
  letI := hZ.isProbabilityMeasure
  have hLin := (innerSL ℝ a).comp_memLp' hZ.memLp_two
  have hAdd := ((memLp_const (μ := μ) (p := 2) (‖a‖ ^ 2)).add (hLin.const_smul (2 : ℝ))).add
    (gaussianInstantaneousIntensity_memLp hZ)
  convert hAdd.const_smul ((2 : ℝ)⁻¹) using 1
  funext ω
  rw [sumDifferencePortExposure, port_unscaled_normsq, div_eq_inv_mul]
  rfl

theorem sumDifferencePortExposure_mean {Z : Ω → ℂ} (hZ : HasGaussianLaw Z μ)
    (hZ₀ : ∫ ω, Z ω ∂μ = 0) (a : ℂ) :
    (∫ ω, sumDifferencePortExposure a Z ω ∂μ) = (intensity μ Z + ‖a‖ ^ 2) / 2 := by
  letI := hZ.isProbabilityMeasure
  let L := innerSL ℝ a
  have hL : Integrable (L ∘ Z) μ := L.integrable_comp hZ.integrable
  have hLinear : (∫ ω, (L ∘ Z) ω ∂μ) = 0 := by
    change (∫ ω, L (Z ω) ∂μ) = 0
    rw [L.integral_comp_comm hZ.integrable, hZ₀, map_zero]
  have hInt := (gaussianInstantaneousIntensity_memLp hZ).integrable (by norm_num)
  have hConst : Integrable (fun _ : Ω => ‖a‖ ^ 2) μ := integrable_const _
  have hLinearInt : Integrable (fun ω => 2 * (L ∘ Z) ω) μ := hL.const_mul 2
  have hSumInt : Integrable (fun ω => ‖a‖ ^ 2 + 2 * (L ∘ Z) ω) μ := hConst.add hLinearInt
  simp_rw [sumDifferencePortExposure, port_unscaled_normsq]
  change (∫ ω, ((‖a‖ ^ 2 + 2 * (L ∘ Z) ω) + ‖Z ω‖ ^ 2) / 2 ∂μ) = _
  rw [integral_div, integral_add hSumInt hInt,
    integral_add hConst hLinearInt, integral_const_mul, hLinear, integral_const]
  simp [intensity, add_comm]

private theorem port_exposures_covariance {Z : Ω → ℂ} (hZ : HasGaussianLaw Z μ)
    (hZ₀ : ∫ ω, Z ω ∂μ = 0) (hJ : opticalPseudoCorrelation μ Z Z = 0) {lam : ℝ}
    (hlam : 0 < lam) (hLam : intensity μ Z = lam) (a b : ℂ) :
    cov[sumDifferencePortExposure a Z, sumDifferencePortExposure b Z; μ] =
      lam ^ 2 / 4 + lam * (a * conj b).re / 2 := by
  have hZZ : HasGaussianLaw (fun ω => (Z ω, Z ω)) μ :=
    hZ.map ((ContinuousLinearMap.id ℝ ℂ).prod (ContinuousLinearMap.id ℝ ℂ))
  have hCov := displacedProperGaussian_intensity_covariance hZZ hZ₀ hZ₀ hJ a b
  have hRe (x : ℂ) : (x * (lam : ℂ)).re = lam * x.re := by simp [Complex.mul_re, mul_comm]
  rw [cross_self, hLam, Complex.norm_real, Real.norm_of_nonneg hlam.le, hRe] at hCov
  unfold sumDifferencePortExposure
  rw [covariance_fun_div_left, covariance_fun_div_right, hCov]
  ring

theorem sumDifferencePortExposure_variance {Z : Ω → ℂ} (hZ : HasGaussianLaw Z μ)
    (hZ₀ : ∫ ω, Z ω ∂μ = 0) (hJ : opticalPseudoCorrelation μ Z Z = 0) {lam : ℝ}
    (hlam : 0 < lam) (hLam : intensity μ Z = lam) (a : ℂ) :
    Var[sumDifferencePortExposure a Z; μ] = lam ^ 2 / 4 + lam * ‖a‖ ^ 2 / 2 := by
  rw [← covariance_self (sumDifferencePortExposure_memLp hZ a).aemeasurable,
    port_exposures_covariance hZ hZ₀ hJ hlam hLam, Complex.mul_conj, Complex.ofReal_re, Complex.sq_norm]

/-- Math Workspace anchor: h-192787ff07608b76.
Example 15.3. The actual sum and difference port exposures are negatively
correlated precisely above the stated coherent intensity threshold. -/
theorem sumDifferencePortExposure_covariance_source {Z : Ω → ℂ} (hZ : HasGaussianLaw Z μ)
    (hZ₀ : ∫ ω, Z ω ∂μ = 0) (hJ : opticalPseudoCorrelation μ Z Z = 0) {lam : ℝ}
    (hlam : 0 < lam) (hLam : intensity μ Z = lam) (a : ℂ) :
    cov[sumDifferencePortExposure a Z, sumDifferencePortExposure (-a) Z; μ] =
        lam ^ 2 / 4 - lam * ‖a‖ ^ 2 / 2 ∧
    (cov[sumDifferencePortExposure a Z, sumDifferencePortExposure (-a) Z; μ] < 0 ↔ lam / 2 < ‖a‖ ^ 2) := by
  have hCov : cov[sumDifferencePortExposure a Z, sumDifferencePortExposure (-a) Z; μ] =
      lam ^ 2 / 4 - lam * ‖a‖ ^ 2 / 2 := by
    rw [port_exposures_covariance hZ hZ₀ hJ hlam hLam, map_neg, mul_neg,
      Complex.neg_re, Complex.mul_conj, Complex.ofReal_re, Complex.sq_norm]
    ring
  refine ⟨hCov, ?_⟩
  rw [hCov, show lam ^ 2 / 4 - lam * ‖a‖ ^ 2 / 2 = (lam / 2) * (lam / 2 - ‖a‖ ^ 2) by ring]
  rw [← mul_zero (lam / 2), mul_lt_mul_iff_right₀ (by positivity : 0 < lam / 2), sub_neg]

end MathLibrary.OpticalCoherence
