import MathLibrary.InformationTheory.RateDistortion.ScalarGaussian.GaussianComparison.ShannonComparison

/-!
# The specialized Gaussian comparison and its equality case
-/

open scoped ENNReal NNReal
open MeasureTheory InformationTheory ProbabilityTheory Set Filter

namespace MathLibrary.InformationTheory.RateDistortion.ScalarGaussian

noncomputable section

theorem gaussian_logSourceDensity_ae (m : ℝ) (v : ℝ≥0) (hv : v ≠ 0) :
    logSourceDensity (gaussianReal m v) =ᵐ[gaussianReal m v] fun x =>
      -Real.log (2*Real.pi*(v:ℝ))/2 - (x-m)^2/(2*(v:ℝ)) := by
  filter_upwards [(gaussianReal_absolutelyContinuous m hv).ae_le (rnDeriv_gaussianReal m v)] with x hx
  change Real.log ((gaussianReal m v).rnDeriv volume x).toReal = _
  rw [hx, gaussian_logPDF hv]

theorem gaussian_logSourceDensity_integrable (m : ℝ) (v : ℝ≥0) (hv : v ≠ 0) :
    Integrable (logSourceDensity (gaussianReal m v)) (gaussianReal m v) :=
  ((integrable_const (-Real.log (2*Real.pi*(v:ℝ))/2)).sub
    ((gaussian_integrable_sq_sub m v m).div_const _)).congr (gaussian_logSourceDensity_ae m v hv).symm

theorem gaussian_differentialEntropy (m : ℝ) (v : ℝ≥0) (hv : v ≠ 0) :
    differentialEntropy (gaussianReal m v) = Real.log (2*Real.pi*(v:ℝ))/2 + 1/2 := by
  have hsq : Integrable (fun x : ℝ => (x-m)^2/(2*(v:ℝ))) (gaussianReal m v) :=
    (gaussian_integrable_sq_sub m v m).div_const _
  have hv' : (v:ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr hv
  rw [differentialEntropy, integral_congr_ae (gaussian_logSourceDensity_ae m v hv),
    integral_sub (integrable_const _) hsq,
    integral_div (2*(v:ℝ)) (fun x => (x-m)^2),
    gaussian_square_about_constant]
  have hf : (v:ℝ)/(2*(v:ℝ)) = 1/2 := by field_simp
  simp only [sub_self, zero_pow (by decide : (2:ℕ) ≠ 0), add_zero, hf]
  simp
  ring

def gaussianComparisonValue (v D : ℝ≥0) (d : ℝ) : ℝ :=
  Real.log ((v:ℝ)/(D:ℝ))/2 + (1-d/(D:ℝ))/2

theorem gaussianReference_relativeEntropy_identity (μ : RealJointLaw) [IsProbabilityMeasure μ]
    (v D : ℝ≥0) (hv : v ≠ 0) (hD : D ≠ 0) (hp : inputLaw μ = gaussianReal 0 v)
    (hsq : squareDistortion μ ≠ ⊤) (hfin : mutualInformationNats μ ≠ ⊤) :
    klDiv μ (gaussianResidualReference (outputLaw μ) D) ≠ ⊤ ∧
      (klDiv μ (gaussianResidualReference (outputLaw μ) D)).toReal =
        (mutualInformationNats μ).toReal - gaussianComparisonValue v D (squareDistortion μ).toReal := by
  have hac : inputLaw μ ≪ volume := hp ▸ gaussianReal_absolutelyContinuous 0 hv
  have hlog : Integrable (logSourceDensity (inputLaw μ)) (inputLaw μ) := by
    rw [hp]
    exact gaussian_logSourceDensity_integrable 0 v hv
  obtain ⟨h0,h1⟩ := relativeEntropy_gaussianReference_identity μ hac D hD hlog hsq hfin
  rw [hp, gaussian_differentialEntropy 0 v hv] at h1
  have hv' : 0 < (v:ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have hD' : 0 < (D:ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hD)
  have hconst : (2*Real.pi:ℝ) ≠ 0 := (mul_pos (by norm_num) Real.pi_pos).ne'
  have hratio : Real.log ((v:ℝ)/(D:ℝ)) =
      Real.log (2*Real.pi*(v:ℝ)) - Real.log (2*Real.pi*(D:ℝ)) := by
    rw [← Real.log_div (mul_ne_zero hconst hv'.ne') (mul_ne_zero hconst hD'.ne')]
    congr 1
    field_simp
  refine ⟨h0, ?_⟩
  rw [h1, gaussianComparisonValue, hratio]
  ring

/-- Math Workspace anchor: #h-9ba378978201785d

The comparison for a finite squared-error moment against the conditional Gaussian
reference also applies to arbitrary Borel reproduction distributions. -/
theorem gaussianResidual_lower_bound (μ : RealJointLaw) [IsProbabilityMeasure μ]
    (v D : ℝ≥0) (hv : v ≠ 0) (hD : D ≠ 0) (hp : inputLaw μ = gaussianReal 0 v)
    (hsq : squareDistortion μ ≠ ⊤) :
    ENNReal.ofReal (gaussianComparisonValue v D (squareDistortion μ).toReal) ≤ mutualInformationNats μ := by
  by_cases hfin : mutualInformationNats μ = ⊤
  · rw [hfin]
    exact le_top
  have h := (gaussianReference_relativeEntropy_identity μ v D hv hD hp hsq hfin).2
  have h0 : 0 ≤ (klDiv μ (gaussianResidualReference (outputLaw μ) D)).toReal := ENNReal.toReal_nonneg
  rw [← ENNReal.ofReal_toReal hfin]
  exact ENNReal.ofReal_le_ofReal (by linarith only [h,h0])

theorem gaussianResidual_lower_bound_equality_iff (μ : RealJointLaw) [IsProbabilityMeasure μ]
    (v D : ℝ≥0) (hv : v ≠ 0) (hD : D ≠ 0) (hp : inputLaw μ = gaussianReal 0 v)
    (hsq : squareDistortion μ ≠ ⊤) (hfin : mutualInformationNats μ ≠ ⊤) :
    (mutualInformationNats μ).toReal = gaussianComparisonValue v D (squareDistortion μ).toReal ↔
      μ = gaussianResidualReference (outputLaw μ) D := by
  obtain ⟨hQ,hident⟩ := gaussianReference_relativeEntropy_identity μ v D hv hD hp hsq hfin
  rw [← klDiv_eq_zero_iff, ← ENNReal.toReal_eq_toReal_iff' hQ ENNReal.zero_ne_top,
    ENNReal.toReal_zero, hident, sub_eq_zero]

theorem gaussianResidual_finite_information_of_reference (μ : RealJointLaw) [IsProbabilityMeasure μ]
    (v D : ℝ≥0) (hv : v ≠ 0) (hD : D ≠ 0) (hp : inputLaw μ = gaussianReal 0 v)
    (hsq : squareDistortion μ ≠ ⊤) (he : μ = gaussianResidualReference (outputLaw μ) D) :
    mutualInformationNats μ ≠ ⊤ := by
  let base := (volume : Measure ℝ).prod (outputLaw μ)
  have hp' : inputLaw μ ≪ volume := hp ▸ gaussianReal_absolutelyContinuous 0 hv
  have hb : base ≪ productMarginals μ := by
    rw [productMarginals, hp, gaussianReal_of_var_ne_zero 0 hv,
      prod_withDensity_left (measurable_gaussianPDF 0 v)]
    exact withDensity_absolutelyContinuous'
      (((measurable_gaussianPDF 0 v).comp measurable_fst).aemeasurable)
      (.of_forall fun w => (gaussianPDF_pos 0 hv w.1).ne')
  have he' : μ ≪ gaussianResidualReference (outputLaw μ) D := by
    nth_rw 1 [he]
  have ha := (he'.trans (gaussianReference_ac_base _ D hD)).trans hb
  have hlog : Integrable (logSourceDensity (inputLaw μ)) (inputLaw μ) := by
    rw [hp]
    exact gaussian_logSourceDensity_integrable 0 v hv
  have hh : klDiv μ (gaussianResidualReference (outputLaw μ) D) ≠ ⊤ := by
    rw [← he, klDiv_self]
    exact ENNReal.zero_ne_top
  exact klDiv_ne_top ha ((integrable_llr_reference_iff ha
    (productMarginals_ac_gaussianReference μ hp' D hD)
    (reference_adjustment_integrable μ hp' ha D hD hlog hsq)).mpr (klDiv_ne_top_iff.mp hh).2)

end

end MathLibrary.InformationTheory.RateDistortion.ScalarGaussian
