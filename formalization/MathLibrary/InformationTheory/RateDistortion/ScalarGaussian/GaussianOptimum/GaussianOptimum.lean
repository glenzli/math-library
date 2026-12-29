import MathLibrary.InformationTheory.RateDistortion.ScalarGaussian.GaussianComparison.ScalarComparison

/-!
# The actual attaining Gaussian joint law and the two endpoint regimes
-/

open scoped ENNReal NNReal MeasureTheory
open MeasureTheory InformationTheory ProbabilityTheory Set Filter

namespace MathLibrary.InformationTheory.RateDistortion.ScalarGaussian

noncomputable section

theorem gaussianResidualReference_input_conv (q : Measure ℝ) (D : ℝ≥0) :
    inputLaw (gaussianResidualReference q D) = (gaussianReal 0 D) ∗ q := by
  rw [inputLaw, gaussianResidualReference, Measure.map_map measurable_fst residualShear.measurable]
  rfl

theorem gaussianResidualReference_distortion (q : Measure ℝ) [IsProbabilityMeasure q] (D : ℝ≥0) :
    squareDistortion (gaussianResidualReference q D) = (D:ℝ≥0∞) := by
  rw [squareDistortion, gaussianResidualReference, lintegral_map_equiv _ residualShear]
  have hf : Measurable (fun x : ℝ => ENNReal.ofReal (x^2)) := by fun_prop
  calc
    _ = ∫⁻ w : ℝ × ℝ, ENNReal.ofReal (w.1^2) ∂(gaussianReal 0 D).prod q := by
      refine lintegral_congr fun w => ?_
      change ENNReal.ofReal ((w.1+w.2-w.2)^2) = _
      rw [add_sub_cancel_right]
    _ = ∫⁻ x, ENNReal.ofReal (x^2) ∂gaussianReal 0 D := by
      rw [← lintegral_map hf measurable_fst, Measure.map_fst_prod, measure_univ, one_smul]
    _ = (D:ℝ≥0∞) := by
      have hi : Integrable (fun x : ℝ => x^2) (gaussianReal 0 D) := by
        simpa only [sub_zero] using gaussian_integrable_sq_sub 0 D 0
      have hm : (∫ x, x^2 ∂gaussianReal 0 D) = (D:ℝ) := by
        simpa only [sub_zero, zero_pow (by decide : (2:ℕ) ≠ 0), add_zero] using
          gaussian_square_about_constant 0 D 0
      rw [← ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun x => sq_nonneg x),
        hm, ENNReal.ofReal_coe_nnreal]

theorem zeroDistortion_coordinates_eq (μ : RealJointLaw) (h : squareDistortion μ = 0) :
    (fun w : ℝ × ℝ => w.1) =ᵐ[μ] (fun w => w.2) := by
  have ha := (lintegral_eq_zero_iff (μ := μ)
    (show Measurable (fun w => ENNReal.ofReal (squareLoss w)) from
      ENNReal.measurable_ofReal.comp measurable_squareLoss)).mp h
  filter_upwards [ha] with w hw
  change ENNReal.ofReal ((w.1-w.2)^2) = 0 at hw
  exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero ((ENNReal.ofReal_eq_zero.mp hw).antisymm (sq_nonneg _)))

theorem zeroDistortion_marginals_eq (μ : RealJointLaw) (h : squareDistortion μ = 0) :
    inputLaw μ = outputLaw μ := Measure.map_congr (zeroDistortion_coordinates_eq μ h)

theorem zeroDistortion_mutualInformation_top (μ : RealJointLaw) [IsProbabilityMeasure μ]
    [NoAtoms (inputLaw μ)] (h : squareDistortion μ = 0) : mutualInformationNats μ = ⊤ := by
  have hprod : productMarginals μ (diagonal ℝ) = 0 := by
    rw [productMarginals, Measure.prod_apply_symm (measurableSet_diagonal : MeasurableSet (diagonal ℝ))]
    have hs (y : ℝ) : (fun x => (x,y)) ⁻¹' diagonal ℝ = {y} := by
      ext x
      rfl
    simp only [hs, measure_singleton, lintegral_zero]
  have hcomp : μ (diagonal ℝ)ᶜ = 0 := by
    exact ae_iff.mp (zeroDistortion_coordinates_eq μ h)
  apply mutualInformationNats_eq_top_of_not_ac
  intro hAC
  have huniv := measure_union_null (hAC hprod) hcomp
  rw [union_compl_self, measure_univ] at huniv
  exact one_ne_zero huniv

theorem nonatomic_scalarRateDistortion_zero (p : Measure ℝ) [NoAtoms p] :
    scalarRateDistortion p 0 = ⊤ := by
  apply le_antisymm le_top
  apply le_scalarRateDistortion
  intro μ h
  obtain ⟨hprob,hp,hD⟩ := h
  letI : IsProbabilityMeasure μ := hprob
  letI : NoAtoms (inputLaw μ) := hp.symm ▸ (inferInstance : NoAtoms p)
  exact (zeroDistortion_mutualInformation_top μ (le_antisymm hD bot_le)).ge

theorem gaussianRateDistortion_high (v D : ℝ≥0) (h : v ≤ D) :
    scalarRateDistortion (gaussianReal 0 v) (D:ℝ≥0∞) = 0 := by
  apply le_antisymm _ bot_le
  have hh : isAdmissible (gaussianReal 0 v) (D:ℝ≥0∞) (constantReproduction (gaussianReal 0 v) 0) := by
    refine ⟨inferInstance, constantReproduction_input _ _, ?_⟩
    rw [gaussian_constant_distortion]
    simpa only [sub_zero, zero_pow (by decide : (2:ℕ) ≠ 0), add_zero,
      ENNReal.ofReal_coe_nnreal, ENNReal.coe_le_coe] using h
  exact (scalarRateDistortion_le hh).trans (constantReproduction_information _ _).le

def gaussianBackwardJoint (v D : ℝ≥0) : RealJointLaw :=
  gaussianResidualReference (gaussianReal 0 (v-D)) D

instance gaussianBackwardJoint_probability (v D : ℝ≥0) :
    IsProbabilityMeasure (gaussianBackwardJoint v D) := by
  unfold gaussianBackwardJoint
  infer_instance

theorem gaussianBackward_input (v D : ℝ≥0) (h : D ≤ v) :
    inputLaw (gaussianBackwardJoint v D) = gaussianReal 0 v := by
  rw [gaussianBackwardJoint, gaussianResidualReference_input_conv, gaussianReal_conv_gaussianReal,
    zero_add, add_comm D (v-D), tsub_add_cancel_of_le h]

theorem gaussianBackward_output (v D : ℝ≥0) :
    outputLaw (gaussianBackwardJoint v D) = gaussianReal 0 (v-D) :=
  gaussianResidualReference_output _ _

theorem gaussianBackward_residual_product (v D : ℝ≥0) :
    (gaussianBackwardJoint v D).map residualShear.symm =
      (gaussianReal 0 D).prod (gaussianReal 0 (v-D)) :=
  gaussianResidualReference_inverse _ _

theorem gaussianBackward_exact_distortion (v D : ℝ≥0) :
    squareDistortion (gaussianBackwardJoint v D) = (D:ℝ≥0∞) :=
  gaussianResidualReference_distortion _ _

theorem gaussian_reference_information_exact (q : Measure ℝ) [IsProbabilityMeasure q]
    (v D : ℝ≥0) (hv : v ≠ 0) (hD : D ≠ 0)
    (hp : inputLaw (gaussianResidualReference q D) = gaussianReal 0 v) :
    mutualInformationNats (gaussianResidualReference q D) =
      ENNReal.ofReal (Real.log ((v:ℝ)/(D:ℝ))/2) := by
  let μ := gaussianResidualReference q D
  have hd : squareDistortion μ = (D:ℝ≥0∞) := gaussianResidualReference_distortion _ _
  have hsq : squareDistortion μ ≠ ⊤ := hd ▸ ENNReal.coe_ne_top
  have he : μ = gaussianResidualReference (outputLaw μ) D := by
    change μ = gaussianResidualReference (outputLaw (gaussianResidualReference q D)) D
    rw [gaussianResidualReference_output]
  have hf := gaussianResidual_finite_information_of_reference μ v D hv hD hp hsq he
  have hh := (gaussianResidual_lower_bound_equality_iff μ v D hv hD hp hsq hf).mpr he
  rw [hd, gaussianComparisonValue, ENNReal.coe_toReal,
    div_self (NNReal.coe_ne_zero.mpr hD), sub_self, zero_div, add_zero] at hh
  change mutualInformationNats μ = _
  rw [← ENNReal.ofReal_toReal hf, hh]

theorem gaussianRateDistortion_interior (v D : ℝ≥0) (hD : 0 < D) (hDv : D < v) :
    scalarRateDistortion (gaussianReal 0 v) (D:ℝ≥0∞) =
      ENNReal.ofReal (Real.log ((v:ℝ)/(D:ℝ))/2) := by
  have hv := (hD.trans hDv).ne'
  apply le_antisymm
  · have ha : isAdmissible (gaussianReal 0 v) (D:ℝ≥0∞) (gaussianBackwardJoint v D) :=
      ⟨inferInstance, gaussianBackward_input v D hDv.le, (gaussianBackward_exact_distortion v D).le⟩
    exact (scalarRateDistortion_le ha).trans
      (gaussian_reference_information_exact _ v D hv hD.ne' (gaussianBackward_input v D hDv.le)).le
  · apply le_scalarRateDistortion
    intro μ h
    obtain ⟨hP,hp,hd⟩ := h
    letI : IsProbabilityMeasure μ := hP
    have hsq := ne_top_of_le_ne_top ENNReal.coe_ne_top hd
    have hreal : (squareDistortion μ).toReal ≤ (D:ℝ) := ENNReal.toReal_mono ENNReal.coe_ne_top hd
    have hslack : 0 ≤ (1-(squareDistortion μ).toReal/(D:ℝ))/2 := by
      refine div_nonneg (sub_nonneg.mpr ((div_le_iff₀ (NNReal.coe_pos.mpr hD)).mpr ?_)) (by norm_num)
      simpa only [one_mul] using hreal
    exact (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right hslack)).trans
      (gaussianResidual_lower_bound μ v D hv hD.ne' hp hsq)

/-- Math Workspace anchor: #h-7fcfced154632900

The exact scalar Gaussian squared-error rate-distortion curve includes
both endpoints and is attained by the backward joint law in the interior. -/
theorem gaussianRateDistortion_curve (v D : ℝ≥0) (hv : 0 < v) :
    scalarRateDistortion (gaussianReal 0 v) (D:ℝ≥0∞) =
      if D = 0 then ⊤ else if D < v then ENNReal.ofReal (Real.log ((v:ℝ)/(D:ℝ))/2) else 0 := by
  by_cases hD : D = 0
  · subst D
    letI : NoAtoms (gaussianReal 0 v) := noAtoms_gaussianReal hv.ne'
    simpa only [if_pos rfl, ENNReal.coe_zero] using nonatomic_scalarRateDistortion_zero (gaussianReal 0 v)
  · rw [if_neg hD]
    by_cases h : D < v
    · rw [if_pos h]
      exact gaussianRateDistortion_interior v D (pos_iff_ne_zero.mpr hD) h
    · rw [if_neg h]
      exact gaussianRateDistortion_high v D (le_of_not_gt h)

end

end MathLibrary.InformationTheory.RateDistortion.ScalarGaussian
