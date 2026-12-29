import MathLibrary.InformationTheory.RateDistortion.ScalarGaussian.GaussianForward.ForwardChannel

/-!
# Direct noise versus an optimal Gaussian coupling at variance four
-/

open scoped ENNReal NNReal
open MeasureTheory InformationTheory ProbabilityTheory

namespace MathLibrary.InformationTheory.RateDistortion.ScalarGaussian

noncomputable section

theorem inputLaw_swap (μ : RealJointLaw) :
    inputLaw (μ.map (MeasurableEquiv.prodComm : (ℝ × ℝ) ≃ᵐ (ℝ × ℝ))) = outputLaw μ := by
  rw [inputLaw, Measure.map_map measurable_fst MeasurableEquiv.prodComm.measurable]
  rfl

theorem outputLaw_swap (μ : RealJointLaw) :
    outputLaw (μ.map (MeasurableEquiv.prodComm : (ℝ × ℝ) ≃ᵐ (ℝ × ℝ))) = inputLaw μ := by
  rw [outputLaw, Measure.map_map measurable_snd MeasurableEquiv.prodComm.measurable]
  rfl

theorem mutualInformationNats_swap (μ : RealJointLaw) [IsProbabilityMeasure μ] :
    mutualInformationNats (μ.map (MeasurableEquiv.prodComm : (ℝ × ℝ) ≃ᵐ (ℝ × ℝ))) =
      mutualInformationNats μ := by
  rw [mutualInformationNats, productMarginals, inputLaw_swap, outputLaw_swap, ← Measure.prod_swap]
  exact klDiv_map_measurableEquiv μ (productMarginals μ) MeasurableEquiv.prodComm

theorem squareDistortion_swap (μ : RealJointLaw) :
    squareDistortion (μ.map (MeasurableEquiv.prodComm : (ℝ × ℝ) ≃ᵐ (ℝ × ℝ))) = squareDistortion μ := by
  rw [squareDistortion, squareDistortion, lintegral_map_equiv _ MeasurableEquiv.prodComm]
  refine lintegral_congr fun w => ?_
  congr 1
  change (w.2-w.1)^2 = (w.1-w.2)^2
  ring

/-- Add independent noise of variance D to the source of variance v. -/
def gaussianDirectNoise (v D : ℝ≥0) : RealJointLaw :=
  (gaussianResidualReference (gaussianReal 0 v) D).map MeasurableEquiv.prodComm

theorem gaussianDirectNoise_residual_product (v D : ℝ≥0) :
    (gaussianDirectNoise v D).map (fun w => (w.2-w.1,w.1)) =
      (gaussianReal 0 D).prod (gaussianReal 0 v) := by
  rw [gaussianDirectNoise, Measure.map_map (by fun_prop) MeasurableEquiv.prodComm.measurable]
  exact gaussianResidualReference_inverse _ _

theorem gaussianDirectNoise_marginals (v D : ℝ≥0) :
    inputLaw (gaussianDirectNoise v D) = gaussianReal 0 v ∧
      outputLaw (gaussianDirectNoise v D) = gaussianReal 0 (v+D) := by
  simp only [gaussianDirectNoise, inputLaw_swap, outputLaw_swap, gaussianResidualReference_output,
    gaussianResidualReference_input_conv, gaussianReal_conv_gaussianReal, zero_add]
  rw [add_comm D v]
  exact ⟨trivial,rfl⟩

theorem gaussianDirectNoise_distortion (v D : ℝ≥0) :
    squareDistortion (gaussianDirectNoise v D) = (D:ℝ≥0∞) := by
  rw [gaussianDirectNoise, squareDistortion_swap, gaussianResidualReference_distortion]

theorem gaussianDirectNoise_information (v D : ℝ≥0) (hD : 0 < D) :
    mutualInformationNats (gaussianDirectNoise v D) =
      ENNReal.ofReal (Real.log (((v:ℝ)+(D:ℝ))/(D:ℝ))/2) := by
  rw [gaussianDirectNoise, mutualInformationNats_swap]
  have hvD : v+D ≠ 0 := (add_pos_of_nonneg_of_pos (zero_le v) hD).ne'
  have hm : inputLaw (gaussianResidualReference (gaussianReal 0 v) D) = gaussianReal 0 (v+D) := by
    simpa only [gaussianDirectNoise, outputLaw_swap] using (gaussianDirectNoise_marginals v D).2
  simpa only [NNReal.coe_add] using gaussian_reference_information_exact _ (v+D) D hvD hD.ne' hm

theorem gaussianDirectNoise_strictly_above_optimum (v D : ℝ≥0) (hD : 0 < D) (hvD : D < v) :
    squareDistortion (gaussianDirectNoise v D) = (D:ℝ≥0∞) ∧
      scalarRateDistortion (gaussianReal 0 v) (D:ℝ≥0∞) <
        mutualInformationNats (gaussianDirectNoise v D) := by
  refine ⟨gaussianDirectNoise_distortion _ _, ?_⟩
  rw [gaussianRateDistortion_interior v D hD hvD, gaussianDirectNoise_information v D hD]
  have hD' := NNReal.coe_pos.mpr hD
  have hv' := NNReal.coe_pos.mpr (hD.trans hvD)
  have hratio : 1 ≤ (v:ℝ)/(D:ℝ) := (one_le_div hD').mpr (NNReal.coe_le_coe.mpr hvD.le)
  apply (ENNReal.ofReal_lt_ofReal_iff_of_nonneg
    (div_nonneg (Real.log_nonneg hratio) (by norm_num))).mpr
  exact div_lt_div_of_pos_right
    (Real.log_lt_log (div_pos hv' hD')
      (div_lt_div_of_pos_right (lt_add_of_pos_right (v:ℝ) hD') hD')) (by norm_num)

theorem variance_four_optimal_models :
    (gaussianBackwardJoint 4 1).map residualShear.symm = (gaussianReal 0 1).prod (gaussianReal 0 3) ∧
      (∀ w : ℝ × ℝ, w.2 = 3/4*w.1 + gaussianInnovation 4 1 w) ∧
      IndepFun (Prod.fst : ℝ × ℝ → ℝ) (gaussianInnovation 4 1) (gaussianBackwardJoint 4 1) ∧
      Var[gaussianInnovation 4 1; gaussianBackwardJoint 4 1] = 3/4 := by
  have h := gaussianBackward_forward_model 4 1 (by norm_num) (by norm_num)
  have hback := gaussianBackward_residual_product 4 1
  have h43 : (4 : ℝ≥0) - 1 = 3 := by
    apply NNReal.eq
    norm_num [NNReal.coe_sub (by norm_num : (1:ℝ≥0) ≤ 4)]
  rw [h43] at hback
  norm_num at h
  refine ⟨hback, ?_, h.2.1, h.2.2⟩
  rintro ⟨x,y⟩
  exact h.1 x y

/-- Math Workspace anchor: #h-f5d4cb5ac545d74a

At source variance four and distortion one, the optimal information is
one bit. Direct independent noise of variance one meets the same distortion
budget and uses strictly more mutual information. -/
theorem variance_four_rate_and_direct_information :
    scalarRateDistortion (gaussianReal 0 4) 1 = ENNReal.ofReal (Real.log 2) ∧
      mutualInformationBits (gaussianBackwardJoint 4 1) = 1 ∧
      squareDistortion (gaussianBackwardJoint 4 1) = 1 ∧
      squareDistortion (gaussianDirectNoise 4 1) = 1 ∧
      mutualInformationNats (gaussianDirectNoise 4 1) = ENNReal.ofReal (Real.log 5/2) ∧
      mutualInformationNats (gaussianBackwardJoint 4 1) < mutualInformationNats (gaussianDirectNoise 4 1) := by
  have hlog4 : Real.log 4 = 2*Real.log 2 := by
    rw [show (4:ℝ) = 2*2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    ring
  have hNat := gaussianRateDistortion_interior 4 1 (by norm_num) (by norm_num)
  norm_num at hNat
  have hback := gaussian_reference_information_exact (gaussianReal 0 ((4:ℝ≥0)-1))
    4 1 (by norm_num) (by norm_num) (gaussianBackward_input 4 1 (by norm_num))
  change mutualInformationNats (gaussianBackwardJoint 4 1) = _ at hback
  norm_num at hback
  have hdirect := gaussianDirectNoise_information 4 1 (by norm_num)
  norm_num at hdirect
  have hopt : Real.log 4 / 2 = Real.log 2 := by rw [hlog4]; ring
  rw [hopt] at hNat hback
  refine ⟨hNat, ?_, by simpa using gaussianBackward_exact_distortion 4 1,
    by simpa using gaussianDirectNoise_distortion 4 1, hdirect, ?_⟩
  · rw [mutualInformationBits, hback,
      ENNReal.div_self (ENNReal.ofReal_pos.mpr (Real.log_pos (by norm_num))).ne' ENNReal.ofReal_ne_top]
  · rw [hback, hdirect, ← hopt]
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).mpr
      (div_lt_div_of_pos_right (Real.log_lt_log (by norm_num) (by norm_num)) (by norm_num))

end

end MathLibrary.InformationTheory.RateDistortion.ScalarGaussian
