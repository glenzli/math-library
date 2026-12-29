import MathLibrary.InformationTheory.RateDistortion.ScalarGaussian.GaussianComparison.RelativeEntropyShift

/-!
# Comparing an arbitrary absolutely continuous source with a Gaussian residual
-/

open scoped ENNReal NNReal
open MeasureTheory InformationTheory ProbabilityTheory Set Filter

namespace MathLibrary.InformationTheory.RateDistortion.ScalarGaussian

noncomputable section

def logSourceDensity (p : Measure ℝ) (x : ℝ) : ℝ := Real.log (p.rnDeriv volume x).toReal

theorem measurable_logSourceDensity (p : Measure ℝ) : Measurable (logSourceDensity p) :=
  Real.measurable_log.comp (ENNReal.measurable_toReal.comp (Measure.measurable_rnDeriv _ _))

/-- Natural-log differential entropy under an integrable source log-density. -/
def differentialEntropy (p : Measure ℝ) : ℝ := -(∫ x, logSourceDensity p x ∂p)

def sourceDensityOnJoint (μ : RealJointLaw) (w : ℝ × ℝ) : ℝ≥0∞ :=
  (inputLaw μ).rnDeriv volume w.1

theorem measurable_sourceDensityOnJoint (μ : RealJointLaw) : Measurable (sourceDensityOnJoint μ) :=
  (Measure.measurable_rnDeriv _ _).comp measurable_fst

theorem productMarginals_withDensity (μ : RealJointLaw) [IsProbabilityMeasure μ]
    (hp : inputLaw μ ≪ volume) :
    productMarginals μ = ((volume : Measure ℝ).prod (outputLaw μ)).withDensity (sourceDensityOnJoint μ) := by
  change (inputLaw μ).prod (outputLaw μ) = _
  calc
    _ = (volume.withDensity ((inputLaw μ).rnDeriv volume)).prod (outputLaw μ) := by
      rw [Measure.withDensity_rnDeriv_eq _ _ hp]
    _ = _ := prod_withDensity_left (Measure.measurable_rnDeriv _ _)

theorem productMarginals_ac_gaussianReference (μ : RealJointLaw) [IsProbabilityMeasure μ]
    (hp : inputLaw μ ≪ volume) (D : ℝ≥0) (hD : D ≠ 0) :
    productMarginals μ ≪ gaussianResidualReference (outputLaw μ) D := by
  rw [productMarginals_withDensity μ hp]
  exact (withDensity_absolutelyContinuous _ _).trans (base_ac_gaussianReference _ D hD)

theorem reference_adjustment_ae (μ : RealJointLaw) [IsProbabilityMeasure μ]
    (hp : inputLaw μ ≪ volume) (ha : μ ≪ productMarginals μ) (D : ℝ≥0) (hD : D ≠ 0) :
    llr (productMarginals μ) (gaussianResidualReference (outputLaw μ) D) =ᵐ[μ]
      fun w => logSourceDensity (inputLaw μ) w.1 + Real.log (2*Real.pi*(D:ℝ))/2 +
        squareLoss w/(2*(D:ℝ)) := by
  let A := productMarginals μ
  let Q := gaussianResidualReference (outputLaw μ) D
  let base := (volume : Measure ℝ).prod (outputLaw μ)
  have hA : A ≪ base := by
    change productMarginals μ ≪ base
    rw [productMarginals_withDensity μ hp]
    exact withDensity_absolutelyContinuous _ _
  have hQ : Q ≪ base := gaussianReference_ac_base _ D hD
  have hμQ : μ ≪ Q := ha.trans (productMarginals_ac_gaussianReference μ hp D hD)
  have hμbase := ha.trans hA
  have hAd : A.rnDeriv base =ᵐ[base] sourceDensityOnJoint μ := by
    change (productMarginals μ).rnDeriv base =ᵐ[base] sourceDensityOnJoint μ
    rw [productMarginals_withDensity μ hp]
    exact Measure.rnDeriv_withDensity base (measurable_sourceDensityOnJoint μ)
  have hQd : Q.rnDeriv base =ᵐ[base] gaussianReferenceDensity D := by
    change (gaussianResidualReference (outputLaw μ) D).rnDeriv base =ᵐ[base] gaussianReferenceDensity D
    rw [gaussianResidualReference_withDensity _ D hD]
    exact Measure.rnDeriv_withDensity base (measurable_gaussianReferenceDensity D)
  have hdiv : A.rnDeriv Q =ᵐ[Q] fun w => A.rnDeriv base w / Q.rnDeriv base w :=
    Measure.rnDeriv_eq_div hA hQ
  filter_upwards [hμQ.ae_le hdiv, hμbase.ae_le hAd, hμbase.ae_le hQd,
    ha.ae_le (Measure.rnDeriv_pos hA), hμbase.ae_le (Measure.rnDeriv_lt_top A base)] with w hw h₁ h₂ h₃ h₄
  have hp₀ : 0 < (sourceDensityOnJoint μ w).toReal := by
    rw [← h₁]
    exact ENNReal.toReal_pos h₃.ne' h₄.ne
  have hq₀ : 0 < (gaussianReferenceDensity D w).toReal :=
    ENNReal.toReal_pos (gaussianReferenceDensity_pos hD w).ne' gaussianPDF_ne_top
  change Real.log (A.rnDeriv Q w).toReal = _
  rw [hw, h₁, h₂, ENNReal.toReal_div, Real.log_div hp₀.ne' hq₀.ne', gaussianReference_logDensity D hD]
  change Real.log (sourceDensityOnJoint μ w).toReal - _ =
    Real.log (sourceDensityOnJoint μ w).toReal + _ + _
  ring

theorem reference_adjustment_integrable (μ : RealJointLaw) [IsProbabilityMeasure μ]
    (hp : inputLaw μ ≪ volume) (ha : μ ≪ productMarginals μ) (D : ℝ≥0) (hD : D ≠ 0)
    (hlog : Integrable (logSourceDensity (inputLaw μ)) (inputLaw μ))
    (hsq : squareDistortion μ ≠ ⊤) :
    Integrable (llr (productMarginals μ) (gaussianResidualReference (outputLaw μ) D)) μ := by
  have hP : Integrable (fun w : ℝ × ℝ => logSourceDensity (inputLaw μ) w.1) μ :=
    hlog.comp_measurable measurable_fst
  have hcost : Integrable (fun w => squareLoss w/(2*(D:ℝ))) μ :=
    (squareLoss_integrable_of_distortion_ne_top μ hsq).div_const _
  exact ((hP.add (integrable_const (Real.log (2*Real.pi*(D:ℝ))/2))).add hcost).congr
    (reference_adjustment_ae μ hp ha D hD).symm

theorem reference_adjustment_integral (μ : RealJointLaw) [IsProbabilityMeasure μ]
    (hp : inputLaw μ ≪ volume) (ha : μ ≪ productMarginals μ) (D : ℝ≥0) (hD : D ≠ 0)
    (hlog : Integrable (logSourceDensity (inputLaw μ)) (inputLaw μ))
    (hsq : squareDistortion μ ≠ ⊤) :
    (∫ w, llr (productMarginals μ) (gaussianResidualReference (outputLaw μ) D) w ∂μ) =
      -differentialEntropy (inputLaw μ) + Real.log (2*Real.pi*(D:ℝ))/2 +
        (squareDistortion μ).toReal/(2*(D:ℝ)) := by
  have hP : Integrable (fun w : ℝ × ℝ => logSourceDensity (inputLaw μ) w.1) μ :=
    hlog.comp_measurable measurable_fst
  have hsum : Integrable
      (fun w : ℝ × ℝ => logSourceDensity (inputLaw μ) w.1 + Real.log (2*Real.pi*(D:ℝ))/2) μ :=
    hP.add (integrable_const _)
  have hcost : Integrable (fun w => squareLoss w/(2*(D:ℝ))) μ :=
    (squareLoss_integrable_of_distortion_ne_top μ hsq).div_const _
  have hmean : (∫ w : ℝ × ℝ, logSourceDensity (inputLaw μ) w.1 ∂μ) =
      ∫ x, logSourceDensity (inputLaw μ) x ∂inputLaw μ :=
    (integral_map measurable_fst.aemeasurable hlog.aestronglyMeasurable).symm
  rw [integral_congr_ae (reference_adjustment_ae μ hp ha D hD), integral_add hsum hcost,
    integral_add hP (integrable_const (Real.log (2*Real.pi*(D:ℝ))/2)),
    hmean, integral_div (2*(D:ℝ)) squareLoss, squareDistortion_toReal μ hsq, differentialEntropy]
  simp

theorem relativeEntropy_gaussianReference_identity (μ : RealJointLaw) [IsProbabilityMeasure μ]
    (hp : inputLaw μ ≪ volume) (D : ℝ≥0) (hD : D ≠ 0)
    (hlog : Integrable (logSourceDensity (inputLaw μ)) (inputLaw μ))
    (hsq : squareDistortion μ ≠ ⊤) (hfin : mutualInformationNats μ ≠ ⊤) :
    klDiv μ (gaussianResidualReference (outputLaw μ) D) ≠ ⊤ ∧
      (klDiv μ (gaussianResidualReference (outputLaw μ) D)).toReal =
        (mutualInformationNats μ).toReal - differentialEntropy (inputLaw μ) +
          Real.log (2*Real.pi*(D:ℝ))/2 + (squareDistortion μ).toReal/(2*(D:ℝ)) := by
  have ha : μ ≪ productMarginals μ := (klDiv_ne_top_iff.mp hfin).1
  obtain ⟨h0,h1⟩ := klDiv_reference_change ha (productMarginals_ac_gaussianReference μ hp D hD)
    (reference_adjustment_integrable μ hp ha D hD hlog hsq) hfin
  refine ⟨h0, ?_⟩
  rw [reference_adjustment_integral μ hp ha D hD hlog hsq] at h1
  change _ = (klDiv μ (productMarginals μ)).toReal - _ + _ + _
  linarith only [h1]

theorem shannon_log_normalizer (D : ℝ≥0) (hD : D ≠ 0) :
    Real.log (2*Real.pi*Real.exp 1*(D:ℝ)) = Real.log (2*Real.pi*(D:ℝ)) + 1 := by
  rw [show 2*Real.pi*Real.exp 1*(D:ℝ) = (2*Real.pi*(D:ℝ))*Real.exp 1 by ring,
    Real.log_mul (mul_pos (mul_pos (by norm_num) Real.pi_pos)
      (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hD))).ne' (Real.exp_ne_zero _),
    Real.log_exp]

/-- Math Workspace anchor: #h-2e9a2da2c8ac2a43

The conditional Gaussian reference gives the Shannon lower bound even when
the reproduction is discrete or constant. -/
theorem shannon_lower_bound_squareError (μ : RealJointLaw) [IsProbabilityMeasure μ]
    (hp : inputLaw μ ≪ volume) (D : ℝ≥0) (hD : D ≠ 0)
    (hlog : Integrable (logSourceDensity (inputLaw μ)) (inputLaw μ))
    (hd : squareDistortion μ ≤ (D:ℝ≥0∞)) :
    ENNReal.ofReal (differentialEntropy (inputLaw μ) -
      Real.log (2*Real.pi*Real.exp 1*(D:ℝ))/2) ≤ mutualInformationNats μ := by
  by_cases hfin : mutualInformationNats μ = ⊤
  · rw [hfin]
    exact le_top
  have hsq := ne_top_of_le_ne_top ENNReal.coe_ne_top hd
  have hσ : (0:ℝ) < D := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hD)
  have hdist : (squareDistortion μ).toReal ≤ (D:ℝ) := ENNReal.toReal_mono ENNReal.coe_ne_top hd
  have hterm : (squareDistortion μ).toReal/(2*(D:ℝ)) ≤ 1/2 :=
    (div_le_iff₀ (by positivity)).mpr (by linarith)
  have h := (relativeEntropy_gaussianReference_identity μ hp D hD hlog hsq hfin).2
  have h0 : 0 ≤ (klDiv μ (gaussianResidualReference (outputLaw μ) D)).toReal := ENNReal.toReal_nonneg
  rw [← ENNReal.ofReal_toReal hfin, shannon_log_normalizer D hD]
  exact ENNReal.ofReal_le_ofReal (by linarith only [h,h0,hterm])

theorem shannon_equality_forces_reference (μ : RealJointLaw) [IsProbabilityMeasure μ]
    (hp : inputLaw μ ≪ volume) (D : ℝ≥0) (hD : D ≠ 0)
    (hlog : Integrable (logSourceDensity (inputLaw μ)) (inputLaw μ))
    (hd : squareDistortion μ ≤ (D:ℝ≥0∞)) (hfin : mutualInformationNats μ ≠ ⊤)
    (he : (mutualInformationNats μ).toReal = differentialEntropy (inputLaw μ) -
      Real.log (2*Real.pi*Real.exp 1*(D:ℝ))/2) :
    μ = gaussianResidualReference (outputLaw μ) D := by
  have hσ : (0:ℝ) < D := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hD)
  have hdist : (squareDistortion μ).toReal ≤ (D:ℝ) := ENNReal.toReal_mono ENNReal.coe_ne_top hd
  have hterm : (squareDistortion μ).toReal/(2*(D:ℝ)) ≤ 1/2 :=
    (div_le_iff₀ (by positivity)).mpr (by linarith)
  have hsq := ne_top_of_le_ne_top ENNReal.coe_ne_top hd
  obtain ⟨hQ,h⟩ := relativeEntropy_gaussianReference_identity μ hp D hD hlog hsq hfin
  rw [shannon_log_normalizer D hD] at he
  have hzero : (klDiv μ (gaussianResidualReference (outputLaw μ) D)).toReal = 0 :=
    le_antisymm (by linarith only [h,he,hterm]) ENNReal.toReal_nonneg
  exact klDiv_eq_zero_iff.mp ((ENNReal.toReal_eq_toReal_iff' hQ ENNReal.zero_ne_top).mp
    (by simpa only [ENNReal.toReal_zero] using hzero))

theorem shannon_lower_bound_trivial_iff (p : Measure ℝ) (D : ℝ≥0) :
    differentialEntropy p - Real.log (2*Real.pi*Real.exp 1*(D:ℝ))/2 ≤ 0 ↔
      differentialEntropy p ≤ Real.log (2*Real.pi*Real.exp 1*(D:ℝ))/2 :=
  sub_nonpos

end

end MathLibrary.InformationTheory.RateDistortion.ScalarGaussian
