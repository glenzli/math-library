import MathLibrary.InformationTheory.RateDistortion.ScalarGaussian.GaussianOptimum.GaussianOptimum

/-!
# Identifying the output and the distortion of every interior optimizer
-/

open scoped ENNReal NNReal MeasureTheory
open MeasureTheory InformationTheory ProbabilityTheory Filter Set

namespace MathLibrary.InformationTheory.RateDistortion.ScalarGaussian

noncomputable section

theorem gaussian_convolution_cancel (q r : Measure ℝ) [IsProbabilityMeasure q] [IsProbabilityMeasure r]
    (D : ℝ≥0) (h : (gaussianReal 0 D) ∗ q = (gaussianReal 0 D) ∗ r) : q = r := by
  apply Measure.ext_of_charFun
  funext t
  have hc := congrArg (fun p : Measure ℝ => charFun p t) h
  change charFun ((gaussianReal 0 D) ∗ q) t = charFun ((gaussianReal 0 D) ∗ r) t at hc
  rw [charFun_conv, charFun_conv] at hc
  have hne : charFun (gaussianReal 0 D) t ≠ 0 := by
    rw [charFun_gaussianReal]
    exact Complex.exp_ne_zero _
  exact mul_left_cancel₀ hne hc

/-- Math Workspace anchor: #h-18836a9a0df3afe7

Every interior optimizer uses exactly the distortion budget, and the
independent residual identity determines its output variance uniquely. -/
theorem gaussianInterior_optimizer (μ : RealJointLaw) [IsProbabilityMeasure μ]
    (v D : ℝ≥0) (hD : 0 < D) (hDv : D < v) (hp : inputLaw μ = gaussianReal 0 v)
    (hd : squareDistortion μ ≤ (D:ℝ≥0∞))
    (hI : mutualInformationNats μ = scalarRateDistortion (gaussianReal 0 v) (D:ℝ≥0∞)) :
    squareDistortion μ = (D:ℝ≥0∞) ∧ outputLaw μ = gaussianReal 0 (v-D) ∧
      μ.map residualShear.symm = (gaussianReal 0 D).prod (gaussianReal 0 (v-D)) := by
  have hv := (hD.trans hDv).ne'
  have hsq := ne_top_of_le_ne_top ENNReal.coe_ne_top hd
  have hD' : (0:ℝ) < D := NNReal.coe_pos.mpr hD
  have hvD : (D:ℝ) ≤ v := NNReal.coe_le_coe.mpr hDv.le
  have hdist : (squareDistortion μ).toReal ≤ (D:ℝ) := ENNReal.toReal_mono ENNReal.coe_ne_top hd
  have hterm : (squareDistortion μ).toReal/(D:ℝ) ≤ 1 := (div_le_iff₀ hD').mpr (by simpa using hdist)
  have hlogNonneg : 0 ≤ Real.log ((v:ℝ)/(D:ℝ))/2 :=
    div_nonneg (Real.log_nonneg ((one_le_div hD').mpr hvD)) (by norm_num)
  have hvalue : 0 ≤ gaussianComparisonValue v D (squareDistortion μ).toReal := by
    unfold gaussianComparisonValue
    linarith only [hlogNonneg,hterm]
  rw [gaussianRateDistortion_interior v D hD hDv] at hI
  have hfin : mutualInformationNats μ ≠ ⊤ := hI ▸ ENNReal.ofReal_ne_top
  have hreal := ENNReal.toReal_mono hfin (gaussianResidual_lower_bound μ v D hv hD.ne' hp hsq)
  rw [ENNReal.toReal_ofReal hvalue, hI, ENNReal.toReal_ofReal hlogNonneg, gaussianComparisonValue] at hreal
  have hh : 1 ≤ (squareDistortion μ).toReal/(D:ℝ) := by linarith only [hreal]
  have hds : (squareDistortion μ).toReal = (D:ℝ) :=
    hdist.antisymm (by simpa only [one_mul] using (le_div_iff₀ hD').mp hh)
  have hDexact : squareDistortion μ = (D:ℝ≥0∞) :=
    (ENNReal.toReal_eq_toReal_iff' hsq ENNReal.coe_ne_top).mp (by simpa only [ENNReal.coe_toReal] using hds)
  have he := (gaussianResidual_lower_bound_equality_iff μ v D hv hD.ne' hp hsq hfin).mp (by
    rw [hI, ENNReal.toReal_ofReal hlogNonneg, hds, gaussianComparisonValue,
      div_self hD'.ne', sub_self, zero_div, add_zero])
  have hout : outputLaw μ = gaussianReal 0 (v-D) := by
    apply gaussian_convolution_cancel _ _ D
    calc
      _ = inputLaw (gaussianResidualReference (outputLaw μ) D) := (gaussianResidualReference_input_conv _ _).symm
      _ = gaussianReal 0 v := he ▸ hp
      _ = _ := by rw [gaussianReal_conv_gaussianReal, zero_add, add_comm D (v-D), tsub_add_cancel_of_le hDv.le]
  exact ⟨hDexact,hout,((eq_gaussianResidualReference_iff μ (outputLaw μ) D).mp he).trans (by rw [hout])⟩

/-- Math Workspace anchor: #h-ed31debaa76b5d03

A finite codebook cannot recover an atomless source with exactly zero squared error. -/
theorem nonatomic_no_finite_exact_reproduction (μ : RealJointLaw) [IsProbabilityMeasure μ]
    [NoAtoms (inputLaw μ)] (s : Set ℝ) (hs : s.Finite) (hout : outputLaw μ s = 1) :
    squareDistortion μ ≠ 0 := by
  intro h
  have hsame := zeroDistortion_marginals_eq μ h
  rw [← hsame, hs.measure_zero] at hout
  exact zero_ne_one hout

end

end MathLibrary.InformationTheory.RateDistortion.ScalarGaussian
