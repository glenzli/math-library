import Mathlib.InformationTheory.KullbackLeibler.Basic
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Real-valued squared-error rate distortion

Joint laws are arbitrary Borel probability measures. Neither the reproduction
marginal nor the joint law is required to have a density with respect to Lebesgue measure.
-/

open scoped ENNReal NNReal
open MeasureTheory InformationTheory ProbabilityTheory Set Filter

namespace MathLibrary.InformationTheory.RateDistortion.ScalarGaussian

noncomputable section

abbrev RealJointLaw := Measure (ℝ × ℝ)

def inputLaw (μ : RealJointLaw) : Measure ℝ := μ.map Prod.fst
def outputLaw (μ : RealJointLaw) : Measure ℝ := μ.map Prod.snd

instance inputLaw_probability (μ : RealJointLaw) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (inputLaw μ) := μ.isProbabilityMeasure_map measurable_fst.aemeasurable

instance outputLaw_probability (μ : RealJointLaw) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (outputLaw μ) := μ.isProbabilityMeasure_map measurable_snd.aemeasurable

/-- The reference in the mutual information is the product of the actual two marginals. -/
def productMarginals (μ : RealJointLaw) : RealJointLaw := (inputLaw μ).prod (outputLaw μ)

instance productMarginals_probability (μ : RealJointLaw) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (productMarginals μ) := by
  unfold productMarginals
  infer_instance

/-- Mutual information in nats, with its infinite value retained. -/
def mutualInformationNats (μ : RealJointLaw) : ℝ≥0∞ := klDiv μ (productMarginals μ)

/-- Conversion to bits divides by the natural logarithm of two. -/
def mutualInformationBits (μ : RealJointLaw) : ℝ≥0∞ :=
  mutualInformationNats μ / ENNReal.ofReal (Real.log 2)

def squareLoss (w : ℝ × ℝ) : ℝ := (w.1 - w.2)^2

theorem measurable_squareLoss : Measurable squareLoss := by unfold squareLoss; fun_prop

/-- The extended nonnegative expectation retains designs of infinite distortion. -/
def squareDistortion (μ : RealJointLaw) : ℝ≥0∞ :=
  ∫⁻ w, ENNReal.ofReal (squareLoss w) ∂μ

theorem squareLoss_integrable_of_distortion_ne_top (μ : RealJointLaw)
    (h : squareDistortion μ ≠ ⊤) : Integrable squareLoss μ :=
  (lintegral_ofReal_ne_top_iff_integrable measurable_squareLoss.aestronglyMeasurable
    (Eventually.of_forall fun w => sq_nonneg (w.1 - w.2))).mp h

theorem squareDistortion_eq_ofReal (μ : RealJointLaw) (h : Integrable squareLoss μ) :
    squareDistortion μ = ENNReal.ofReal (∫ w, squareLoss w ∂μ) :=
  (ofReal_integral_eq_lintegral_ofReal h
    (Eventually.of_forall fun w => sq_nonneg (w.1 - w.2))).symm

theorem squareDistortion_toReal (μ : RealJointLaw) (h : squareDistortion μ ≠ ⊤) :
    (squareDistortion μ).toReal = ∫ w, squareLoss w ∂μ := by
  rw [squareDistortion_eq_ofReal μ (squareLoss_integrable_of_distortion_ne_top μ h)]
  exact ENNReal.toReal_ofReal (integral_nonneg fun w => sq_nonneg (w.1 - w.2))

/-- All Borel joint probability laws with the given first marginal and distortion budget. -/
def isAdmissible (p : Measure ℝ) (D : ℝ≥0∞) (μ : RealJointLaw) : Prop :=
  IsProbabilityMeasure μ ∧ inputLaw μ = p ∧ squareDistortion μ ≤ D

def scalarRateDistortion (p : Measure ℝ) (D : ℝ≥0∞) : ℝ≥0∞ :=
  sInf {r | ∃ μ, isAdmissible p D μ ∧ mutualInformationNats μ = r}

theorem scalarRateDistortion_le {p : Measure ℝ} {D : ℝ≥0∞} {μ : RealJointLaw}
    (h : isAdmissible p D μ) : scalarRateDistortion p D ≤ mutualInformationNats μ :=
  sInf_le ⟨μ, h, rfl⟩

theorem le_scalarRateDistortion {p : Measure ℝ} {D a : ℝ≥0∞}
    (h : ∀ μ, isAdmissible p D μ → a ≤ mutualInformationNats μ) :
    a ≤ scalarRateDistortion p D := by
  refine le_sInf ?_
  rintro r ⟨μ, hμ, rfl⟩
  exact h μ hμ

/-- Math Workspace anchor: #h-8ddf28bde5836b8e

Failure of absolute continuity relative to the product of the marginals
gives infinite mutual information. -/
theorem mutualInformationNats_eq_top_of_not_ac (μ : RealJointLaw)
    (h : ¬ μ ≪ productMarginals μ) : mutualInformationNats μ = ⊤ :=
  klDiv_of_not_ac h

/-- The actual joint law with a constant reproduction. -/
def constantReproduction (p : Measure ℝ) (y : ℝ) : RealJointLaw :=
  p.prod (Measure.dirac y)

instance constantReproduction_probability (p : Measure ℝ) [IsProbabilityMeasure p] (y : ℝ) :
    IsProbabilityMeasure (constantReproduction p y) := by
  unfold constantReproduction
  infer_instance

theorem constantReproduction_input (p : Measure ℝ) [IsProbabilityMeasure p] (y : ℝ) :
    inputLaw (constantReproduction p y) = p := by
  simp [inputLaw, constantReproduction]

theorem constantReproduction_output (p : Measure ℝ) [IsProbabilityMeasure p] (y : ℝ) :
    outputLaw (constantReproduction p y) = Measure.dirac y := by
  simp [outputLaw, constantReproduction]

theorem constantReproduction_information (p : Measure ℝ) [IsProbabilityMeasure p] (y : ℝ) :
    mutualInformationNats (constantReproduction p y) = 0 := by
  rw [mutualInformationNats, productMarginals, constantReproduction_input,
    constantReproduction_output]
  exact klDiv_self _

theorem constantReproduction_distortion (p : Measure ℝ) [IsProbabilityMeasure p] (y : ℝ) :
    squareDistortion (constantReproduction p y) = ∫⁻ x, ENNReal.ofReal ((x-y)^2) ∂p := by
  rw [squareDistortion, constantReproduction, lintegral_prod _ (by
    exact (ENNReal.measurable_ofReal.comp measurable_squareLoss).aemeasurable)]
  refine lintegral_congr fun x => ?_
  rw [lintegral_dirac']
  · rfl
  · exact ENNReal.measurable_ofReal.comp (measurable_squareLoss.comp (by fun_prop))

theorem scalarRateDistortion_dirac (x : ℝ) (D : ℝ≥0∞) :
    scalarRateDistortion (Measure.dirac x) D = 0 := by
  apply le_antisymm _ bot_le
  have h : isAdmissible (Measure.dirac x) D (constantReproduction (Measure.dirac x) x) := by
    refine ⟨inferInstance, constantReproduction_input _ _, ?_⟩
    rw [constantReproduction_distortion, lintegral_dirac]
    simp
  exact (scalarRateDistortion_le h).trans (constantReproduction_information _ _).le

end

end MathLibrary.InformationTheory.RateDistortion.ScalarGaussian
