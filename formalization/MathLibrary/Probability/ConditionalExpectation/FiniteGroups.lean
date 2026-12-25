import MathLibrary.Probability.ConditionalExpectation.Risk
import Mathlib.Probability.ProbabilityMassFunction.Integrals

open MeasureTheory Set
open scoped MeasureTheory ENNReal

namespace MathLibrary.Probability

private noncomputable def groupWeights : Fin 4 → ℝ := ![1 / 8, 3 / 8, 1 / 2, 0]

/-- The four-point observation model from the zero-mass group example. -/
noncomputable def fourPointGrouping : PMF (Fin 4) := PMF.ofFintype
  (fun i => ENNReal.ofReal (groupWeights i)) (by
    have h (i : Fin 4) : 0 ≤ groupWeights i := by
      fin_cases i <;> norm_num [groupWeights, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.vecHead, Matrix.vecTail]
    rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => h i]
    norm_num [groupWeights, Fin.sum_univ_four, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.vecHead, Matrix.vecTail])

def fourPointLabels : Fin 4 → Fin 3 := ![0, 0, 1, 2]

def fourPointReadout : Fin 4 → ℝ := ![0, 4, 2, 100]

def fourPointGroupMean (r : ℝ) : Fin 4 → ℝ := ![3, 3, 2, r]

/-- The information available from the reported group. -/
abbrev fourPointInformation : MeasurableSpace (Fin 4) :=
  MeasurableSpace.comap fourPointLabels inferInstance

private theorem fourPointGroupMean_measurable (r : ℝ) :
    Measurable[fourPointInformation] (fourPointGroupMean r) := by
  have he : fourPointGroupMean r = (![3, 2, r] : Fin 3 → ℝ) ∘ fourPointLabels := by
    funext i
    fin_cases i <;> rfl
  rw [he]
  exact Measurable.of_discrete.comp (Measurable.of_comap_le le_rfl)

private theorem fourPoint_integral (f : Fin 4 → ℝ) :
    (∫ i, f i ∂fourPointGrouping.toMeasure) = (1 / 8) * f 0 + (3 / 8) * f 1 + (1 / 2) * f 2 := by
  rw [PMF.integral_eq_sum]
  norm_num [fourPointGrouping, groupWeights, PMF.ofFintype_apply, Fin.sum_univ_four,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail,
    ENNReal.toReal_ofReal, smul_eq_mul]

private theorem fourPointGroupMean_ae_eq (r : ℝ) :
    fourPointGroupMean r =ᵐ[fourPointGrouping.toMeasure]
      fourPointGrouping.toMeasure[fourPointReadout | fourPointInformation] := by
  classical
  have hm : fourPointInformation ≤ (inferInstance : MeasurableSpace (Fin 4)) :=
    (Measurable.of_discrete (f := fourPointLabels)).comap_le
  refine ae_eq_condExp_of_forall_setIntegral_eq hm Integrable.of_finite
    (fun _ _ _ => Integrable.of_finite.integrableOn) ?_ (fourPointGroupMean_measurable r).aestronglyMeasurable
  rintro _ ⟨B, _, rfl⟩ _
  have hB : MeasurableSet (fourPointLabels ⁻¹' B) := MeasurableSet.of_discrete
  rw [← integral_indicator hB, ← integral_indicator hB, fourPoint_integral, fourPoint_integral]
  by_cases h₀ : (0 : Fin 3) ∈ B <;> by_cases h₁ : (1 : Fin 3) ∈ B <;>
    norm_num [indicator, fourPointLabels, fourPointGroupMean, fourPointReadout, h₀, h₁,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]

private theorem fourPointGroupMean_eq_at_positive_mass {M : Fin 4 → ℝ}
    (hM : M =ᵐ[fourPointGrouping.toMeasure] fourPointGroupMean 0)
    (i : Fin 4) (hi : i ≠ 3) : M i = fourPointGroupMean 0 i := by
  by_contra h
  have hn : fourPointGrouping.toMeasure {i} ≠ 0 := by
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
    fin_cases i
    · norm_num [fourPointGrouping, groupWeights, PMF.ofFintype_apply, ENNReal.ofReal_eq_zero]
    · norm_num [fourPointGrouping, groupWeights, PMF.ofFintype_apply, ENNReal.ofReal_eq_zero]
    · norm_num [fourPointGrouping, groupWeights, PMF.ofFintype_apply, ENNReal.ofReal_eq_zero]
    · exact (hi rfl).elim
  apply hn
  refine measure_mono_null (fun j hj => ?_) (ae_iff.mp hM)
  have hj' : j = i := hj
  simpa only [hj'] using h

/-- All observable versions agree on the two positive groups and are arbitrary on the null group. -/
theorem fourPointGrouping_all_versions (M : Fin 4 → ℝ) :
    (Measurable[fourPointInformation] M ∧ M =ᵐ[fourPointGrouping.toMeasure]
      fourPointGrouping.toMeasure[fourPointReadout | fourPointInformation]) ↔
    ∃ r : ℝ, M = fourPointGroupMean r := by
  constructor
  · rintro ⟨_, hM⟩
    have he := hM.trans (fourPointGroupMean_ae_eq 0).symm
    refine ⟨M 3, ?_⟩
    funext i
    have hpos (j : Fin 4) (hj : j ≠ 3) := fourPointGroupMean_eq_at_positive_mass he j hj
    fin_cases i
    · exact hpos 0 (by decide)
    · exact hpos 1 (by decide)
    · exact hpos 2 (by decide)
    · rfl
  · rintro ⟨r, rfl⟩
    exact ⟨fourPointGroupMean_measurable r, fourPointGroupMean_ae_eq r⟩

/-- The mean squared error using the indicated predictor on the four samples. -/
noncomputable def fourPointRisk (M : Fin 4 → ℝ) : ℝ :=
  ∫ i, (fourPointReadout i - M i) ^ 2 ∂fourPointGrouping.toMeasure

/-- The minimum risk over predictors based on the label is attained, with value `3 / 2`. -/
theorem fourPointGrouping_minimum_loss (r : ℝ) :
    fourPointRisk (fourPointGroupMean r) = 3 / 2 ∧
      ∀ M : Fin 4 → ℝ, Measurable[fourPointInformation] M → 3 / 2 ≤ fourPointRisk M := by
  have hval : ∀ t : ℝ, fourPointRisk (fourPointGroupMean t) = 3 / 2 := by
    intro t
    rw [fourPointRisk, fourPoint_integral]
    norm_num [fourPointReadout, fourPointGroupMean, Matrix.cons_val_two,
      Matrix.vecHead, Matrix.vecTail]
  refine ⟨hval r, fun M hM => ?_⟩
  have hm : fourPointInformation ≤ (inferInstance : MeasurableSpace (Fin 4)) :=
    (Measurable.of_discrete (f := fourPointLabels)).comap_le
  have hloss := (conditional_mean_squared_loss (μ := fourPointGrouping.toMeasure)
    (X := fourPointReadout) hm MemLp.of_discrete MemLp.of_discrete
    hM.stronglyMeasurable.aestronglyMeasurable).2.1
  have he : (∫ i, (fourPointReadout i - (fourPointGrouping.toMeasure[fourPointReadout | fourPointInformation]) i) ^ 2
      ∂fourPointGrouping.toMeasure) = 3 / 2 := by
    rw [← hval r, fourPointRisk]
    apply integral_congr_ae
    filter_upwards [fourPointGroupMean_ae_eq r] with i hi
    rw [← hi]
  rw [he] at hloss
  exact hloss

end MathLibrary.Probability
