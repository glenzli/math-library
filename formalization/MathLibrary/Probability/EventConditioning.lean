import Mathlib.Probability.ConditionalProbability
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Distributions.Uniform
import Mathlib.MeasureTheory.Measure.Real

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal MeasureTheory ProbabilityTheory

namespace MathLibrary.Probability

variable {Ω : Type*} [MeasurableSpace Ω]

/-- For a measurable observation event, the conditional ratio is specified only at positive mass. -/
noncomputable def eventConditionalProbability (μ : Measure Ω) (A B : Set Ω) : Option ℝ :=
  if 0 < μ.real B then some (μ.real (A ∩ B) / μ.real B) else none

/-- At positive mass, the real-valued conditional event probability agrees with Mathlib conditioning. -/
theorem eventConditionalProbability_eq_cond (μ : Measure Ω) (A : Set Ω) {B : Set Ω}
    (hB : MeasurableSet B) (hp : 0 < μ.real B) :
    eventConditionalProbability μ A B = some ((μ[|B]).real A) := by
  rw [eventConditionalProbability, if_pos hp]
  simp only [measureReal_def, cond_apply hB, ENNReal.toReal_mul, ENNReal.toReal_inv,
    div_eq_mul_inv, inter_comm A B, mul_comm]

/-- The same conditioned law, represented on the sample space of outcomes in the observation event. -/
noncomputable def eventConditionedMeasure (μ : Measure Ω) (B : Set Ω) : Measure B :=
  (μ[|B]).comap Subtype.val

/-- Restricting the observable event to the smaller sample space gives the same conditional probability. -/
theorem eventConditionalProbability_eq_on_event (μ : Measure Ω) (A : Set Ω) {B : Set Ω}
    (hB : MeasurableSet B) (hp : 0 < μ.real B) :
    eventConditionalProbability μ A B =
      some ((eventConditionedMeasure μ B).real (Subtype.val ⁻¹' A)) := by
  rw [eventConditionalProbability_eq_cond μ A hB hp]
  congr 1
  change ((μ[|B]) A).toReal = (((μ[|B]).comap Subtype.val) (Subtype.val ⁻¹' A)).toReal
  rw [(MeasurableEmbedding.subtype_coe hB).comap_preimage, Subtype.range_coe,
    inter_comm A B, cond_inter_self hB]

/-- The law on the observed event has total mass one when the original observation has positive mass. -/
theorem eventConditionedMeasure_isProbabilityMeasure (μ : Measure Ω) [IsFiniteMeasure μ]
    {B : Set Ω} (hB : MeasurableSet B) (hp : 0 < μ.real B) :
    IsProbabilityMeasure (eventConditionedMeasure μ B) := by
  have hne : μ B ≠ 0 := (measureReal_ne_zero_iff (measure_ne_top _ _)).mp hp.ne'
  refine ⟨?_⟩
  rw [eventConditionedMeasure, (MeasurableEmbedding.subtype_coe hB).comap_apply,
    image_univ, Subtype.range_coe, cond_apply hB, inter_self,
    ENNReal.inv_mul_cancel hne (measure_ne_top _ _)]

/-- A point of the observed event retains its previous weight divided by the event's total mass. -/
theorem eventConditionedMeasure_point (μ : Measure Ω) {B : Set Ω}
    (hB : MeasurableSet B) (_hp : 0 < μ.real B) (ω : B) :
    (eventConditionedMeasure μ B).real {ω} = μ.real {(ω : Ω)} / μ.real B := by
  rw [eventConditionedMeasure, measureReal_def, (MeasurableEmbedding.subtype_coe hB).comap_apply,
    image_singleton, cond_apply hB,
    inter_eq_right.mpr (singleton_subset_iff.mpr ω.property), ENNReal.toReal_mul,
    ENNReal.toReal_inv, div_eq_mul_inv, mul_comm]
  rfl

/-- The rescaled point weights are nonnegative and add to one on a finite observation event. -/
theorem eventConditionedMeasure_normalized_weights (μ : Measure Ω) [IsFiniteMeasure μ]
    [MeasurableSingletonClass Ω] {B : Set Ω} [Fintype B]
    (hB : MeasurableSet B) (hp : 0 < μ.real B) :
    (∀ ω : B, 0 ≤ μ.real {(ω : Ω)} / μ.real B) ∧
    (∑ ω : B, μ.real {(ω : Ω)} / μ.real B) = 1 := by
  haveI := eventConditionedMeasure_isProbabilityMeasure μ hB hp
  have hDisj : Pairwise (fun ω η : B ↦ Disjoint ({ω} : Set B) {η}) :=
    fun _ _ h ↦ disjoint_singleton.mpr h
  have hCover : (⋃ ω : B, ({ω} : Set B)) = univ := by ext ω; simp
  refine ⟨fun _ ↦ div_nonneg measureReal_nonneg hp.le,?_⟩
  simp_rw [← eventConditionedMeasure_point μ hB hp]
  rw [← measureReal_iUnion_fintype hDisj (fun _ ↦ measurableSet_singleton _), hCover, probReal_univ]

/-- A null observation has zero numerators and lies outside the domain of the partial
ratio. Its totalized Mathlib conditional measure is the zero measure. -/
theorem eventConditionalProbability_zero_mass (μ : Measure Ω) [IsFiniteMeasure μ] (A : Set Ω)
    {B : Set Ω} (h : μ.real B = 0) :
    μ.real (A ∩ B) = 0 ∧ eventConditionalProbability μ A B = none ∧ μ[|B] = 0 := by
  have hB : μ B = 0 := (measureReal_eq_zero_iff (measure_ne_top _ _)).mp h
  exact ⟨measureReal_mono_null inter_subset_right h, by simp [eventConditionalProbability, h],
    cond_eq_zero_of_meas_eq_zero hB⟩

/-- On a finite probability measure, the usual event-independence criterion can use real masses. -/
theorem indepSet_iff_measureReal_inter_mul (μ : Measure Ω) [IsProbabilityMeasure μ]
    {A B : Set Ω} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    IndepSet A B μ ↔ μ.real (A ∩ B) = μ.real A * μ.real B := by
  rw [indepSet_iff_measure_inter_eq_mul hA hB μ]
  simp only [measureReal_def, ← ENNReal.toReal_mul]
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _)
    (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))).symm

/-- Conditioning on a positive-mass event leaves an independent event's probability unchanged. -/
theorem indepSet_iff_eventConditional_eq (μ : Measure Ω) [IsProbabilityMeasure μ]
    {A B : Set Ω} (hA : MeasurableSet A) (hB : MeasurableSet B) (hp : 0 < μ.real B) :
    IndepSet A B μ ↔ eventConditionalProbability μ A B = some (μ.real A) := by
  rw [indepSet_iff_measureReal_inter_mul μ hA hB, eventConditionalProbability, if_pos hp, Option.some.injEq]
  exact (div_eq_iff hp.ne').symm

/-- A measurable event of probability zero is independent of every measurable event. -/
theorem indepSet_of_measureReal_zero (μ : Measure Ω) [IsProbabilityMeasure μ]
    {A B : Set Ω} (hA : MeasurableSet A) (hB : MeasurableSet B) (h0 : μ.real A = 0) :
    IndepSet A B μ := by
  rw [indepSet_iff_measureReal_inter_mul μ hA hB, h0, zero_mul]
  exact measureReal_mono_null inter_subset_left h0

/-- Disjoint events of positive probability cannot be independent. -/
theorem not_indepSet_of_disjoint_measureReal_pos (μ : Measure Ω) [IsProbabilityMeasure μ]
    {A B : Set Ω} (hA : MeasurableSet A) (hB : MeasurableSet B) (hAB : Disjoint A B)
    (hpA : 0 < μ.real A) (hpB : 0 < μ.real B) : ¬IndepSet A B μ := by
  rw [indepSet_iff_measureReal_inter_mul μ hA hB, Set.disjoint_iff_inter_eq_empty.mp hAB,
    measureReal_empty]
  exact (mul_pos hpA hpB).ne'.symm

/-- The real event probability under the uniform law is its count divided by the sample count. -/
theorem uniform_real_event_of_card {α : Type*} [Fintype α] [Nonempty α] [MeasurableSpace α]
    [DiscreteMeasurableSpace α] (p : α → Prop) [DecidablePred p]
    {n : ℕ} (hn : (Finset.univ.filter p).card = n) :
    (PMF.uniformOfFintype α).toMeasure.real {w | p w} = (n : ℝ) / Fintype.card α := by
  rw [PMF.uniformOfFintype, measureReal_def,
    PMF.toMeasure_uniformOfFinset_apply _ _ MeasurableSet.of_discrete,
    ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast, Finset.card_univ, ← hn]
  congr 2
  apply congrArg Finset.card
  ext w
  simp

end MathLibrary.Probability
