import MathLibrary.Probability.EventConditioning
import Mathlib.Probability.Distributions.Uniform
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Function
open scoped BigOperators ENNReal MeasureTheory ProbabilityTheory

namespace MathLibrary.Probability

/-- The permitted ordered records when the first ball cannot occur again. -/
abbrev DistinctThreeBallPair := {w : Fin 3 × Fin 3 // w.1 ≠ w.2}

instance : Nonempty DistinctThreeBallPair := ⟨⟨(0,1), by decide⟩⟩

/-- Taking the first two positions of an ordering produces a pair of different balls. -/
def threeBallPermutationPrefix (p : Equiv.Perm (Fin 3)) : DistinctThreeBallPair :=
  ⟨(p 0,p 1), fun he ↦ (show (0 : Fin 3) ≠ 1 by decide) (p.injective he)⟩

private theorem distinctThreeBallPair_card : Fintype.card DistinctThreeBallPair = 6 := by
  rw [Fintype.card_subtype]
  decide

/-- The two initial positions of a permutation uniquely determine its remaining position. -/
theorem threeBallPermutationPrefix_bijective : Bijective threeBallPermutationPrefix := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨?_,?_⟩
  · intro p q hpq
    have h0 : p 0 = q 0 := congrArg (fun w : DistinctThreeBallPair ↦ w.1.1) hpq
    have h1 : p 1 = q 1 := congrArg (fun w : DistinctThreeBallPair ↦ w.1.2) hpq
    apply Equiv.ext
    intro i
    fin_cases i
    · exact h0
    · exact h1
    · change p 2 = q 2
      obtain ⟨j,hj⟩ := q.surjective (p 2)
      fin_cases j
      · exact ((show (0 : Fin 3) ≠ 2 by decide) (p.injective (h0.trans hj))).elim
      · exact ((show (1 : Fin 3) ≠ 2 by decide) (p.injective (h1.trans hj))).elim
      · exact hj.symm
  · rw [Fintype.card_perm, Fintype.card_fin, distinctThreeBallPair_card]
    decide

/-- The projection of the uniform ordering is the uniform law on the six allowed pairs. -/
theorem threeBallPermutationPrefix_uniform :
    (PMF.uniformOfFintype (Equiv.Perm (Fin 3))).map threeBallPermutationPrefix =
      PMF.uniformOfFintype DistinctThreeBallPair := by
  ext w
  obtain ⟨p,rfl⟩ := threeBallPermutationPrefix_bijective.surjective w
  rw [PMF.map_apply, tsum_eq_single p]
  · rw [if_pos rfl, PMF.uniformOfFintype_apply, PMF.uniformOfFintype_apply,
      Fintype.card_perm, Fintype.card_fin, distinctThreeBallPair_card]
    rfl
  · intro q hq
    exact if_neg (fun he ↦ hq (threeBallPermutationPrefix_bijective.injective he).symm)

noncomputable def threeBallWithoutReplacement : Measure DistinctThreeBallPair :=
  (PMF.uniformOfFintype DistinctThreeBallPair).toMeasure

noncomputable def threeBallWithReplacement : Measure (Fin 3 × Fin 3) :=
  (PMF.uniformOfFintype (Fin 3 × Fin 3)).toMeasure

instance threeBallWithoutReplacement_isProbabilityMeasure : IsProbabilityMeasure threeBallWithoutReplacement :=
  inferInstanceAs (IsProbabilityMeasure (PMF.uniformOfFintype DistinctThreeBallPair).toMeasure)

instance threeBallWithReplacement_isProbabilityMeasure : IsProbabilityMeasure threeBallWithReplacement :=
  inferInstanceAs (IsProbabilityMeasure (PMF.uniformOfFintype (Fin 3 × Fin 3)).toMeasure)

theorem threeBallWithoutReplacement_point (w : DistinctThreeBallPair) :
    threeBallWithoutReplacement.real {w} = 1 / 6 := by
  rw [threeBallWithoutReplacement, measureReal_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    PMF.uniformOfFintype_apply, distinctThreeBallPair_card]
  norm_num [ENNReal.toReal_inv, one_div]

/-- The full product sample includes diagonal records with the same mass as every other pair. -/
theorem threeBallWithReplacement_point (w : Fin 3 × Fin 3) :
    threeBallWithReplacement.real {w} = 1 / 9 := by
  rw [threeBallWithReplacement, measureReal_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    PMF.uniformOfFintype_apply]
  norm_num [Fintype.card_prod, ENNReal.toReal_inv, one_div]

/-- The law on all ordered pairs is the product of the two single-draw laws. -/
theorem threeBallWithReplacement_product :
    threeBallWithReplacement = (PMF.uniformOfFintype (Fin 3)).toMeasure.prod
      (PMF.uniformOfFintype (Fin 3)).toMeasure := by
  apply Measure.ext_of_singleton
  rintro ⟨i,j⟩
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  rw [← measureReal_def, threeBallWithReplacement_point, ← singleton_prod_singleton,
    Measure.prod_prod, ENNReal.toReal_mul]
  have hThird (k : Fin 3) : ((PMF.uniformOfFintype (Fin 3)).toMeasure {k}).toReal = 1 / 3 := by
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), PMF.uniformOfFintype_apply]
    norm_num [ENNReal.toReal_inv, one_div]
  rw [hThird, hThird]
  norm_num

/-- Labels zero and one are red; label two is blue. -/
def threeBallRed (i : Fin 3) : Bool := decide (i.val < 2)

def withoutFirstRed : Set DistinctThreeBallPair := {w | threeBallRed w.1.1}
def withoutSecondRed : Set DistinctThreeBallPair := {w | threeBallRed w.1.2}
def replacementFirstRed : Set (Fin 3 × Fin 3) := {w | threeBallRed w.1}
def replacementSecondRed : Set (Fin 3 × Fin 3) := {w | threeBallRed w.2}

/-- The finite counts for each event in the model without replacement. -/
theorem threeBallWithoutReplacement_counts :
    Fintype.card DistinctThreeBallPair = 6 ∧
    (Finset.univ.filter fun w : DistinctThreeBallPair ↦ threeBallRed w.1.1).card = 4 ∧
    (Finset.univ.filter fun w : DistinctThreeBallPair ↦ threeBallRed w.1.2).card = 4 ∧
    (Finset.univ.filter fun w : DistinctThreeBallPair ↦ threeBallRed w.1.1 ∧ threeBallRed w.1.2).card = 2 :=
  ⟨distinctThreeBallPair_card, by decide, by decide, by decide⟩

/-- At least one ball is red when the two sampled balls are different. -/
theorem withoutReplacement_red_union : withoutFirstRed ∪ withoutSecondRed = univ := by
  have h : ∀ w : DistinctThreeBallPair, threeBallRed w.1.1 ∨ threeBallRed w.1.2 := by decide
  ext w
  exact ⟨fun _ ↦ mem_univ _,fun _ ↦ h w⟩

/-- Finite event addition gives probability one for the union in the model without replacement. -/
theorem threeBallWithoutReplacement_probabilities :
    threeBallWithoutReplacement.real withoutFirstRed = 2 / 3 ∧
    threeBallWithoutReplacement.real withoutSecondRed = 2 / 3 ∧
    threeBallWithoutReplacement.real (withoutFirstRed ∩ withoutSecondRed) = 1 / 3 ∧
    threeBallWithoutReplacement.real (withoutFirstRed ∪ withoutSecondRed) = 1 := by
  obtain ⟨hTotal,hCountA,hCountB,hCountBoth⟩ := threeBallWithoutReplacement_counts
  have hA : threeBallWithoutReplacement.real withoutFirstRed = 2 / 3 := by
    rw [threeBallWithoutReplacement, withoutFirstRed, uniform_real_event_of_card _ hCountA, hTotal]
    norm_num
  have hB : threeBallWithoutReplacement.real withoutSecondRed = 2 / 3 := by
    rw [threeBallWithoutReplacement, withoutSecondRed, uniform_real_event_of_card _ hCountB, hTotal]
    norm_num
  have hBoth : threeBallWithoutReplacement.real (withoutFirstRed ∩ withoutSecondRed) = 1 / 3 := by
    change (PMF.uniformOfFintype DistinctThreeBallPair).toMeasure.real
      {w | threeBallRed w.1.1 ∧ threeBallRed w.1.2} = _
    rw [uniform_real_event_of_card _ hCountBoth, hTotal]
    norm_num
  have hUnion := measureReal_union_add_inter (μ := threeBallWithoutReplacement)
    (s := withoutFirstRed) (t := withoutSecondRed) MeasurableSet.of_discrete
  rw [hA,hB,hBoth] at hUnion
  exact ⟨hA,hB,hBoth, by linarith⟩

/-- One half is the conditional red probability after a first red draw without replacement. -/
theorem threeBallWithoutReplacement_conditioning :
    0 < threeBallWithoutReplacement.real withoutFirstRed ∧
    eventConditionalProbability threeBallWithoutReplacement withoutSecondRed withoutFirstRed = some (1 / 2) ∧
    ¬ IndepSet withoutFirstRed withoutSecondRed threeBallWithoutReplacement := by
  obtain ⟨hA,hB,hBoth,_⟩ := threeBallWithoutReplacement_probabilities
  have hp : 0 < threeBallWithoutReplacement.real withoutFirstRed := by rw [hA]; norm_num
  refine ⟨hp,?_,?_⟩
  · rw [eventConditionalProbability, if_pos hp, inter_comm withoutSecondRed withoutFirstRed, hBoth,hA]
    norm_num
  · rw [indepSet_iff_measureReal_inter_mul threeBallWithoutReplacement
      MeasurableSet.of_discrete MeasurableSet.of_discrete,hA,hB,hBoth]
    norm_num

/-- The counts for the two red events and their intersection in the model with replacement. -/
theorem threeBallWithReplacement_counts :
    Fintype.card (Fin 3 × Fin 3) = 9 ∧
    (Finset.univ.filter fun w : Fin 3 × Fin 3 ↦ threeBallRed w.1).card = 6 ∧
    (Finset.univ.filter fun w : Fin 3 × Fin 3 ↦ threeBallRed w.2).card = 6 ∧
    (Finset.univ.filter fun w : Fin 3 × Fin 3 ↦ threeBallRed w.1 ∧ threeBallRed w.2).card = 4 :=
  ⟨by decide,by decide,by decide,by decide⟩

/-- With replacement, the red events are independent and intersect, and observing the
first red ball leaves the second red probability at two thirds. -/
theorem threeBallWithReplacement_probabilities :
    threeBallWithReplacement.real replacementFirstRed = 2 / 3 ∧
    threeBallWithReplacement.real replacementSecondRed = 2 / 3 ∧
    threeBallWithReplacement.real (replacementFirstRed ∩ replacementSecondRed) = 4 / 9 ∧
    IndepSet replacementFirstRed replacementSecondRed threeBallWithReplacement ∧
    ¬ Disjoint replacementFirstRed replacementSecondRed ∧
    eventConditionalProbability threeBallWithReplacement replacementSecondRed replacementFirstRed = some (2 / 3) := by
  obtain ⟨hTotal,hCountA,hCountB,hCountBoth⟩ := threeBallWithReplacement_counts
  have hA : threeBallWithReplacement.real replacementFirstRed = 2 / 3 := by
    rw [threeBallWithReplacement, replacementFirstRed, uniform_real_event_of_card _ hCountA,hTotal]
    norm_num
  have hB : threeBallWithReplacement.real replacementSecondRed = 2 / 3 := by
    rw [threeBallWithReplacement, replacementSecondRed, uniform_real_event_of_card _ hCountB,hTotal]
    norm_num
  have hBoth : threeBallWithReplacement.real (replacementFirstRed ∩ replacementSecondRed) = 4 / 9 := by
    change (PMF.uniformOfFintype (Fin 3 × Fin 3)).toMeasure.real {w | threeBallRed w.1 ∧ threeBallRed w.2} = _
    rw [uniform_real_event_of_card _ hCountBoth,hTotal]
    norm_num
  have hp : 0 < threeBallWithReplacement.real replacementFirstRed := by rw [hA]; norm_num
  refine ⟨hA,hB,hBoth,?_,?_,?_⟩
  · rw [indepSet_iff_measureReal_inter_mul threeBallWithReplacement
      MeasurableSet.of_discrete MeasurableSet.of_discrete,hA,hB,hBoth]
    norm_num
  · intro h
    rw [Set.disjoint_iff_inter_eq_empty.mp h,measureReal_empty] at hBoth
    norm_num at hBoth
  · rw [eventConditionalProbability, if_pos hp, inter_comm replacementSecondRed replacementFirstRed, hBoth,hA]
    norm_num

end MathLibrary.Probability
