import MathLibrary.Probability.EventConditioning
import MathLibrary.Probability.FiniteConditioning
import Mathlib.Tactic

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal MeasureTheory ProbabilityTheory

namespace MathLibrary.Probability

/-- Labels 0 through 29 are box 甲, and labels 30 through 39 are box 乙. -/
def scratchBox (i : Fin 40) : Bool := decide (30 ≤ i.val)

/-- There are three scratched labels in box 甲 and two in box 乙. -/
def itemScratched (i : Fin 40) : Bool :=
  decide (i.val < 3 ∨ (30 ≤ i.val ∧ i.val < 32))

noncomputable def scratchItemLaw : Measure (Fin 40) := (PMF.uniformOfFintype (Fin 40)).toMeasure

instance scratchItemLaw_isProbabilityMeasure : IsProbabilityMeasure scratchItemLaw :=
  inferInstanceAs (IsProbabilityMeasure (PMF.uniformOfFintype (Fin 40)).toMeasure)

def scratchSource (b : Bool) : Set (Fin 40) := {i | scratchBox i = b}

def scratchObserved : Set (Fin 40) := {i | itemScratched i}

theorem scratchItemLaw_point (i : Fin 40) : scratchItemLaw.real {i} = 1 / 40 := by
  rw [scratchItemLaw, measureReal_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    PMF.uniformOfFintype_apply]
  norm_num [ENNReal.toReal_inv, one_div]

set_option maxRecDepth 2048 in
/-- Count the parts in the two boxes and the scratched parts in each box. -/
theorem scratch_item_counts :
    (Finset.univ.filter fun i : Fin 40 ↦ scratchBox i = false).card = 30 ∧
    (Finset.univ.filter fun i : Fin 40 ↦ scratchBox i = true).card = 10 ∧
    (Finset.univ.filter fun i : Fin 40 ↦ scratchBox i = false ∧ itemScratched i).card = 3 ∧
    (Finset.univ.filter fun i : Fin 40 ↦ scratchBox i = true ∧ itemScratched i).card = 2 ∧
    (Finset.univ.filter fun i : Fin 40 ↦ itemScratched i).card = 5 := by
  decide

theorem scratch_origin_mass (b : Bool) :
    scratchItemLaw.real (scratchSource b) = if b then 1 / 4 else 3 / 4 := by
  cases b
  · rw [scratchItemLaw, scratchSource, uniform_real_event_of_card _ scratch_item_counts.1]
    norm_num
  · rw [scratchItemLaw, scratchSource, uniform_real_event_of_card _ scratch_item_counts.2.1]
    norm_num

theorem scratch_joint_mass (b : Bool) :
    scratchItemLaw.real (scratchSource b ∩ scratchObserved) = if b then 2 / 40 else 3 / 40 := by
  change (PMF.uniformOfFintype (Fin 40)).toMeasure.real {i | scratchBox i = b ∧ itemScratched i} = _
  cases b
  · rw [uniform_real_event_of_card _ scratch_item_counts.2.2.1]
    norm_num
  · rw [uniform_real_event_of_card _ scratch_item_counts.2.2.2.1]
    norm_num

private theorem scratch_source_pos (b : Bool) : 0 < scratchItemLaw.real (scratchSource b) := by
  rw [scratch_origin_mass]
  cases b <;> norm_num

/-- Conditioning on a box normalizes by the number of its parts. -/
theorem scratch_within_box_rate (b : Bool) :
    (scratchItemLaw[|scratchSource b]).real scratchObserved = if b then 1 / 5 else 1 / 10 := by
  have h := eventConditionalProbability_eq_cond scratchItemLaw scratchObserved
    (B := scratchSource b) MeasurableSet.of_discrete (scratch_source_pos b)
  rw [eventConditionalProbability, if_pos (scratch_source_pos b), inter_comm scratchObserved,
    scratch_joint_mass, scratch_origin_mass, Option.some.injEq] at h
  rw [← h]
  cases b <;> norm_num

private theorem scratch_source_pairwise : Pairwise (fun b c ↦ Disjoint (scratchSource b) (scratchSource c)) := by
  intro b c hbc
  rw [Set.disjoint_left]
  intro i hb hc
  exact hbc ((show scratchBox i = b from hb).symm.trans (show scratchBox i = c from hc))

private theorem scratch_source_cover : (⋃ b, scratchSource b) = univ := by
  ext i
  simp only [mem_iUnion, mem_univ, iff_true]
  exact ⟨scratchBox i,rfl⟩

private theorem scratch_weighted_defect_sum :
    (∑ b, scratchItemLaw.real (scratchSource b) * (scratchItemLaw[|scratchSource b]).real scratchObserved) =
      1 / 8 := by
  rw [Fintype.sum_bool, scratch_origin_mass, scratch_origin_mass,
    scratch_within_box_rate, scratch_within_box_rate]
  norm_num

/-- Total probability on the two origin events gives the scratch probability one eighth. -/
theorem scratch_probability_total :
    scratchItemLaw.real scratchObserved = 1 / 8 := by
  rw [measure_real_eq_sum_mul_cond scratchItemLaw scratchSource
    (fun _ ↦ MeasurableSet.of_discrete) scratch_source_pairwise scratch_source_cover MeasurableSet.of_discrete]
  simpa [scratch_source_pos] using scratch_weighted_defect_sum

/-- Directly counting the scratched items gives the same total probability. -/
theorem scratch_probability_direct :
    scratchItemLaw.real scratchObserved = 5 / 40 := by
  norm_num [scratchItemLaw, scratchObserved, uniform_real_event_of_card _ scratch_item_counts.2.2.2.2]

/-- The same two posteriors follow directly from the three and two scratched
parts among all five scratched parts. -/
theorem scratch_posterior_direct :
    eventConditionalProbability scratchItemLaw (scratchSource false) scratchObserved = some (3 / 5) ∧
    eventConditionalProbability scratchItemLaw (scratchSource true) scratchObserved = some (2 / 5) := by
  have hp : 0 < scratchItemLaw.real scratchObserved := by rw [scratch_probability_direct]; norm_num
  rw [eventConditionalProbability, eventConditionalProbability, if_pos hp, if_pos hp,
    scratch_probability_direct, scratch_joint_mass, scratch_joint_mass]
  norm_num

/-- Bayes gives posterior masses three fifths for 甲 and two fifths for 乙,
and the posterior weight of 乙 has increased from one quarter. -/
theorem scratch_posterior :
    0 < scratchItemLaw.real scratchObserved ∧
    (scratchItemLaw[|scratchObserved]).real (scratchSource false) = 3 / 5 ∧
    (scratchItemLaw[|scratchObserved]).real (scratchSource true) = 2 / 5 ∧
    scratchItemLaw.real (scratchSource true) <
      (scratchItemLaw[|scratchObserved]).real (scratchSource true) ∧
    (scratchItemLaw[|scratchObserved]).real (scratchSource true) <
      (scratchItemLaw[|scratchObserved]).real (scratchSource false) := by
  have hp : 0 < scratchItemLaw.real scratchObserved := by rw [scratch_probability_total]; norm_num
  have hPost (b : Bool) :
      (scratchItemLaw[|scratchObserved]).real (scratchSource b) =
        (scratchItemLaw.real (scratchSource b) * (scratchItemLaw[|scratchSource b]).real scratchObserved) /
          (1 / 8) := by
    rw [conditional_real_eq_bayes_finite_partition scratchItemLaw scratchSource
      (fun _ ↦ MeasurableSet.of_discrete) scratch_source_pairwise scratch_source_cover MeasurableSet.of_discrete hp b]
    simp only [scratch_source_pos, if_true, Finset.filter_true, scratch_weighted_defect_sum]
  have hBoxA : (scratchItemLaw[|scratchObserved]).real (scratchSource false) = 3 / 5 := by
    rw [hPost, scratch_origin_mass, scratch_within_box_rate]
    norm_num
  have hBoxB : (scratchItemLaw[|scratchObserved]).real (scratchSource true) = 2 / 5 := by
    rw [hPost, scratch_origin_mass, scratch_within_box_rate]
    norm_num
  refine ⟨hp,hBoxA,hBoxB,?_,?_⟩
  · rw [hBoxB, scratch_origin_mass]
    norm_num
  · rw [hBoxA,hBoxB]
    norm_num

end MathLibrary.Probability
