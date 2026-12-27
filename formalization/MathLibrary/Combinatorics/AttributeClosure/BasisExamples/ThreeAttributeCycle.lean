import MathLibrary.Combinatorics.AttributeClosure.Forward.Saturation
import MathLibrary.Combinatorics.AttributeClosure.ScanCost.WorstPivot
import Mathlib.Data.Finset.Powerset

/-! # An irredundant basis with a shorter equivalent basis -/

namespace MathLibrary.Combinatorics.AttributeClosure.BasisExamples

open Forward

private def implication (x y : Fin 3) : Rule (Fin 3) := ⟨{x}, {y}⟩

/-- The four rules `a → b`, `a → c`, `b → a`, `c → a`. -/
def fourRules : Finset (Rule (Fin 3)) :=
  {implication 0 1, implication 0 2, implication 1 0, implication 2 0}

/-- The three rules around the directed cycle. -/
def cycleRules : Finset (Rule (Fin 3)) :=
  {implication 0 1, implication 1 2, implication 2 0}

theorem fourRules_card : fourRules.card = 4 := by decide

theorem cycleRules_card : cycleRules.card = 3 := by decide

/-- Forward saturation with the four rules is the empty-versus-full closure. -/
theorem fourRules_forward (S : Finset (Fin 3)) : saturate fourRules S = fullClosure 2 S := by
  have check : ∀ T ∈ (Finset.univ : Finset (Fin 3)).powerset,
      saturate fourRules T = fullClosure 2 T := by decide
  exact check S (Finset.mem_powerset.mpr (Finset.subset_univ S))

/-- Forward saturation with the three-cycle gives the same result for every seed. -/
theorem cycleRules_forward (S : Finset (Fin 3)) : saturate cycleRules S = fullClosure 2 S := by
  have check : ∀ T ∈ (Finset.univ : Finset (Fin 3)).powerset,
      saturate cycleRules T = fullClosure 2 T := by decide
  exact check S (Finset.mem_powerset.mpr (Finset.subset_univ S))

/-- The explicit new model when the specified rule is removed. -/
def deletionWitness (rule : Rule (Fin 3)) : Finset (Fin 3) :=
  if rule = implication 0 1 then {0, 2}
  else if rule = implication 0 2 then {0, 1}
  else if rule = implication 1 0 then {1}
  else {2}

theorem deletionWitness_difference : ∀ rule ∈ fourRules,
    saturate (fourRules.erase rule) (deletionWitness rule) = deletionWitness rule ∧
      fullClosure 2 (deletionWitness rule) ≠ deletionWitness rule := by decide

/-- Each removed rule admits a new model, whose original closure strictly contains it. -/
theorem deletion_admits_new_model {rule : Rule (Fin 3)} (member : rule ∈ fourRules) :
    Model (fourRules.erase rule) (deletionWitness rule) ∧
      ¬ Model fourRules (deletionWitness rule) := by
  have ⟨fixed, notFixed⟩ := deletionWitness_difference rule member
  refine ⟨(saturate_eq_iff_model _ _).mp fixed, fun model => notFixed ?_⟩
  rw [← fourRules_forward]
  exact (saturate_eq_iff_model _ _).mpr model

/-- Each singleton requires a rule with that singleton as its entire premise. -/
theorem minimum_needed (rules : Finset (Rule (Fin 3)))
    (same : ∀ S, saturate rules S = fullClosure 2 S) : 3 ≤ rules.card := by
  classical
  have emptyModel : Model rules ∅ := by
    apply (saturate_eq_iff_model _ _).mp
    rw [same]
    decide
  have needsRule (x : Fin 3) : ∃ rule ∈ rules, rule.premise = {x} := by
    have notModel : ¬ Model rules {x} := by
      intro model
      have fixed : fullClosure 2 {x} = {x} := (same {x}).symm.trans
        ((saturate_eq_iff_model rules {x}).mpr model)
      have impossible : ∀ y ∈ (Finset.univ : Finset (Fin 3)), fullClosure 2 {y} ≠ {y} := by decide
      exact impossible x (Finset.mem_univ _) fixed
    have hit : ∃ rule ∈ rules, rule.premise ⊆ {x} ∧ ¬ rule.conclusion ⊆ {x} := by
      by_contra none
      apply notModel
      intro rule member premise
      by_contra failed
      exact none ⟨rule, member, premise, failed⟩
    obtain ⟨rule, member, premise, rejected⟩ := hit
    rcases Finset.subset_singleton_iff.mp premise with empty | singleton
    · have noConclusion : rule.conclusion ⊆ ∅ :=
        emptyModel rule member (by rw [empty])
      exact (rejected (noConclusion.trans (Finset.empty_subset _))).elim
    · exact ⟨rule, member, singleton⟩
  choose witness member premise using needsRule
  have count : (Finset.univ : Finset (Fin 3)).card ≤ rules.card := by
    refine Finset.card_le_card_of_injOn witness (fun x _ => member x) ?_
    intro x _ y _ equal
    exact Finset.singleton_injective ((premise x).symm.trans ((congrArg Rule.premise equal).trans (premise y)))
  simpa using count

end MathLibrary.Combinatorics.AttributeClosure.BasisExamples
