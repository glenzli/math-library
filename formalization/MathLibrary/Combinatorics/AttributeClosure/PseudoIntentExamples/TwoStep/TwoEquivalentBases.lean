import MathLibrary.Combinatorics.AttributeClosure.PseudoIntents.MinimumBasis.RuleCount

/-! # A two-step implication chain and its reduced canonical basis -/

namespace MathLibrary.Combinatorics.AttributeClosure.PseudoIntentExamples.TwoStep

open Forward PseudoIntents

/-- The textbook rules `a ⇒ b` and `b ⇒ c`. -/
def chainRules : Finset (Rule (Fin 3)) := {⟨{0}, {1}⟩, ⟨{1}, {2}⟩}

/-- The canonical rules after removing attributes already in the premise. -/
def expandedRules : Finset (Rule (Fin 3)) := {⟨{0}, {1, 2}⟩, ⟨{1}, {2}⟩}

private theorem singleton_pseudo {x : Fin 3}
    (opens : saturate chainRules {x} ≠ {x}) :
    IsPseudoIntent (closureOperator chainRules) {x} := by
  refine (isPseudoIntent_iff _ _).mpr ⟨Ne.symm opens, ?_⟩
  intro Q strict pseudo
  rcases Finset.subset_singleton_iff.mp strict.subset with empty | equal
  · subst Q
    exact (((isPseudoIntent_iff _ _).mp pseudo).1 (by decide)).elim
  · exact (strict.ne equal).elim

/-- Exactly the first two singleton attributes are pseudo-intents. -/
theorem chain_pseudo_iff (S : Finset (Fin 3)) :
    IsPseudoIntent (closureOperator chainRules) S ↔ S = {0} ∨ S = {1} := by
  constructor
  · intro pseudo
    have cases : ∀ T ∈ (Finset.univ : Finset (Fin 3)).powerset,
        saturate chainRules T = T ∨ T = {0} ∨ T = {1} ∨
          ({0} ⊂ T ∧ ¬ saturate chainRules {0} ⊆ T) := by decide
    have ⟨notFixed, condition⟩ := (isPseudoIntent_iff _ _).mp pseudo
    rcases cases S (Finset.mem_powerset.mpr (Finset.subset_univ S)) with fixed | first | second | error
    · exact (notFixed fixed.symm).elim
    · exact Or.inl first
    · exact Or.inr second
    · exact (error.2 (condition {0} error.1 (singleton_pseudo (by decide)))).elim
  · rintro (rfl | rfl) <;> exact singleton_pseudo (by decide)

theorem canonical_chain_full : canonicalBasis (closureOperator chainRules) =
    ({⟨{0}, {0, 1, 2}⟩, ⟨{1}, {1, 2}⟩} : Finset (Rule (Fin 3))) := by
  ext rule
  rw [mem_canonicalBasis, chain_pseudo_iff]
  constructor
  · rcases rule with ⟨P, Q⟩
    rintro ⟨first | second, conclusion⟩
    · change P = {0} at first
      subst P
      have value : saturate chainRules {0} = {0, 1, 2} := by decide
      change Q = saturate chainRules {0} at conclusion
      rw [value] at conclusion
      subst Q
      decide
    · change P = {1} at second
      subst P
      have value : saturate chainRules {1} = {1, 2} := by decide
      change Q = saturate chainRules {1} at conclusion
      rw [value] at conclusion
      subst Q
      decide
  · intro present
    simp only [Finset.mem_insert, Finset.mem_singleton] at present
    rcases present with rfl | rfl <;> decide

theorem canonical_chain_reduced :
    (canonicalBasis (closureOperator chainRules)).image
      (fun r => (⟨r.premise, r.conclusion \ r.premise⟩ : Rule (Fin 3))) = expandedRules := by
  rw [canonical_chain_full]
  decide

theorem same_chain_saturation (A : Finset (Fin 3)) :
    saturate expandedRules A = saturate chainRules A := by
  have check : ∀ S ∈ (Finset.univ : Finset (Fin 3)).powerset,
      saturate expandedRules S = saturate chainRules S := by decide
  exact check A (Finset.mem_powerset.mpr (Finset.subset_univ A))

theorem chain_rules_unequal : chainRules ≠ expandedRules := by decide

theorem chain_rules_card : chainRules.card = 2 := by decide

theorem chain_rules_minimal (rules : Finset (Rule (Fin 3)))
    (represents : ∀ S, saturate rules S = saturate chainRules S) : 2 ≤ rules.card := by
  have bound := canonicalBasis_minimum (closureOperator chainRules) rules represents
  rw [canonical_chain_full] at bound
  have count : ({⟨{0}, {0, 1, 2}⟩, ⟨{1}, {1, 2}⟩} : Finset (Rule (Fin 3))).card = 2 := by decide
  rwa [count] at bound

end MathLibrary.Combinatorics.AttributeClosure.PseudoIntentExamples.TwoStep
