import MathLibrary.Combinatorics.AttributeClosure.PseudoIntents.MinimumBasis.RuleCount

/-! # Pseudo-intents and minimum bases for adding a fixed set of attributes -/

namespace MathLibrary.Combinatorics.AttributeClosure.PseudoIntentExamples.AddFixed

open Forward PseudoIntents

variable {α : Type*} [DecidableEq α]

/-- The closure which adds the same set of attributes to every input. -/
def addFixedClosure (U : Finset α) : ClosureOperator (Finset α) where
  toFun A := A ∪ U
  monotone' := fun _ _ h => Finset.union_subset_union h (fun _ hx => hx)
  le_closure' := fun _ => Finset.subset_union_left
  idempotent' := fun A => by simp [Finset.union_assoc]

@[simp] theorem addFixedClosure_apply (U A : Finset α) : addFixedClosure U A = A ∪ U := rfl

theorem no_pseudoIntent_of_add_empty (A : Finset α) :
    ¬ IsPseudoIntent (addFixedClosure (∅ : Finset α)) A := by
  intro h
  exact ((isPseudoIntent_iff _ A).1 h).1 (by simp)

/-- A nonempty fixed set makes the empty set the only pseudo-intent. -/
theorem pseudoIntent_iff_empty (U A : Finset α) (hU : U ≠ ∅) :
    IsPseudoIntent (addFixedClosure U) A ↔ A = ∅ := by
  have hEmpty : IsPseudoIntent (addFixedClosure U) (∅ : Finset α) :=
    (empty_pseudoIntent_iff _).2 (by simpa using hU.symm)
  constructor
  · intro h
    by_contra hA
    have hProper : (∅ : Finset α) ⊂ A :=
      Finset.ssubset_iff_subset_ne.2 ⟨Finset.empty_subset A, fun heq => hA heq.symm⟩
    have ⟨hNotClosed, hSmaller⟩ := (isPseudoIntent_iff _ A).1 h
    have hUInA : U ⊆ A := by simpa using hSmaller ∅ hProper hEmpty
    exact hNotClosed (Finset.union_eq_left.2 hUInA).symm
  · rintro rfl
    exact hEmpty

/-- The rule adding the fixed attributes with empty premise. -/
def fixedRule (U : Finset α) : Rule α := ⟨∅, U⟩

theorem step_fixedRule (U A : Finset α) : step {fixedRule U} A = A ∪ U := by
  ext x
  simp [mem_step, fixedRule]

variable [Fintype α]

theorem canonicalBasis_add_empty :
    canonicalBasis (addFixedClosure (∅ : Finset α)) = ∅ := by
  ext r
  simp [mem_canonicalBasis, no_pseudoIntent_of_add_empty]

theorem canonicalBasis_add_nonempty (U : Finset α) (hU : U ≠ ∅) :
    canonicalBasis (addFixedClosure U) = {fixedRule U} := by
  ext r
  rw [mem_canonicalBasis, Finset.mem_singleton]
  rcases r with ⟨A, B⟩
  constructor
  · rintro ⟨hPseudo, hClosure⟩
    have hA : A = ∅ := (pseudoIntent_iff_empty U A hU).1 hPseudo
    subst A
    have hB : B = U := by simpa using hClosure
    subst B
    rfl
  · intro h
    have hPseudo : IsPseudoIntent (addFixedClosure U) (∅ : Finset α) :=
      (pseudoIntent_iff_empty U ∅ hU).2 rfl
    change IsPseudoIntent (addFixedClosure U) ((⟨A, B⟩ : Rule α).premise) ∧
      (⟨A, B⟩ : Rule α).conclusion = addFixedClosure U ((⟨A, B⟩ : Rule α).premise)
    rw [h]
    exact ⟨hPseudo, by simp [fixedRule]⟩

theorem saturate_empty_basis (A : Finset α) : saturate ∅ A = A := by
  simpa [canonicalBasis_add_empty] using canonical_saturation (addFixedClosure (∅ : Finset α)) A

theorem saturate_fixedRule (U A : Finset α) (hU : U ≠ ∅) :
    saturate {fixedRule U} A = A ∪ U := by
  simpa [canonicalBasis_add_nonempty U hU] using canonical_saturation (addFixedClosure U) A

theorem one_le_card_of_represents (U : Finset α) (hU : U ≠ ∅) (rules : Finset (Rule α))
    (h : ∀ A, saturate rules A = A ∪ U) : 1 ≤ rules.card := by
  simpa only [canonicalBasis_add_nonempty U hU, Finset.card_singleton] using
    canonicalBasis_minimum (addFixedClosure U) rules h

end MathLibrary.Combinatorics.AttributeClosure.PseudoIntentExamples.AddFixed
