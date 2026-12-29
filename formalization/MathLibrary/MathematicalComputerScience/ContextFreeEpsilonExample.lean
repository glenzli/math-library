import MathLibrary.MathematicalComputerScience.ContextFreeEpsilonRemoval

/-!
# Positional deletion in the AAb example

The two one-position masks on the leading As produce the same rule.
All nullable-marking rounds and all resulting productions are checked
against the concrete grammar.
-/

set_option autoImplicit false

namespace MathLibrary.MathematicalComputerScience.ContextFree

abbrev deletionExample : ContextFreeGrammar Bool where
  NT := Fin 4
  initial := 0
  rules := {⟨0,[.nonterminal 1,.nonterminal 1,.terminal true]⟩,
    ⟨0,[.nonterminal 2]⟩, ⟨1,[.nonterminal 2]⟩,⟨1,[.terminal false]⟩,
    ⟨2,[.nonterminal 3]⟩,⟨3,[.nonterminal 2]⟩,⟨3,[]⟩}

/-- Math Workspace anchor: h-e30030270b429227 (deletion_example_rounds). -/
theorem deletion_example_rounds :
    [marks deletionExample false 0,marks deletionExample false 1,marks deletionExample false 2,
      marks deletionExample false 3,marks deletionExample false 4] =
      [∅,{3},{2,3},{0,1,2,3},{0,1,2,3}] := by decide

theorem deletion_example_fresh : FreshStart deletionExample := by unfold FreshStart; decide

theorem deletion_example_rules :
    (withoutEpsilon deletionExample).rules =
      {⟨0,[.nonterminal 1,.nonterminal 1,.terminal true]⟩,
        ⟨0,[.nonterminal 1,.terminal true]⟩,⟨0,[.terminal true]⟩,
        ⟨0,[.nonterminal 2]⟩,⟨0,[]⟩,
        ⟨1,[.nonterminal 2]⟩,⟨1,[.terminal false]⟩,⟨2,[.nonterminal 3]⟩,⟨3,[.nonterminal 2]⟩} := by decide

/-- False marks a kept position. True deletes one nullable nonterminal at this position. -/
def applyDeletionMask {T : Type} {N : Type} [DecidableEq N] (allowed : Finset N) :
    List (Symbol T N) → List Bool → Option (List (Symbol T N))
  | [], [] => some []
  | symbol :: tail, false :: mask => (applyDeletionMask allowed tail mask).map (symbol :: ·)
  | .nonterminal a :: tail, true :: mask =>
    if a ∈ allowed then applyDeletionMask allowed tail mask else none
  | _, _ => none

/-- Math Workspace anchor: h-e30030270b429227 (deletion_example_two_exact_masks). -/
theorem deletion_example_two_exact_masks (mask : List Bool) :
    applyDeletionMask (nullableSymbols deletionExample)
      [.nonterminal (1 : Fin 4),.nonterminal 1,.terminal true] mask =
        some [.nonterminal 1,.terminal true] ↔
      mask = [true,false,false] ∨ mask = [false,true,false] := by
  cases mask with
  | nil => decide
  | cons first mask =>
    cases mask with
    | nil => cases first <;> decide
    | cons second mask =>
      cases mask with
      | nil => cases first <;> cases second <;> decide
      | cons third mask =>
        cases mask with
        | nil => cases first <;> cases second <;> cases third <;> decide
        | cons other rest =>
          cases first <;> cases second <;> cases third <;> simp [applyDeletionMask]

end MathLibrary.MathematicalComputerScience.ContextFree
