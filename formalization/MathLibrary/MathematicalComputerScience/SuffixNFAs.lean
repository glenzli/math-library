import MathLibrary.MathematicalComputerScience.SubsetAutomata
import Mathlib.Data.Fin.VecNotation
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.FinCases

/-!
# Guessing the last two positions of a binary word

The start state can wait. At a selected letter there is an additional way
to begin a possible final two-letter suffix; the testing branch stops after
its second letter.
-/

set_option autoImplicit false

namespace MathLibrary.MathematicalComputerScience

/-- Guess the penultimate letter and test the last letter on the next transition. -/
def guess_last_pair_nfa (penultimate : Bool) (allowedLast : Bool → Bool) : NFA Bool (Fin 3) where
  step := fun q a =>
    if q = 0 then
      if a = penultimate then {0, 1} else {0}
    else if q = 1 ∧ allowedLast a = true then {2} else ∅
  start := {0}
  accept := {2}

theorem guess_last_pair_step (b : Bool) (allowedLast : Bool → Bool) (q t : Fin 3) (a : Bool) :
    t ∈ (guess_last_pair_nfa b allowedLast).step q a ↔
      (q = 0 ∧ (t = 0 ∨ t = 1 ∧ a = b)) ∨ (q = 1 ∧ t = 2 ∧ allowedLast a = true) := by
  fin_cases q <;> fin_cases t <;> by_cases letter : a = b <;>
    by_cases last : allowedLast a = true <;> simp_all [guess_last_pair_nfa]

theorem guess_last_pair_step_set (b : Bool) (allowedLast : Bool → Bool) (S : Set (Fin 3))
    (a : Bool) (t : Fin 3) :
    t ∈ (guess_last_pair_nfa b allowedLast).stepSet S a ↔
      (0 ∈ S ∧ (t = 0 ∨ t = 1 ∧ a = b)) ∨ (1 ∈ S ∧ t = 2 ∧ allowedLast a = true) := by
  simp only [NFA.mem_stepSet, guess_last_pair_step]
  constructor
  · rintro ⟨q, hq, ⟨rfl, h⟩ | ⟨rfl, h⟩⟩
    · exact Or.inl ⟨hq, h⟩
    · exact Or.inr ⟨hq, h⟩
  · rintro (⟨hz, h⟩ | ⟨ho, h⟩)
    · exact ⟨0, hz, Or.inl ⟨rfl, h⟩⟩
    · exact ⟨1, ho, Or.inr ⟨rfl, h⟩⟩

private theorem snoc_ends_in (word : List Bool) (a b : Bool) :
    (∃ u, word ++ [a] = u ++ [b]) ↔ a = b := by
  constructor
  · rintro ⟨u, same⟩
    have equal : word.concat a = u.concat b := by simpa only [List.concat_eq_append] using same
    exact (List.concat_inj.mp equal).2
  · intro same
    exact ⟨word, by rw [same]⟩

private theorem snoc_ends_in_pair (word : List Bool) (a b : Bool) (allowedLast : Bool → Bool) :
    (∃ u t, word ++ [a] = u ++ [b, t] ∧ allowedLast t = true) ↔
      (∃ u, word = u ++ [b]) ∧ allowedLast a = true := by
  constructor
  · rintro ⟨u, t, same, allowed⟩
    have equal : word.concat a = (u ++ [b]).concat t := by
      simpa only [List.concat_eq_append, List.append_assoc] using same
    obtain ⟨parts, ends⟩ := List.concat_inj.mp equal
    exact ⟨⟨u, parts⟩, ends.symm ▸ allowed⟩
  · rintro ⟨⟨u, rfl⟩, allowed⟩
    exact ⟨u, a, by simp only [List.append_assoc]; rfl, allowed⟩

theorem guess_last_pair_invariant (b : Bool) (allowedLast : Bool → Bool) (word : List Bool) :
    let M := guess_last_pair_nfa b allowedLast
    0 ∈ M.eval word ∧
      (1 ∈ M.eval word ↔ ∃ u, word = u ++ [b]) ∧
      (2 ∈ M.eval word ↔ ∃ u a, word = u ++ [b, a] ∧ allowedLast a = true) := by
  dsimp
  induction word using List.reverseRecOn with
  | nil => simp [guess_last_pair_nfa]
  | append_singleton word a ih =>
    simp only [NFA.eval_append_singleton, guess_last_pair_step_set]
    refine ⟨?_, ?_, ?_⟩
    · simpa using ih.1
    · rw [snoc_ends_in]
      simp [ih.1]
    · rw [snoc_ends_in_pair]
      simp [ih.2.1]

theorem guess_last_pair_language (b : Bool) (allowedLast : Bool → Bool) (word : List Bool) :
    word ∈ (guess_last_pair_nfa b allowedLast).accepts ↔
      ∃ u a, word = u ++ [b, a] ∧ allowedLast a = true := by
  change (∃ t : Fin 3, t = 2 ∧ t ∈ (guess_last_pair_nfa b allowedLast).eval word) ↔ _
  simpa using (guess_last_pair_invariant b allowedLast word).2.2

/-- The automaton for the final suffix zero then one. -/
def suffix_01_nfa : NFA Bool (Fin 3) := guess_last_pair_nfa false (fun a => a)

/-- The automaton for any final pair in which the first letter is one. -/
def penultimate_one_nfa : NFA Bool (Fin 3) := guess_last_pair_nfa true (fun _ => true)

/-- Math Workspace anchor: h-fcccf593038afabb (suffix 01 nfa accepts). -/
theorem suffix_01_nfa_accepts (word : List Bool) :
    word ∈ suffix_01_nfa.accepts ↔ ∃ u, word = u ++ [false, true] := by
  rw [suffix_01_nfa, guess_last_pair_language]
  constructor
  · rintro ⟨u, a, same, rfl⟩
    exact ⟨u, same⟩
  · rintro ⟨u, same⟩
    exact ⟨u, true, same, rfl⟩

/-- Math Workspace anchor: h-9aad9c0249b14a01 (penultimate one nfa accepts). -/
theorem penultimate_one_nfa_accepts (word : List Bool) :
    word ∈ penultimate_one_nfa.accepts ↔ ∃ (u : List Bool) (a : Bool), word = u ++ [true, a] := by
  simp [penultimate_one_nfa, guess_last_pair_language]

end MathLibrary.MathematicalComputerScience
