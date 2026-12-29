import Mathlib.Computability.DFA
import Mathlib.Data.List.Basic
import Mathlib.Data.Set.Finite.Basic

/-!
# Binary words and two concrete transition tables

The examples use `false` and `true` for the two input letters. States of the
parity machine also use Booleans, with `false` representing even length.
-/

set_option autoImplicit false

namespace MathLibrary.MathematicalComputerScience

/-- The two-state machine that flips after every letter. -/
def even_length_dfa : DFA Bool Bool where
  step := fun q _ => !q
  start := false
  accept := {false}

theorem even_length_dfa_run (w : List Bool) :
    even_length_dfa.eval w = false ↔ w.length % 2 = 0 := by
  induction w using List.reverseRecOn with
  | nil => decide
  | append_singleton w a ih =>
    rw [DFA.eval_append_singleton]
    change (!even_length_dfa.eval w) = false ↔ (w ++ [a]).length % 2 = 0
    simp only [List.length_append, List.length_singleton]
    by_cases state : even_length_dfa.eval w = false
    · have even := ih.mp state
      rw [state]
      simp; omega
    · have odd := mt ih.mpr state
      have trueState : even_length_dfa.eval w = true := by
        cases h : even_length_dfa.eval w <;> simp_all
      rw [trueState]
      simp; omega

/-- Math Workspace anchor: h-2a6c508a307bf94b (The parity machine recognizes even length). -/
theorem even_length_dfa_accepts (w : List Bool) :
    w ∈ even_length_dfa.accepts ↔ w.length % 2 = 0 :=
  even_length_dfa_run w

theorem even_length_dfa_samples :
    [true, false, true] ∉ even_length_dfa.accepts ∧
      [true, false, true, false] ∈ even_length_dfa.accepts ∧
      [] ∈ even_length_dfa.accepts := by
  simp only [even_length_dfa_accepts]
  decide

theorem even_length_dfa_infinite : even_length_dfa.accepts.Infinite := by
  let witness (k : ℕ) : List Bool := List.replicate (2 * k) false
  have injective : Function.Injective witness := by
    intro i j same
    have lengths := congrArg List.length same
    simp only [witness, List.length_replicate] at lengths
    omega
  apply (Set.infinite_range_of_injective injective).mono
  rintro _ ⟨k, rfl⟩
  exact (even_length_dfa_accepts (witness k)).mpr (by simp [witness])

/-- Math Workspace anchor: h-1902474530cf5cd8 (Short words commuting with the two-letter word). -/
theorem words_commuting_with_ab_at_short_lengths (v : List Bool) :
    let u := [false, true]
    ((u ++ v).length = 2 ∧ u ++ v = v ++ u ↔ v = []) ∧
      ¬ ((u ++ v).length = 3 ∧ u ++ v = v ++ u) ∧
      ((u ++ v).length = 4 ∧ u ++ v = v ++ u ↔ v = u) := by
  dsimp
  refine ⟨⟨?_, ?_⟩, ?_, ⟨?_, ?_⟩⟩
  · intro ⟨total, _⟩
    apply List.eq_nil_of_length_eq_zero
    omega
  · rintro rfl
    decide
  · intro ⟨total, commutes⟩
    have length : v.length = 1 := by omega
    obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp length
    cases a <;> simp at commutes
  · intro ⟨total, commutes⟩
    have length : v.length = 2 := by omega
    obtain ⟨a, b, rfl⟩ := List.length_eq_two.mp length
    cases a <;> cases b <;> simp_all
  · rintro rfl
    decide

/-- The letter `false` advances the three-cycle and `true` returns to zero. -/
def reset_on_b_dfa : DFA Bool (Fin 3) where
  step := fun q letter => if letter then 0 else q + 1
  start := 0
  accept := {2}

/-- Math Workspace anchor: h-c7466f6901b5162e (Terminal states from the resetting suffixes). -/
theorem reset_on_b_suffix_states (q : Fin 3) (u : List Bool) :
    reset_on_b_dfa.evalFrom q (u ++ [true, false, false]) = 2 ∧
      reset_on_b_dfa.evalFrom q (u ++ [true, false, false, true]) = 0 := by
  rw [DFA.evalFrom_of_append, DFA.evalFrom_of_append]
  exact ⟨rfl, rfl⟩

theorem reset_on_b_suffix_acceptance (u : List Bool) :
    u ++ [true, false, false] ∈ reset_on_b_dfa.accepts ∧
      u ++ [true, false, false, true] ∉ reset_on_b_dfa.accepts := by
  obtain ⟨good, bad⟩ := reset_on_b_suffix_states reset_on_b_dfa.start u
  change (reset_on_b_dfa.evalFrom reset_on_b_dfa.start (u ++ [true, false, false]) = 2) ∧
    (reset_on_b_dfa.evalFrom reset_on_b_dfa.start (u ++ [true, false, false, true]) ≠ 2)
  rw [good, bad]
  decide

end MathLibrary.MathematicalComputerScience
