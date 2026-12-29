import MathLibrary.MathematicalComputerScience.DeterministicProducts
import Mathlib.Data.Set.Card
import Mathlib.Tactic.FinCases

/-!
# Counting letters in deterministic products

A residue automaton counts just the letters satisfying its chosen Boolean
predicate. Two such automata can count different predicates simultaneously.
-/

set_option autoImplicit false

namespace MathLibrary.MathematicalComputerScience

/-- Count the selected letters modulo a positive natural number. -/
def count_dfa {α : Type*} (modulus : ℕ) [NeZero modulus] (selected : α → Bool)
    (target : Fin modulus) : DFA α (Fin modulus) where
  step := fun q a => if selected a then q + 1 else q
  start := 0
  accept := {target}

theorem count_dfa_eval_val {α : Type*} (modulus : ℕ) [NeZero modulus] (selected : α → Bool)
    (target : Fin modulus) (word : List α) :
    ((count_dfa modulus selected target).eval word).val = word.countP selected % modulus := by
  induction word using List.reverseRecOn with
  | nil =>
    rw [DFA.eval_nil, List.countP_nil]
    rfl
  | append_singleton word a ih =>
    rw [DFA.eval_append_singleton, List.countP_append, List.countP_singleton]
    change (if selected a then (count_dfa modulus selected target).eval word + 1
      else (count_dfa modulus selected target).eval word).val = _
    by_cases hit : selected a = true
    · simp only [hit, if_true, Fin.val_add, ih]
      exact (Nat.add_mod (word.countP selected) 1 modulus).symm
    · simp [hit, ih]

/-- Test that the zero count is even. -/
def zero_count_dfa : DFA Bool (Fin 2) := count_dfa 2 (fun a => a == false) 0

/-- Test that the one count is odd. -/
def one_count_dfa : DFA Bool (Fin 2) := count_dfa 2 (fun a => a == true) 1

/-- Math Workspace anchor: h-72f8667f67d0bc14 ( binary parity languages ). -/
theorem binary_parity_languages (word : List Bool) :
    (word ∈ (zero_count_dfa.inter one_count_dfa).accepts ↔
      word.countP (fun a => a == false) % 2 = 0 ∧ word.countP (fun a => a == true) % 2 = 1) ∧
    (word ∈ (zero_count_dfa.union one_count_dfa).accepts ↔
      word.countP (fun a => a == false) % 2 = 0 ∨ word.countP (fun a => a == true) % 2 = 1) := by
  have left : word ∈ zero_count_dfa.accepts ↔ word.countP (fun a => a == false) % 2 = 0 := by
    change (count_dfa 2 (fun a => a == false) 0).eval word = 0 ↔ _
    rw [← Fin.val_inj, count_dfa_eval_val]
    rfl
  have right : word ∈ one_count_dfa.accepts ↔ word.countP (fun a => a == true) % 2 = 1 := by
    change (count_dfa 2 (fun a => a == true) 1).eval word = 1 ↔ _
    rw [← Fin.val_inj, count_dfa_eval_val]
    rfl
  constructor
  · rw [DFA.accepts_inter, Language.mem_inf, left, right]
  · rw [DFA.accepts_union]
    change (word ∈ zero_count_dfa.accepts ∨ word ∈ one_count_dfa.accepts) ↔ _
    rw [left, right]

theorem binary_parity_all_pairs (accepting : Set (Fin 2 × Fin 2)) :
    Function.Surjective (product_dfa zero_count_dfa one_count_dfa accepting).eval := by
  intro q
  obtain ⟨x, y⟩ := q
  fin_cases x <;> fin_cases y
  · exact ⟨[], rfl⟩
  · exact ⟨[true], rfl⟩
  · exact ⟨[false], rfl⟩
  · exact ⟨[false, true], rfl⟩

theorem binary_parity_duplicate_range (accepting : Set (Fin 2 × Fin 2)) :
    Set.range (product_dfa zero_count_dfa zero_count_dfa accepting).eval = {(0, 0), (1, 1)} := by
  ext q
  constructor
  · rintro ⟨word, rfl⟩
    rw [product_dfa_eval]
    generalize zero_count_dfa.eval word = r
    fin_cases r <;> simp
  · intro member
    change q = (0, 0) ∨ q = (1, 1) at member
    rcases member with rfl | rfl
    · exact ⟨[], rfl⟩
    · exact ⟨[false], rfl⟩

/-- Math Workspace anchor: h-f3b11c06cb85cbee ( binary parity product extremes ). -/
theorem binary_parity_product_extremes (accepting : Set (Fin 2 × Fin 2)) :
    Nat.card (Set.range (product_dfa zero_count_dfa zero_count_dfa accepting).eval) = 2 ∧
      Nat.card (Set.range (product_dfa zero_count_dfa one_count_dfa accepting).eval) = 4 := by
  rw [binary_parity_duplicate_range, Set.range_eq_univ.mpr (binary_parity_all_pairs accepting)]
  simp

/-- Accept exactly one of the two binary parity conditions. -/
def binary_parity_xor : DFA Bool (Fin 2 × Fin 2) :=
  product_dfa zero_count_dfa one_count_dfa {(0, 0), (1, 1)}

theorem binary_parity_xor_accepts (w : List Bool) :
    w ∈ binary_parity_xor.accepts ↔
      (w ∈ zero_count_dfa.accepts ∧ w ∉ one_count_dfa.accepts) ∨
      (w ∉ zero_count_dfa.accepts ∧ w ∈ one_count_dfa.accepts) := by
  change (product_dfa zero_count_dfa one_count_dfa {(0, 0), (1, 1)}).eval w ∈
      ({(0, 0), (1, 1)} : Set (Fin 2 × Fin 2)) ↔
    (zero_count_dfa.eval w = 0 ∧ one_count_dfa.eval w ≠ 1) ∨
      (zero_count_dfa.eval w ≠ 0 ∧ one_count_dfa.eval w = 1)
  rw [product_dfa_eval]
  change ((zero_count_dfa.eval w, one_count_dfa.eval w) = (0, 0) ∨
      (zero_count_dfa.eval w, one_count_dfa.eval w) = (1, 1)) ↔ _
  generalize zero_count_dfa.eval w = p
  generalize one_count_dfa.eval w = q
  fin_cases p <;> fin_cases q <;> decide

theorem binary_parity_sample_states :
    ([[], [true], [false, true], [false, true, false], [true, false, true]] : List (List Bool)).map
      (zero_count_dfa.inter one_count_dfa).eval = [(0, 0), (0, 1), (1, 1), (0, 1), (1, 0)] := by
  decide

theorem binary_parity_shortest_xor_union_difference :
    [true] ∈ (zero_count_dfa.union one_count_dfa).accepts ∧ [true] ∉ binary_parity_xor.accepts ∧
      ∀ word : List Bool, word.length < 1 →
        (word ∈ (zero_count_dfa.union one_count_dfa).accepts ↔ word ∈ binary_parity_xor.accepts) := by
  refine ⟨?_, ?_, ?_⟩
  · change (0 : Fin 2) = 0 ∨ (1 : Fin 2) = 1
    decide
  · change ¬ (((0, 1) : Fin 2 × Fin 2) = (0, 0) ∨ ((0, 1) : Fin 2 × Fin 2) = (1, 1))
    decide
  · intro word short
    have empty : word = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst word
    change ((0 : Fin 2) = 0 ∨ (0 : Fin 2) = 1) ↔
      ((0, 0) : Fin 2 × Fin 2) = (0, 0) ∨ ((0, 0) : Fin 2 × Fin 2) = (1, 1)
    decide

/-- Math Workspace anchor: h-6da0f648060d2757 ( binary parity reference table ). -/
theorem binary_parity_reference_table :
    ∀ word ∈ ([[], [true], [false, true], [false, true, false], [true, false, true]] : List (List Bool)),
      (word ∈ (zero_count_dfa.inter one_count_dfa).accepts ↔
        word = [true] ∨ word = [false, true, false]) ∧
      (word ∈ (zero_count_dfa.union one_count_dfa).accepts ↔ word ≠ [true, false, true]) := by
  intro word row
  rw [(binary_parity_languages word).1, (binary_parity_languages word).2]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at row
  rcases row with rfl | rfl | rfl | rfl | rfl <;> decide

theorem binary_parity_example_words :
    [false, false, true] ∈ (zero_count_dfa.inter one_count_dfa).accepts ∧
      [false, false, true] ∈ (zero_count_dfa.union one_count_dfa).accepts ∧
      [false, true] ∉ (zero_count_dfa.inter one_count_dfa).accepts ∧
      [false, true] ∈ (zero_count_dfa.union one_count_dfa).accepts := by
  rw [(binary_parity_languages [false, false, true]).1, (binary_parity_languages [false, false, true]).2,
    (binary_parity_languages [false, true]).1, (binary_parity_languages [false, true]).2]
  decide

end MathLibrary.MathematicalComputerScience
