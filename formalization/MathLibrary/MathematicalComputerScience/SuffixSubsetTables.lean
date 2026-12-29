import MathLibrary.MathematicalComputerScience.SuffixNFAs

/-!
# The reachable subsets of two suffix automata

The entries are sets of original NFA states. The tables account for every
reachable subset, with an explicit arriving word for each row.
-/

set_option autoImplicit false

namespace MathLibrary.MathematicalComputerScience

def suffix_01_subset_rows : Fin 3 → Set (Fin 3) :=
  ![{0}, {0, 1}, {0, 2}]

def suffix_01_subset_next (row : Fin 3) (a : Bool) : Fin 3 :=
  if a then (if row = 1 then 2 else 0) else 1

def suffix_01_subset_arriving : Fin 3 → List Bool :=
  ![[], [false], [false, true]]

theorem suffix_01_subset_transition (i : Fin 3) (a : Bool) :
    suffix_01_nfa.toDFA.step (suffix_01_subset_rows i) a =
      suffix_01_subset_rows (suffix_01_subset_next i a) := by
  ext q
  fin_cases i <;> cases a <;> fin_cases q <;>
    simp [NFA.toDFA, suffix_01_nfa, guess_last_pair_step_set, guess_last_pair_step, suffix_01_subset_rows, suffix_01_subset_next]

theorem suffix_01_subset_eval (word : List Bool) :
    suffix_01_nfa.toDFA.eval word = suffix_01_subset_rows (word.foldl suffix_01_subset_next 0) :=
  dfa_eval_of_transition_table suffix_01_nfa.toDFA suffix_01_subset_rows 0 suffix_01_subset_next
    rfl suffix_01_subset_transition word

theorem suffix_01_subset_start_words (i : Fin 3) :
    suffix_01_nfa.toDFA.eval (suffix_01_subset_arriving i) = suffix_01_subset_rows i := by
  rw [suffix_01_subset_eval]
  fin_cases i <;> rfl

/-- Math Workspace anchor: h-fcccf593038afabb (suffix 01 subset reachable). -/
theorem suffix_01_subset_reachable :
    Set.range suffix_01_nfa.toDFA.eval = Set.range suffix_01_subset_rows :=
  dfa_reachable_range_eq_of_table suffix_01_nfa.toDFA suffix_01_subset_rows suffix_01_subset_arriving
    0 suffix_01_subset_next rfl suffix_01_subset_start_words suffix_01_subset_transition

theorem suffix_01_subset_count : Nat.card (Set.range suffix_01_nfa.toDFA.eval) = 3 := by
  rw [suffix_01_subset_reachable]
  have unique : Function.Injective suffix_01_subset_rows := by
    intro i j same
    have s1 : (1 : Fin 3) ∈ suffix_01_subset_rows i ↔ (1 : Fin 3) ∈ suffix_01_subset_rows j := by rw [same]
    have s2 : (2 : Fin 3) ∈ suffix_01_subset_rows i ↔ (2 : Fin 3) ∈ suffix_01_subset_rows j := by rw [same]
    fin_cases i <;> fin_cases j <;> simp [suffix_01_subset_rows] at s1 s2 ⊢
  rw [← Nat.card_congr (Equiv.ofInjective _ unique), Nat.card_fin]

theorem suffix_01_subset_accept_rows (i : Fin 3) :
    suffix_01_subset_rows i ∈ suffix_01_nfa.toDFA.accept ↔ i = 2 := by
  change (∃ q : Fin 3, q ∈ suffix_01_subset_rows i ∧ q = 2) ↔ _
  fin_cases i <;> simp [suffix_01_subset_rows]

theorem suffix_01_subset_samples :
    suffix_01_nfa.toDFA.eval [false, false, true] = suffix_01_subset_rows 2 ∧
      suffix_01_nfa.toDFA.eval [false, true, false] = suffix_01_subset_rows 1 ∧
      [false, false, true] ∈ suffix_01_nfa.accepts ∧ [false, true, false] ∉ suffix_01_nfa.accepts ∧
      (0 : Fin 3) ∈ suffix_01_nfa.eval [false, true] ∧ (2 : Fin 3) ∈ suffix_01_nfa.eval [false, true] := by
  have first : suffix_01_nfa.toDFA.eval [false, false, true] = suffix_01_subset_rows 2 := by
    rw [suffix_01_subset_eval]
    rfl
  have second : suffix_01_nfa.toDFA.eval [false, true, false] = suffix_01_subset_rows 1 := by
    rw [suffix_01_subset_eval]
    rfl
  refine ⟨first, second, ?_, ?_, ?_, ?_⟩
  · rw [← NFA.toDFA_correct, DFA.mem_accepts, first, suffix_01_subset_accept_rows]
  · rw [← NFA.toDFA_correct, DFA.mem_accepts, second, suffix_01_subset_accept_rows]
    decide
  · change (0 : Fin 3) ∈ suffix_01_nfa.toDFA.eval [false, true]
    rw [suffix_01_subset_eval]
    change (0 : Fin 3) ∈ ({0, 2} : Set (Fin 3))
    simp
  · change (2 : Fin 3) ∈ suffix_01_nfa.toDFA.eval [false, true]
    rw [suffix_01_subset_eval]
    change (2 : Fin 3) ∈ ({0, 2} : Set (Fin 3))
    simp

def penultimate_one_subset_rows : Fin 4 → Set (Fin 3) :=
  ![{0}, {0, 1}, {0, 2}, {0, 1, 2}]

def penultimate_one_subset_next (row : Fin 4) (a : Bool) : Fin 4 :=
  if row = 1 ∨ row = 3 then if a then 3 else 2 else if a then 1 else 0

def penultimate_one_subset_arriving : Fin 4 → List Bool :=
  ![[], [true], [true, false], [true, true]]

theorem penultimate_one_subset_transition (i : Fin 4) (a : Bool) :
    penultimate_one_nfa.toDFA.step (penultimate_one_subset_rows i) a =
      penultimate_one_subset_rows (penultimate_one_subset_next i a) := by
  ext q
  fin_cases i <;> cases a <;> fin_cases q <;>
    simp [NFA.toDFA, penultimate_one_nfa, guess_last_pair_step_set, guess_last_pair_step, penultimate_one_subset_rows,
      penultimate_one_subset_next]

theorem penultimate_one_subset_eval (word : List Bool) :
    penultimate_one_nfa.toDFA.eval word =
      penultimate_one_subset_rows (word.foldl penultimate_one_subset_next 0) :=
  dfa_eval_of_transition_table penultimate_one_nfa.toDFA penultimate_one_subset_rows 0
    penultimate_one_subset_next rfl penultimate_one_subset_transition word

theorem penultimate_one_subset_start_words (i : Fin 4) :
    penultimate_one_nfa.toDFA.eval (penultimate_one_subset_arriving i) = penultimate_one_subset_rows i := by
  rw [penultimate_one_subset_eval]
  fin_cases i <;> rfl

/-- Math Workspace anchor: h-9aad9c0249b14a01 (penultimate one subset reachable). -/
theorem penultimate_one_subset_reachable :
    Set.range penultimate_one_nfa.toDFA.eval = Set.range penultimate_one_subset_rows :=
  dfa_reachable_range_eq_of_table penultimate_one_nfa.toDFA penultimate_one_subset_rows
    penultimate_one_subset_arriving 0 penultimate_one_subset_next rfl
    penultimate_one_subset_start_words penultimate_one_subset_transition

theorem penultimate_one_subset_count : Nat.card (Set.range penultimate_one_nfa.toDFA.eval) = 4 := by
  rw [penultimate_one_subset_reachable]
  have unique : Function.Injective penultimate_one_subset_rows := by
    intro i j same
    have s1 : (1 : Fin 3) ∈ penultimate_one_subset_rows i ↔
        (1 : Fin 3) ∈ penultimate_one_subset_rows j := by rw [same]
    have s2 : (2 : Fin 3) ∈ penultimate_one_subset_rows i ↔
        (2 : Fin 3) ∈ penultimate_one_subset_rows j := by rw [same]
    fin_cases i <;> fin_cases j <;> simp [penultimate_one_subset_rows] at s1 s2 ⊢
  rw [← Nat.card_congr (Equiv.ofInjective _ unique), Nat.card_fin]

theorem penultimate_one_subset_accept_rows (i : Fin 4) :
    penultimate_one_subset_rows i ∈ penultimate_one_nfa.toDFA.accept ↔ i = 2 ∨ i = 3 := by
  change (∃ q : Fin 3, q ∈ penultimate_one_subset_rows i ∧ q = 2) ↔ _
  fin_cases i <;> simp [penultimate_one_subset_rows]

end MathLibrary.MathematicalComputerScience
