import MathLibrary.MathematicalComputerScience.AlphabetExtension
import MathLibrary.MathematicalComputerScience.ParityProducts
import Mathlib.Data.Fin.VecNotation

/-!
# Extending two disjoint unary alphabets

Each component counts its own letter, rejecting a letter outside its old
alphabet. In the product, just six pairs are reachable.
-/

set_option autoImplicit false

namespace MathLibrary.MathematicalComputerScience

/-- The inclusion of one chosen letter into the binary alphabet. -/
def unary_letter_embedding (letter : Bool) : Unit ↪ Bool :=
  ⟨fun _ => letter, fun _ _ _ => Subsingleton.elim _ _⟩

/-- Count the chosen letter, entering the rejecting state on the other letter. -/
def even_on_one_letter (letter : Bool) : DFA Bool (Option (Fin 2)) :=
  partial_completion (fun q a => if a = letter then some (q + 1) else none) 0 {0}

theorem even_on_one_letter_is_extension (letter : Bool) :
    even_on_one_letter letter =
      alphabet_extension (unary_letter_embedding letter) (count_dfa 2 (fun _ : Unit => true) 0) := by
  have steps : (fun (q : Fin 2) (a : Bool) => if a = letter then some (q + 1) else none) =
      alphabet_extension_step (unary_letter_embedding letter) (count_dfa 2 (fun _ : Unit => true) 0) := by
    funext q a
    by_cases same : a = letter
    · subst a
      rw [if_pos rfl]
      exact (alphabet_extension_step_old (unary_letter_embedding letter)
        (count_dfa 2 (fun _ : Unit => true) 0) q ()).symm
    · rw [if_neg same, alphabet_extension_step_new]
      rintro ⟨_, equal⟩
      exact same equal.symm
  unfold even_on_one_letter alphabet_extension
  rw [steps]
  rfl

theorem even_on_one_letter_accept_state (letter : Bool) (q : Option (Fin 2)) :
    q ∈ (even_on_one_letter letter).accept ↔ q = some 0 := by
  change (∃ r : Fin 2, q = some r ∧ r = 0) ↔ _
  simp

/-- In the order of the written reachability table. `none` denotes the sink. -/
def disjoint_alphabet_parity_states : Fin 6 → Option (Fin 2) × Option (Fin 2) :=
  ![(some 0, some 0), (some 1, none), (some 0, none), (none, some 1), (none, some 0), (none, none)]

/-- One word reaching each row of the table. -/
def disjoint_alphabet_parity_words : Fin 6 → List Bool :=
  ![[], [false], [false, false], [true], [true, true], [false, true]]

/-- The target row of each transition, for zero and one respectively. -/
def disjoint_alphabet_parity_next (i : Fin 6) (a : Bool) : Fin 6 :=
  let row : Fin 6 → Fin 6 × Fin 6 := ![(1, 3), (2, 5), (1, 5), (5, 4), (5, 3), (5, 5)]
  if a then (row i).2 else (row i).1

/-- Math Workspace anchor: h-5ca826d978ee8bee ( disjoint alphabet parity table ). -/
theorem disjoint_alphabet_parity_table (accepting : Set (Option (Fin 2) × Option (Fin 2))) :
    let machine := product_dfa (even_on_one_letter false) (even_on_one_letter true) accepting
    (∀ i : Fin 6, machine.eval (disjoint_alphabet_parity_words i) = disjoint_alphabet_parity_states i) ∧
      (∀ (i : Fin 6) (a : Bool), machine.step (disjoint_alphabet_parity_states i) a =
        disjoint_alphabet_parity_states (disjoint_alphabet_parity_next i a)) := by
  dsimp
  constructor
  · intro i
    fin_cases i <;> rfl
  · intro i a
    fin_cases i <;> cases a <;> rfl

theorem disjoint_alphabet_parity_reachable (accepting : Set (Option (Fin 2) × Option (Fin 2))) :
    Set.range (product_dfa (even_on_one_letter false) (even_on_one_letter true) accepting).eval =
      Set.range disjoint_alphabet_parity_states := by
  have ⟨witness, closed⟩ := disjoint_alphabet_parity_table accepting
  ext p
  constructor
  · rintro ⟨word, rfl⟩
    induction word using List.reverseRecOn with
    | nil => exact ⟨0, rfl⟩
    | append_singleton word a ih =>
      obtain ⟨i, atRow⟩ := ih
      refine ⟨disjoint_alphabet_parity_next i a, ?_⟩
      rw [DFA.eval_append_singleton, ← atRow, closed]
  · rintro ⟨i, rfl⟩
    exact ⟨disjoint_alphabet_parity_words i, witness i⟩

theorem disjoint_alphabet_parity_reachable_count (accepting : Set (Option (Fin 2) × Option (Fin 2))) :
    Nat.card (Set.range (product_dfa (even_on_one_letter false) (even_on_one_letter true) accepting).eval)
      = 6 := by
  rw [disjoint_alphabet_parity_reachable]
  have unique : Function.Injective disjoint_alphabet_parity_states := by
    intro i j same
    fin_cases i <;> fin_cases j <;> simp_all [disjoint_alphabet_parity_states]
  rw [← Nat.card_congr (Equiv.ofInjective _ unique), Nat.card_fin]

theorem disjoint_alphabet_parity_union_rows (i : Fin 6) :
    disjoint_alphabet_parity_states i ∈ ((even_on_one_letter false).union (even_on_one_letter true)).accept ↔
      i = 0 ∨ i = 2 ∨ i = 4 := by
  change (disjoint_alphabet_parity_states i).1 ∈ (even_on_one_letter false).accept ∨
      (disjoint_alphabet_parity_states i).2 ∈ (even_on_one_letter true).accept ↔ _
  rw [even_on_one_letter_accept_state, even_on_one_letter_accept_state]
  fin_cases i <;> decide

/-- Math Workspace anchor: h-5ca826d978ee8bee ( disjoint alphabet parity inter ). -/
theorem disjoint_alphabet_parity_inter :
    ((even_on_one_letter false).inter (even_on_one_letter true)).accepts = 1 := by
  ext word
  obtain ⟨_, closed⟩ := disjoint_alphabet_parity_table
    {p | p.1 ∈ (even_on_one_letter false).accept ∧ p.2 ∈ (even_on_one_letter true).accept}
  induction word using List.reverseRecOn with
  | nil =>
    change (some (0 : Fin 2) ∈ (even_on_one_letter false).accept ∧
      some (0 : Fin 2) ∈ (even_on_one_letter true).accept) ↔ ([] : List Bool) = []
    simp [even_on_one_letter_accept_state]
  | append_singleton word a _ih =>
    let accepting : Set (Option (Fin 2) × Option (Fin 2)) :=
      {p | p.1 ∈ (even_on_one_letter false).accept ∧ p.2 ∈ (even_on_one_letter true).accept}
    have reached : (product_dfa (even_on_one_letter false) (even_on_one_letter true) accepting).eval word ∈
        Set.range disjoint_alphabet_parity_states := by
      rw [← disjoint_alphabet_parity_reachable accepting]
      exact ⟨word, rfl⟩
    obtain ⟨i, atRow⟩ := reached
    have afterLetter :
        (product_dfa (even_on_one_letter false) (even_on_one_letter true) accepting).eval (word ++ [a]) =
          disjoint_alphabet_parity_states (disjoint_alphabet_parity_next i a) := by
      rw [DFA.eval_append_singleton, ← atRow, closed]
    change (product_dfa (even_on_one_letter false) (even_on_one_letter true) accepting).eval
      (word ++ [a]) ∈ accepting ↔ word ++ [a] = []
    rw [afterLetter]
    simp only [List.append_eq_nil_iff, List.cons_ne_nil, and_false, iff_false]
    change ¬ ((disjoint_alphabet_parity_states (disjoint_alphabet_parity_next i a)).1 ∈
      (even_on_one_letter false).accept ∧ (disjoint_alphabet_parity_states (disjoint_alphabet_parity_next i a)).2 ∈
      (even_on_one_letter true).accept)
    rw [even_on_one_letter_accept_state, even_on_one_letter_accept_state]
    fin_cases i <;> cases a <;> decide

theorem disjoint_alphabet_wrong_self_loops :
    let word := [false, false, true, true]
    word ∈ (count_dfa 2 (fun a => a == false) 0).accepts ∧
      word ∈ (count_dfa 2 (fun a => a == true) 0).accepts ∧
      word ∉ ((even_on_one_letter false).union (even_on_one_letter true)).accepts := by
  change ((0 : Fin 2) = 0) ∧ ((0 : Fin 2) = 0) ∧
    ¬ ((none : Option (Fin 2)) ∈ (even_on_one_letter false).accept ∨
      (none : Option (Fin 2)) ∈ (even_on_one_letter true).accept)
  rw [even_on_one_letter_accept_state, even_on_one_letter_accept_state]
  decide

end MathLibrary.MathematicalComputerScience
