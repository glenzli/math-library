import MathLibrary.MathematicalComputerScience.SubsetAutomata
import MathLibrary.MathematicalComputerScience.NondeterministicProducts

/-!
# Empty end sets and rejecting runs

Concrete machines separate rejecting runs from words with no complete run.
They also show why both complement and union depend on the chosen construction.
-/

set_option autoImplicit false

namespace MathLibrary.MathematicalComputerScience

/-- The initial state accepts and has no successor on either input letter. -/
def no_moves_nfa : NFA Bool Unit where
  step := fun _ _ => ∅
  start := {()}
  accept := {()}

theorem no_moves_nfa_eval_cons (a : Bool) (word : List Bool) :
    no_moves_nfa.eval (a :: word) = ∅ := by
  change no_moves_nfa.evalFrom {()} (a :: word) = _
  rw [NFA.evalFrom_cons, NFA.stepSet_singleton]
  exact nfa_eval_from_empty no_moves_nfa word

theorem no_moves_nfa_accepts : no_moves_nfa.accepts = 1 := by
  ext word
  change (∃ q : Unit, q ∈ ({()} : Set Unit) ∧ q ∈ no_moves_nfa.eval word) ↔ word = []
  cases word with
  | nil => simp [no_moves_nfa]
  | cons a word => simp [no_moves_nfa_eval_cons]

/-- Math Workspace anchor: h-32056738775c15a8 (no moves nfa subset reachable). -/
theorem no_moves_nfa_subset_reachable :
    Set.range no_moves_nfa.toDFA.eval = {({()} : Set Unit), ∅} := by
  ext S
  change (∃ word, no_moves_nfa.eval word = S) ↔ S = {()} ∨ S = ∅
  constructor
  · rintro ⟨word, rfl⟩
    cases word with
    | nil => exact Or.inl rfl
    | cons a word => exact Or.inr (no_moves_nfa_eval_cons a word)
  · rintro (rfl | rfl)
    · exact ⟨[], rfl⟩
    · exact ⟨[false], no_moves_nfa_eval_cons false []⟩

theorem no_moves_nfa_subset_transitions (a : Bool) :
    no_moves_nfa.toDFA.step {()} a = ∅ ∧ no_moves_nfa.toDFA.step ∅ a = ∅ := by
  change no_moves_nfa.stepSet {()} a = ∅ ∧ no_moves_nfa.stepSet ∅ a = ∅
  simp [no_moves_nfa]

theorem no_moves_nfa_subset_acceptance :
    (∃ p : Unit, p ∈ ({()} : Set Unit) ∧ p ∈ no_moves_nfa.accept) ∧
      (∅ : Set Unit) ⊆ no_moves_nfa.accept ∧
      (∅ : Set Unit) ∉ no_moves_nfa.toDFA.accept := by
  change (∃ p, p ∈ ({()} : Set Unit) ∧ p ∈ ({()} : Set Unit)) ∧
    (∅ : Set Unit) ⊆ ({()} : Set Unit) ∧
    ¬ ∃ p : Unit, p ∈ (∅ : Set Unit) ∧ p ∈ ({()} : Set Unit)
  simp

theorem deleting_empty_subset_changes_one_state_machine (D : DFA Bool Unit)
    (initialAccepts : D.start ∈ D.accept) :
    (∀ word : List Bool, word ∈ D.accepts) ∧ [false] ∉ no_moves_nfa.toDFA.accepts := by
  constructor
  · intro word
    change D.eval word ∈ D.accept
    rw [Subsingleton.elim (D.eval word) D.start]
    exact initialAccepts
  · rw [NFA.toDFA_correct, no_moves_nfa_accepts]
    exact List.cons_ne_nil false []

/-- From state zero, zero branches to both states; state one returns on one. -/
def branching_return_nfa : NFA Bool (Fin 2) where
  step := fun q a =>
    if q = 0 then (if a then ∅ else {0, 1})
    else if a then {0} else ∅
  start := {0}
  accept := {1}

theorem branching_return_table :
    branching_return_nfa.eval [] = {0} ∧
      branching_return_nfa.eval [false] = {0, 1} ∧ branching_return_nfa.eval [true] = ∅ ∧
      branching_return_nfa.eval [false, true] = {0} ∧ branching_return_nfa.eval [true, false] = ∅ ∧
      branching_return_nfa.eval [false, true, false] = {0, 1} := by
  have onZero : branching_return_nfa.eval [false] = {0, 1} := by
    rw [NFA.eval_singleton]
    change branching_return_nfa.stepSet {0} false = _
    rw [NFA.stepSet_singleton]
    rfl
  have onOne : branching_return_nfa.eval [true] = ∅ := by
    rw [NFA.eval_singleton]
    change branching_return_nfa.stepSet {0} true = _
    rw [NFA.stepSet_singleton]
    rfl
  have both : ({0, 1} : Set (Fin 2)) = {0} ∪ {1} := by ext x; simp [or_comm]
  have afterZeroOne : branching_return_nfa.eval [false, true] = {0} := by
    change branching_return_nfa.eval ([false] ++ [true]) = _
    rw [NFA.eval_append_singleton, onZero, both, NFA.stepSet_union, NFA.stepSet_singleton,
      NFA.stepSet_singleton]
    simp [branching_return_nfa]
  have afterOneZero : branching_return_nfa.eval [true, false] = ∅ := by
    change branching_return_nfa.eval ([true] ++ [false]) = _
    rw [NFA.eval_append_singleton, onOne, NFA.stepSet_empty]
  refine ⟨rfl, onZero, onOne, afterZeroOne, afterOneZero, ?_⟩
  change branching_return_nfa.eval ([false, true] ++ [false]) = _
  rw [NFA.eval_append_singleton, afterZeroOne, NFA.stepSet_singleton]
  rfl

theorem branching_return_samples :
    ([] : List Bool) ∉ branching_return_nfa.accepts ∧
      [false] ∈ branching_return_nfa.accepts ∧ [true] ∉ branching_return_nfa.accepts ∧
      [false, true] ∉ branching_return_nfa.accepts ∧ [true, false] ∉ branching_return_nfa.accepts ∧
      [false, true, false] ∈ branching_return_nfa.accepts := by
  have mem (word : List Bool) : word ∈ branching_return_nfa.accepts ↔
      (1 : Fin 2) ∈ branching_return_nfa.eval word := by
    change (∃ q, q = (1 : Fin 2) ∧ q ∈ branching_return_nfa.eval word) ↔ _
    simp
  obtain ⟨e, z, o, zo, oz, zoz⟩ := branching_return_table
  simp [mem, e, z, o, zo, oz, zoz]

/-- Math Workspace anchor: h-f87ae51f77cd7985 (branching return two rejection reasons). -/
theorem branching_return_two_rejection_reasons :
    (¬ ∃ t : Fin 2, Nonempty (branching_return_nfa.Path 0 t [true])) ∧
      Nonempty (branching_return_nfa.Path 0 0 [false, true]) := by
  obtain ⟨_, _, noOne, zeroOne, _, _⟩ := branching_return_table
  constructor
  · rintro ⟨t, path⟩
    have reaches : t ∈ branching_return_nfa.eval [true] :=
      NFA.mem_evalFrom_iff_nonempty_path.mpr path
    simp [noOne] at reaches
  · apply NFA.mem_evalFrom_iff_nonempty_path.mp
    change (0 : Fin 2) ∈ branching_return_nfa.eval [false, true]
    rw [zeroOne]
    simp

/-- Only a zero in the initial state has successors, and then it has both. -/
def branching_once_nfa : NFA Bool (Fin 2) where
  step := fun q a => if q = 0 ∧ a = false then {0, 1} else ∅
  start := {0}
  accept := {1}

/-- Math Workspace anchor: h-d7915fdecc453012 (branching once flip does not complement). -/
theorem branching_once_flip_does_not_complement :
    let changed := {branching_once_nfa with accept := branching_once_nfa.acceptᶜ}
    [false] ∈ branching_once_nfa.accepts ∧ [false] ∈ changed.accepts ∧
      [true] ∉ branching_once_nfa.accepts ∧ [true] ∉ changed.accepts ∧
      branching_once_nfa.toDFA.eval [true] = ∅ := by
  have both : branching_once_nfa.eval [false] = {0, 1} := by
    rw [NFA.eval_singleton]
    change branching_once_nfa.stepSet {0} false = _
    rw [NFA.stepSet_singleton]
    rfl
  have empty : branching_once_nfa.eval [true] = ∅ := by
    rw [NFA.eval_singleton]
    change branching_once_nfa.stepSet {0} true = _
    rw [NFA.stepSet_singleton]
    rfl
  change (∃ q : Fin 2, q = 1 ∧ q ∈ branching_once_nfa.eval [false]) ∧
    (∃ q : Fin 2, q ≠ 1 ∧ q ∈ branching_once_nfa.eval [false]) ∧
    (¬ ∃ q : Fin 2, q = 1 ∧ q ∈ branching_once_nfa.eval [true]) ∧
    (¬ ∃ q : Fin 2, q ≠ 1 ∧ q ∈ branching_once_nfa.eval [true]) ∧
    branching_once_nfa.eval [true] = ∅
  rw [both, empty]
  refine ⟨⟨1, rfl, by simp⟩, ⟨0, by decide, by simp⟩, ?_, ?_, rfl⟩
  · simp
  · simp

/-- The looping one-state NFA, which accepts both letters. -/
def all_words_nfa : NFA Bool Unit where
  step := fun _ _ => {()}
  start := {()}
  accept := {()}

/-- Math Workspace anchor: h-9e81f40e3e0bef6b (product nfa fails union on missing path). -/
theorem product_nfa_fails_union_on_missing_path (finalStates : Set (Unit × Unit)) :
    [false] ∈ all_words_nfa.accepts ∧
      [false] ∉ {(product_nfa all_words_nfa no_moves_nfa) with accept := finalStates}.accepts := by
  constructor
  · have endSet : all_words_nfa.eval [false] = {()} := by
      rw [NFA.eval_singleton]
      change all_words_nfa.stepSet {()} false = _
      rw [NFA.stepSet_singleton]
      rfl
    change ∃ q : Unit, q ∈ ({()} : Set Unit) ∧ q ∈ all_words_nfa.eval [false]
    rw [endSet]
    exact ⟨(), rfl, rfl⟩
  · change ¬ ∃ q : Unit × Unit, q ∈ finalStates ∧ q ∈ (product_nfa all_words_nfa no_moves_nfa).eval [false]
    rw [product_nfa_eval, no_moves_nfa_eval_cons]
    simp

end MathLibrary.MathematicalComputerScience
