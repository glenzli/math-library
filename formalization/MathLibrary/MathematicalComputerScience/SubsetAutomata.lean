import Mathlib.Computability.NFA
import MathLibrary.MathematicalComputerScience.ReachableDFA

/-!
# Subset automata and exact reachability tables

Mathlib's subset construction uses the entire powerset. It can be restricted
to the subsets reached by some finite word. Explicit tables are checked in
both directions by exhibiting arriving words and verifying closure.
-/

set_option autoImplicit false

namespace MathLibrary.MathematicalComputerScience

universe u v w

variable {α : Type u} {σ : Type v}

/-- The regular-language characterization with precisely one NFA start state.

Math Workspace anchor: h-12bea50d94dbfaa6 -/
theorem is_regular_iff_single_start_nfa (L : Language α) :
    L.IsRegular ↔ ∃ (Q : Type) (_ : Fintype Q) (M : NFA α Q) (initial : Q),
      M.start = {initial} ∧ M.accepts = L := by
  classical
  constructor
  · rintro ⟨Q, finite, D, correct⟩
    refine ⟨Q, finite, D.toNFA, D.start, rfl, ?_⟩
    rw [DFA.toNFA_correct, correct]
  · rintro ⟨Q, finite, M, _, _, correct⟩
    letI := finite
    refine ⟨Set Q, inferInstance, M.toDFA, ?_⟩
    rw [NFA.toDFA_correct, correct]

/-- The reachable part of the powerset DFA, indexed by the actual NFA end sets. -/
def reachable_subset_dfa (M : NFA α σ) : DFA α (Set.range M.eval) :=
  reachable_dfa M.toDFA

/-- Math Workspace anchor: h-9ddc34308900adbe (reachable subset dfa accepts). -/
theorem reachable_subset_dfa_accepts (M : NFA α σ) : (reachable_subset_dfa M).accepts = M.accepts := by
  exact (reachable_dfa_accepts M.toDFA).trans NFA.toDFA_correct

/-- Every row is reached by its arriving word, and every word ends at a row
because the initial state and every one-letter successor have rows. -/
theorem dfa_reachable_range_eq_of_table {ι : Type w} (M : DFA α σ)
    (rows : ι → σ) (arrivingWord : ι → List α) (initial : ι) (next : ι → α → ι)
    (startRow : rows initial = M.start)
    (arrives : ∀ i, M.eval (arrivingWord i) = rows i)
    (successorRow : ∀ i a, M.step (rows i) a = rows (next i a)) :
    Set.range M.eval = Set.range rows := by
  ext q
  constructor
  · rintro ⟨word, rfl⟩
    induction word using List.reverseRecOn with
    | nil => exact ⟨initial, startRow⟩
    | append_singleton word a ih =>
      obtain ⟨i, endRow⟩ := ih
      exact ⟨next i a, by rw [DFA.eval_append_singleton, ← endRow, successorRow]⟩
  · rintro ⟨i, rfl⟩
    exact ⟨arrivingWord i, arrives i⟩

theorem dfa_eval_of_transition_table {ι : Type w} (M : DFA α σ)
    (rows : ι → σ) (initial : ι) (next : ι → α → ι)
    (startRow : rows initial = M.start)
    (successorRow : ∀ i a, M.step (rows i) a = rows (next i a)) (word : List α) :
    M.eval word = rows (word.foldl next initial) := by
  induction word using List.reverseRecOn with
  | nil => exact startRow.symm
  | append_singleton word a ih =>
    rw [DFA.eval_append_singleton, ih, List.foldl_append, List.foldl_cons, List.foldl_nil, successorRow]

theorem nfa_eval_from_empty (M : NFA α σ) (word : List α) : M.evalFrom ∅ word = ∅ := by
  induction word with
  | nil => rfl
  | cons a word ih => rw [NFA.evalFrom_cons, NFA.stepSet_empty, ih]

/-- Complementing the subset automaton accepts exactly the originally
rejected words, including any word whose end set is empty.

Math Workspace anchor: h-d7915fdecc453012 -/
theorem nfa_subset_complement (M : NFA α σ) :
    (M.toDFAᶜ).accepts = M.acceptsᶜ ∧ (∅ : Set σ) ∈ (M.toDFAᶜ).accept := by
  constructor
  · rw [DFA.accepts_compl, NFA.toDFA_correct]
  · change ¬ ∃ q : σ, q ∈ (∅ : Set σ) ∧ q ∈ M.accept
    simp

end MathLibrary.MathematicalComputerScience
