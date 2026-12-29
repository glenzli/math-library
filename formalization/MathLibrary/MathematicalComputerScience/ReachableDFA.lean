import Mathlib.Computability.DFA

/-!
# Reachable states and short witnesses

Reachable states form a closed subtype of a DFA. A shortest accepting word
cannot repeat a state along its run, since the segment between two visits
can be removed.
-/

set_option autoImplicit false

namespace MathLibrary.MathematicalComputerScience

universe u v

variable {α : Type u} {σ : Type v}

/-- Restrict a DFA to the ordinary subtype of states reached by some word. -/
def reachable_dfa (M : DFA α σ) : DFA α (Set.range M.eval) where
  step := fun q a =>
    ⟨M.step q.val a, by
      obtain ⟨w, hw⟩ := q.property
      exact ⟨w ++ [a], by rw [DFA.eval_append_singleton, hw]⟩⟩
  start := ⟨M.start, [], M.eval_nil⟩
  accept := Subtype.val ⁻¹' M.accept

theorem reachable_dfa_eval (M : DFA α σ) (w : List α) :
    ((reachable_dfa M).eval w).val = M.eval w := by
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton w a ih =>
    rw [DFA.eval_append_singleton, DFA.eval_append_singleton]
    change M.step (((reachable_dfa M).eval w).val) a = M.step (M.eval w) a
    rw [ih]

/-- Math Workspace anchor: h-f3b11c06cb85cbee ( reachable dfa accepts ). -/
theorem reachable_dfa_accepts (M : DFA α σ) : (reachable_dfa M).accepts = M.accepts := by
  ext w
  change ((reachable_dfa M).eval w).val ∈ M.accept ↔ M.eval w ∈ M.accept
  rw [reachable_dfa_eval]

/-- From a nonempty accepted language choose a shortest accepting word. Its
length is strictly below the state cardinality, by deleting a repeated loop. -/
theorem shortest_accepted_word_lt_card [Fintype σ] (M : DFA α σ)
    (nonempty : ∃ w : List α, w ∈ M.accepts) :
    ∃ w : List α, w ∈ M.accepts ∧ w.length < Fintype.card σ ∧
      ∀ z : List α, z ∈ M.accepts → w.length ≤ z.length := by
  classical
  have lengths : ∃ n : ℕ, ∃ w : List α, w.length = n ∧ w ∈ M.accepts := by
    obtain ⟨w, accepted⟩ := nonempty
    exact ⟨w.length, w, rfl, accepted⟩
  obtain ⟨w, chosenLength, accepted⟩ := Nat.find_spec lengths
  have minimal (z : List α) (hz : z ∈ M.accepts) : w.length ≤ z.length := by
    rw [chosenLength]
    exact Nat.find_min' lengths ⟨z, rfl, hz⟩
  refine ⟨w, accepted, ?_, minimal⟩
  by_contra! tooLong
  obtain ⟨q, x, y, z, decomposition, _, nonemptyY, first, repeats, last⟩ :=
    M.evalFrom_split (s := M.start) (t := M.eval w) tooLong rfl
  have deletedAccepted : x ++ z ∈ M.accepts := by
    change M.evalFrom M.start (x ++ z) ∈ M.accept
    rwa [DFA.evalFrom_of_append, first, last]
  have shorter := minimal (x ++ z) deletedAccepted
  have positive := List.length_pos_iff_ne_nil.mpr nonemptyY
  simp only [decomposition, List.length_append] at shorter
  omega

end MathLibrary.MathematicalComputerScience
