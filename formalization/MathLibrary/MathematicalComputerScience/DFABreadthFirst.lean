import MathLibrary.MathematicalComputerScience.ReachableDFA
import Mathlib.Data.Finset.Union
import Mathlib.Data.Finset.SDiff

/-!
# Breadth-first layers of the transition graph

Each ball contains exactly the states reached by words within its depth.
At the next step it is enough to expand the frontier, consisting of states
new at the previous step. At the state bound the ball is the whole
reachable set.
-/

set_option autoImplicit false

namespace MathLibrary.MathematicalComputerScience

variable {α σ : Type*} [Fintype α] [DecidableEq σ]

def dfa_next_layer (M : DFA α σ) (states : Finset σ) : Finset σ :=
  Finset.univ.biUnion (fun a => states.image (fun q => M.step q a))

theorem mem_dfa_next_layer (M : DFA α σ) (states : Finset σ) (q : σ) :
    q ∈ dfa_next_layer M states ↔ ∃ a p, p ∈ states ∧ M.step p a = q := by
  simp [dfa_next_layer]

def dfa_bfs_ball (M : DFA α σ) : ℕ → Finset σ
  | 0 => {M.start}
  | n + 1 => dfa_bfs_ball M n ∪ dfa_next_layer M (dfa_bfs_ball M n)

theorem mem_dfa_bfs_ball (M : DFA α σ) (n : ℕ) (q : σ) :
    q ∈ dfa_bfs_ball M n ↔ ∃ word : List α, word.length ≤ n ∧ M.eval word = q := by
  induction n generalizing q with
  | zero =>
    constructor
    · intro reached
      exact ⟨[], Nat.le_refl _, Finset.mem_singleton.mp reached |>.symm⟩
    · rintro ⟨word, len, reached⟩
      obtain rfl : word = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero len)
      exact Finset.mem_singleton.mpr reached.symm
  | succ n ih =>
    rw [dfa_bfs_ball, Finset.mem_union, mem_dfa_next_layer]
    constructor
    · rintro (seen | ⟨a, p, seen, rfl⟩)
      · obtain ⟨word, within, eq⟩ := (ih _).mp seen
        exact ⟨word, within.trans (Nat.le_succ _), eq⟩
      · obtain ⟨word, within, eq⟩ := (ih p).mp seen
        exact ⟨word ++ [a], by simpa using Nat.succ_le_succ within,
          by rw [DFA.eval_append_singleton, eq]⟩
    · rintro ⟨word, within, rfl⟩
      cases word using List.reverseRecOn with
      | nil => exact Or.inl ((ih _).mpr ⟨[], Nat.zero_le _, rfl⟩)
      | append_singleton word a =>
        exact Or.inr ⟨a, M.eval word, (ih (M.eval word)).mpr
          ⟨word, by simpa using within, rfl⟩, (DFA.eval_append_singleton M word a).symm⟩

/-- Math Workspace anchor: h-e9107199fb996e04 (Breadth-first expansion uses only the frontier). -/
theorem dfa_bfs_frontier_step (M : DFA α σ) (n : ℕ) :
    dfa_bfs_ball M (n + 2) = dfa_bfs_ball M (n + 1) ∪
      dfa_next_layer M (dfa_bfs_ball M (n + 1) \ dfa_bfs_ball M n) := by
  ext target
  change target ∈ dfa_bfs_ball M (n + 1) ∪ dfa_next_layer M (dfa_bfs_ball M (n + 1)) ↔ _
  simp only [Finset.mem_union, mem_dfa_next_layer, Finset.mem_sdiff]
  constructor
  · rintro (seen | ⟨a, p, seen, step⟩)
    · exact Or.inl seen
    · by_cases old : p ∈ dfa_bfs_ball M n
      · apply Or.inl
        exact Finset.mem_union_right _ ((mem_dfa_next_layer M _ _).mpr ⟨a, p, old, step⟩)
      · exact Or.inr ⟨a, p, ⟨seen, old⟩, step⟩
  · rintro (seen | ⟨a, p, ⟨seen, _⟩, step⟩)
    · exact Or.inl seen
    · exact Or.inr ⟨a, p, seen, step⟩

/-- Math Workspace anchor: h-e9107199fb996e04 (The bounded final ball contains exactly all reachable vertices). -/
theorem dfa_bfs_ball_state_bound (M : DFA α σ) [Fintype σ] :
    (dfa_bfs_ball M (Fintype.card σ - 1) : Set σ) = Set.range M.eval := by
  ext q
  change q ∈ dfa_bfs_ball M (Fintype.card σ - 1) ↔ ∃ word, M.eval word = q
  rw [mem_dfa_bfs_ball]
  constructor
  · rintro ⟨word, _, reaches⟩
    exact ⟨word, reaches⟩
  · rintro ⟨word, reaches⟩
    let terminal : DFA α σ := {M with accept := {q}}
    have accepted : word ∈ terminal.accepts := reaches
    obtain ⟨shortest, final, length, _⟩ := shortest_accepted_word_lt_card terminal ⟨word, accepted⟩
    exact ⟨shortest, by omega, final⟩

end MathLibrary.MathematicalComputerScience
