import MathLibrary.MathematicalComputerScience.SynchronizingWords
import Mathlib.Data.Finset.Prod

/-!
# The graph of singleton and doubleton state sets

Reverse breadth-first layers start at all singletons. A predecessor belongs
to the next ball exactly when one letter takes it into the previous ball.
This gives both a shortest merging witness and a closed obstruction.
-/

set_option autoImplicit false

namespace MathLibrary.MathematicalComputerScience

variable {α σ : Type*} [DecidableEq σ] [Fintype σ]

def singleton_vertices (σ : Type*) [DecidableEq σ] [Fintype σ] : Finset (Finset σ) :=
  (Finset.univ : Finset σ).powersetCard 1

def doubleton_vertices (σ : Type*) [DecidableEq σ] [Fintype σ] : Finset (Finset σ) :=
  (Finset.univ : Finset σ).powersetCard 2

def pair_graph_vertices (σ : Type*) [DecidableEq σ] [Fintype σ] : Finset (Finset σ) :=
  singleton_vertices σ ∪ doubleton_vertices σ

theorem mem_pair_graph_vertices (S : Finset σ) :
    S ∈ pair_graph_vertices σ ↔ S.card = 1 ∨ S.card = 2 := by
  simp [pair_graph_vertices, singleton_vertices, doubleton_vertices]

/-- Math Workspace anchor: h-cbccbb398b9a3ca0 (The exact number of singleton and doubleton vertices). -/
theorem pair_graph_vertices_card : (pair_graph_vertices σ).card =
    Fintype.card σ + (Fintype.card σ).choose 2 := by
  rw [pair_graph_vertices, Finset.card_union_of_disjoint]
  · simp [singleton_vertices, doubleton_vertices]
  · apply Finset.disjoint_left.mpr
    intro S one two
    have oneCard := (Finset.mem_powersetCard.mp one).2
    have twoCard := (Finset.mem_powersetCard.mp two).2
    omega

theorem pair_graph_labeled_edge_count [Fintype α] :
    ((Finset.univ : Finset α) ×ˢ pair_graph_vertices σ).card =
      Fintype.card α * (Fintype.card σ + (Fintype.card σ).choose 2) := by
  rw [Finset.card_product, Finset.card_univ, pair_graph_vertices_card]

theorem pair_graph_closed (M : DFA α σ) {S : Finset σ} (valid : S ∈ pair_graph_vertices σ) (a : α) :
    dfa_state_image M S [a] ∈ pair_graph_vertices σ := by
  rw [mem_pair_graph_vertices] at valid ⊢
  have pos : 0 < S.card := by omega
  have imagePositive := Finset.card_pos.mpr (dfa_state_image_nonempty M (Finset.card_pos.mp pos) [a])
  have imageBound := dfa_state_image_card_le M S [a]
  omega

open Classical in
noncomputable def pair_reverse_ball [Fintype α] (M : DFA α σ) : ℕ → Finset (Finset σ)
  | 0 => singleton_vertices σ
  | n + 1 => pair_reverse_ball M n ∪
      (pair_graph_vertices σ).filter (fun S => ∃ a : α, dfa_state_image M S [a] ∈ pair_reverse_ball M n)

theorem mem_pair_reverse_ball [Fintype α] (M : DFA α σ) (n : ℕ) (S : Finset σ)
    (valid : S ∈ pair_graph_vertices σ) :
    S ∈ pair_reverse_ball M n ↔ ∃ word : List α, word.length ≤ n ∧ SynchronizesOn M S word := by
  classical
  induction n generalizing S with
  | zero =>
    constructor
    · intro found
      exact ⟨[], Nat.le_refl _, by simpa [SynchronizesOn] using (Finset.mem_powersetCard.mp found).2⟩
    · rintro ⟨word, length, merges⟩
      obtain rfl : word = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero length)
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by simpa [SynchronizesOn] using merges⟩
  | succ n ih =>
    rw [pair_reverse_ball, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (seen | ⟨_, a, predecessor⟩)
      · obtain ⟨word, within, merges⟩ := (ih S valid).mp seen
        exact ⟨word, within.trans (Nat.le_succ _), merges⟩
      · obtain ⟨word, within, merges⟩ :=
          (ih (dfa_state_image M S [a]) (pair_graph_closed M valid a)).mp predecessor
        exact ⟨a :: word, Nat.succ_le_succ within,
          by simpa only [SynchronizesOn, ← dfa_state_image_append] using merges⟩
    · rintro ⟨word, within, merges⟩
      cases word with
      | nil => exact Or.inl ((ih S valid).mpr ⟨[], Nat.zero_le _, merges⟩)
      | cons a word =>
        refine Or.inr ⟨valid, a, (ih _ (pair_graph_closed M valid a)).mpr ?_⟩
        exact ⟨word, Nat.le_of_succ_le_succ within,
          by simpa only [SynchronizesOn, ← dfa_state_image_append] using merges⟩

/-- Math Workspace anchor: h-cbccbb398b9a3ca0 (Reverse breadth-first depth is the shortest merge length). -/
theorem pair_reverse_ball_shortest [Fintype α] (M : DFA α σ) {S : Finset σ} {n : ℕ}
    (valid : S ∈ pair_graph_vertices σ) (found : S ∈ pair_reverse_ball M n)
    (first : ∀ k < n, S ∉ pair_reverse_ball M k) :
    ∃ word : List α, word.length = n ∧ SynchronizesOn M S word ∧
      ∀ other, SynchronizesOn M S other → word.length ≤ other.length := by
  obtain ⟨word, within, merges⟩ := (mem_pair_reverse_ball M n S valid).mp found
  have minimum (other : List α) (merge : SynchronizesOn M S other) : n ≤ other.length := by
    by_contra! earlier
    exact first other.length earlier ((mem_pair_reverse_ball M _ S valid).mpr ⟨other, le_rfl, merge⟩)
  exact ⟨word, within.antisymm (minimum word merges), merges, fun other merge => within.trans (minimum other merge)⟩

def unmergeable_doubletons (M : DFA α σ) : Set (Finset σ) :=
  {S | S.card = 2 ∧ ∀ word, ¬ SynchronizesOn M S word}

/-- Math Workspace anchor: h-cbccbb398b9a3ca0 (Unmergeable doubletons form a closed obstruction). -/
theorem unmergeable_doubletons_closed (M : DFA α σ) :
    ClosedDoubletonFamily M (unmergeable_doubletons M) := by
  refine ⟨fun _ h => h.1, ?_⟩
  intro S inside a
  have earlier : S ∈ pair_graph_vertices σ := (mem_pair_graph_vertices S).mpr (Or.inr inside.1)
  have successor := (mem_pair_graph_vertices _).mp (pair_graph_closed M earlier a)
  refine ⟨successor.resolve_left (inside.2 [a]), ?_⟩
  intro word merges
  apply inside.2 ([a] ++ word)
  simpa only [SynchronizesOn, dfa_state_image_append] using merges

end MathLibrary.MathematicalComputerScience
