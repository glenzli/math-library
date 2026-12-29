import MathLibrary.MathematicalComputerScience.SynchronizingWords
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Find

/-!
# Exact paths and lower bounds in the nonempty subset graph

The subset machine is a real DFA on nonempty state sets; its accepting
states are the singletons. A potential certificates a distance lower
bound. The maximum single-letter rank loss on the full state set also
bounds the rank loss on every subset.
-/

set_option autoImplicit false

namespace MathLibrary.MathematicalComputerScience

open scoped BigOperators

variable {α σ : Type*} [DecidableEq σ]

/-- Each nonempty image is a vertex, with the same transition as the original action. -/
def synchronization_power_dfa (M : DFA α σ) (start : {S : Finset σ // S.Nonempty}) :
    DFA α {S : Finset σ // S.Nonempty} where
  start := start
  step q a := ⟨dfa_state_image M q.val [a], dfa_state_image_nonempty M q.property [a]⟩
  accept := {state | state.val.card = 1}

/-- Math Workspace anchor: h-b24850b5b57a655d (Word paths in the power machine are exact state images). -/
theorem synchronization_power_eval (M : DFA α σ) (S : {S : Finset σ // S.Nonempty})
    (word : List α) :
    ((synchronization_power_dfa M S).eval word).val = dfa_state_image M S.val word := by
  induction word using List.reverseRecOn with
  | nil => simp [synchronization_power_dfa]
  | append_singleton word a ih =>
    rw [DFA.eval_append_singleton, dfa_state_image_append]
    change dfa_state_image M ((synchronization_power_dfa M S).eval word).val [a] = _
    rw [ih]

theorem synchronization_power_accepts (M : DFA α σ) (S : {S : Finset σ // S.Nonempty})
    (word : List α) :
    word ∈ (synchronization_power_dfa M S).accepts ↔ SynchronizesOn M S.val word := by
  change ((synchronization_power_dfa M S).eval word).val.card = 1 ↔ _
  rw [synchronization_power_eval]
  rfl

def nonempty_power_vertices (σ : Type*) [DecidableEq σ] [Fintype σ] : Finset (Finset σ) :=
  (Finset.univ : Finset σ).powerset.erase ∅

theorem mem_nonempty_power_vertices [Fintype σ] (S : Finset σ) :
    S ∈ nonempty_power_vertices σ ↔ S.Nonempty := by
  simp [nonempty_power_vertices, Finset.nonempty_iff_ne_empty]

/-- Math Workspace anchor: h-b24850b5b57a655d (The actual nonempty subset graph has exactly the expected number of vertices). -/
theorem nonempty_power_vertices_card [Fintype σ] :
    (nonempty_power_vertices σ).card = 2 ^ Fintype.card σ - 1 := by
  rw [nonempty_power_vertices, Finset.card_erase_of_mem (Finset.mem_powerset.mpr (Finset.empty_subset _))]
  simp

/-- None denotes that no singleton can be reached. -/
noncomputable def shortest_sync_length (M : DFA α σ) (S : Finset σ) : Option ℕ := by
  classical
  exact if h : ∃ n, ∃ word : List α, word.length = n ∧ SynchronizesOn M S word then some (Nat.find h) else none

theorem shortest_sync_length_spec (M : DFA α σ) (S : Finset σ) (n : ℕ) :
    shortest_sync_length M S = some n ↔
      ∃ word : List α, word.length = n ∧ SynchronizesOn M S word ∧
        ∀ other : List α, SynchronizesOn M S other → word.length ≤ other.length := by
  classical
  unfold shortest_sync_length
  split
  · rename_i h
    constructor
    · intro equal
      obtain ⟨word, len, sync⟩ := Nat.find_spec h
      have minimum (other : List α) (merge : SynchronizesOn M S other) :=
        Nat.find_min' h ⟨other, rfl, merge⟩
      exact ⟨word, len.trans (Option.some.inj equal), sync, fun other merge => len.trans_le (minimum other merge)⟩
    · rintro ⟨word, len, sync, min⟩
      obtain ⟨choice, length, choiceSync⟩ := Nat.find_spec h
      apply congrArg some
      exact (Nat.find_min' h ⟨word, len, sync⟩).antisymm (len.symm.trans_le ((min choice choiceSync).trans_eq length))
  · rename_i noWord
    constructor
    · intro impossible
      cases impossible
    · rintro ⟨word, len, sync, _⟩
      exact (noWord ⟨n, word, len, sync⟩).elim

/-- Math Workspace anchor: h-dae71e4bf4604783 (Shortest synchronizing length equals the shortest accepted power path). -/
theorem shortest_power_path_spec (M : DFA α σ) (S : {S : Finset σ // S.Nonempty}) (n : ℕ) :
    shortest_sync_length M S.val = some n ↔
      ∃ word : List α, word.length = n ∧ word ∈ (synchronization_power_dfa M S).accepts ∧
        ∀ other : List α, other ∈ (synchronization_power_dfa M S).accepts → word.length ≤ other.length := by
  simpa only [synchronization_power_accepts] using shortest_sync_length_spec M S.val n

/-- Math Workspace anchor: h-dae71e4bf4604783 (The absent distance means no singleton can be reached). -/
theorem shortest_sync_length_none (M : DFA α σ) (S : Finset σ) :
    shortest_sync_length M S = none ↔ ∀ word, ¬ SynchronizesOn M S word := by
  classical
  unfold shortest_sync_length
  split
  · rename_i h
    obtain ⟨_, word, _, sync⟩ := h
    simp only [reduceCtorEq, false_iff]
    exact fun missing => missing word sync
  · rename_i noWord
    exact iff_of_true rfl (fun word sync => noWord ⟨word.length, word, rfl, sync⟩)

/-- Math Workspace anchor: h-74a10ba929bd9d51 (A stepwise potential gives a lower bound). -/
theorem synchronization_potential_lower_bound (M : DFA α σ) (potential : Finset σ → ℕ)
    (singletons : ∀ q : σ, potential {q} = 0)
    (oneStep : ∀ S : Finset σ, S.Nonempty → ∀ a : α, potential S ≤ 1 + potential (dfa_state_image M S [a]))
    {S : Finset σ} (nonempty : S.Nonempty) (word : List α) (sync : SynchronizesOn M S word) :
    potential S ≤ word.length := by
  have progress (w : List α) : potential S ≤ w.length + potential (dfa_state_image M S w) := by
    induction w using List.reverseRecOn with
    | nil => simp
    | append_singleton w a ih =>
      have step := oneStep _ (dfa_state_image_nonempty M nonempty w) a
      rw [dfa_state_image_append, List.length_append, List.length_singleton]
      omega
  obtain ⟨q, target⟩ := Finset.card_eq_one.mp sync
  simpa [target, singletons q] using progress word

/-- Math Workspace anchor: h-b9641a284c156d82 (Finite rank loss is the sum of the nonempty fiber losses). -/
theorem state_image_rank_loss_eq_fiber_sum (M : DFA α σ) (S : Finset σ) (word : List α) :
    S.card - (dfa_state_image M S word).card =
      ∑ q ∈ dfa_state_image M S word, ((S.filter (fun fromState => M.evalFrom fromState word = q)).card - 1) := by
  let f (q : σ) := M.evalFrom q word
  change S.card - (S.image f).card = ∑ q ∈ S.image f, ((S.filter (fun r => f r = q)).card - 1)
  have nonempty (q : σ) (member : q ∈ S.image f) : 1 ≤ (S.filter (fun r => f r = q)).card := by
    obtain ⟨r, inside, same⟩ := Finset.mem_image.mp member
    exact Finset.card_pos.mpr ⟨r, Finset.mem_filter.mpr ⟨inside, same⟩⟩
  rw [Finset.sum_tsub_distrib _ nonempty, ← Finset.card_eq_sum_card_image f S, ← Finset.card_eq_sum_ones]

/-- Math Workspace anchor: h-b9641a284c156d82 (A subset cannot lose more rank than the entire state set). -/
theorem image_loss_le_full_image_loss [Fintype σ] (M : DFA α σ) (S : Finset σ) (a : α) :
    S.card - (dfa_state_image M S [a]).card ≤
      Fintype.card σ - (dfa_state_image M Finset.univ [a]).card := by
  let remaining := (Finset.univ : Finset σ) \ S
  have split : Finset.univ = S ∪ remaining := by
    ext q
    simp [remaining]
  have remainingCard : remaining.card = Fintype.card σ - S.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ]
  have covered : (dfa_state_image M Finset.univ [a]).card ≤
      (dfa_state_image M S [a]).card + remaining.card := by
    rw [split, dfa_state_image, Finset.image_union]
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_image_le _)
  have smaller := dfa_state_image_card_le M S [a]
  have total : S.card ≤ Fintype.card σ :=
    (Finset.card_le_card (Finset.subset_univ S)).trans_eq Finset.card_univ
  omega

def max_rank_drop [Fintype α] [Fintype σ] (M : DFA α σ) : ℕ :=
  (Finset.univ : Finset α).sup (fun a => Fintype.card σ - (dfa_state_image M Finset.univ [a]).card)

theorem rank_drop_one_step [Fintype α] [Fintype σ] (M : DFA α σ) (S : Finset σ) (a : α) :
    S.card ≤ (dfa_state_image M S [a]).card + max_rank_drop M := by
  have fullDrop : Fintype.card σ - (dfa_state_image M Finset.univ [a]).card ≤ max_rank_drop M :=
    Finset.le_sup (f := fun letter => Fintype.card σ - (dfa_state_image M Finset.univ [letter]).card)
      (Finset.mem_univ a)
  have loss := (image_loss_le_full_image_loss M S a).trans fullDrop
  omega

theorem rank_ceiling_potential_one_step [Fintype α] [Fintype σ] (M : DFA α σ)
    (positive : 0 < max_rank_drop M) {S : Finset σ} (nonempty : S.Nonempty) (a : α) :
    (S.card - 1 + max_rank_drop M - 1) / max_rank_drop M ≤
      1 + ((dfa_state_image M S [a]).card - 1 + max_rank_drop M - 1) / max_rank_drop M := by
  let d := max_rank_drop M
  let t := (dfa_state_image M S [a]).card
  have tPositive : 0 < t := Finset.card_pos.mpr (dfa_state_image_nonempty M nonempty [a])
  have step : S.card ≤ t + d := rank_drop_one_step M S a
  let y := t - 1 + d - 1
  have division : y / d * d + y % d = y := by simpa only [Nat.mul_comm] using Nat.div_add_mod y d
  have remainder : y % d < d := Nat.mod_lt _ positive
  change (S.card - 1 + d - 1) / d ≤ 1 + y / d
  rw [Nat.div_le_iff_le_mul (show 0 < d from positive), Nat.add_mul, Nat.one_mul]
  have first : S.card - 1 + d - 1 ≤ y + d := by
    dsimp only [y]
    omega
  have second : y + d ≤ d + y / d * d + d - 1 := by omega
  exact first.trans second

theorem rank_loss_word_bound [Fintype α] [Fintype σ] (M : DFA α σ) (S : Finset σ)
    (word : List α) :
    S.card ≤ (dfa_state_image M S word).card + word.length * max_rank_drop M := by
  induction word using List.reverseRecOn with
  | nil => simp
  | append_singleton word a ih =>
    have step := rank_drop_one_step M (dfa_state_image M S word) a
    rw [dfa_state_image_append, List.length_append, List.length_singleton, Nat.succ_mul]
    omega

/-- Math Workspace anchor: h-b9641a284c156d82 (The ceiling lower bound from maximal single-letter loss). -/
theorem synchronizing_rank_lower_bound [Fintype α] [Fintype σ] (M : DFA α σ)
    (positive : 0 < max_rank_drop M) {S : Finset σ} {word : List α} (sync : SynchronizesOn M S word) :
    (S.card - 1 + max_rank_drop M - 1) / max_rank_drop M ≤ word.length := by
  have loss := rank_loss_word_bound M S word
  change (dfa_state_image M S word).card = 1 at sync
  rw [Nat.div_le_iff_le_mul positive]
  omega

theorem zero_max_rank_drop_cannot_synchronize [Fintype α] [Fintype σ] (M : DFA α σ)
    (two : 1 < Fintype.card σ) (zero : max_rank_drop M = 0) :
    ¬ ∃ word, SynchronizingWord M word := by
  rintro ⟨word, sync⟩
  have loss := rank_loss_word_bound M Finset.univ word
  change (dfa_state_image M Finset.univ word).card = 1 at sync
  simp only [Finset.card_univ, sync, zero, Nat.mul_zero, Nat.add_zero] at loss
  exact (Nat.not_le_of_gt two) loss

end MathLibrary.MathematicalComputerScience
