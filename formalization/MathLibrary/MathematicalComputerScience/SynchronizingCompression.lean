import MathLibrary.MathematicalComputerScience.SynchronizingPairGraph
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Rank-sensitive compression of synchronizing DFAs

A shortest compression of a set merges at least one pair in that set. All
strictly intermediate images of this pair are distinct doubletons, and none
is wholly contained in the original set. Counting these exterior pairs
gives the rank-dependent bound.
-/

set_option autoImplicit false

namespace MathLibrary.MathematicalComputerScience

variable {α σ : Type*} [DecidableEq σ]

theorem dfa_image_shrinks_of_subset_shrinks (M : DFA α σ) {S T : Finset σ} (subset : T ⊆ S)
    (word : List α) (shrinks : (dfa_state_image M T word).card < T.card) :
    (dfa_state_image M S word).card < S.card := by
  obtain ⟨p, hp, q, hq, distinct, same⟩ := (dfa_state_image_shrinks_iff_collision M T word).mp shrinks
  exact (dfa_state_image_shrinks_iff_collision M S word).mpr ⟨p, subset hp, q, subset hq, distinct, same⟩

theorem shortest_compression (M : DFA α σ) (S : Finset σ)
    (possible : ∃ word : List α, (dfa_state_image M S word).card < S.card) :
    ∃ word : List α, (dfa_state_image M S word).card < S.card ∧
      ∀ other : List α, (dfa_state_image M S other).card < S.card → word.length ≤ other.length := by
  classical
  have lengths : ∃ n : ℕ, ∃ word : List α, word.length = n ∧ (dfa_state_image M S word).card < S.card := by
    obtain ⟨word, shrinks⟩ := possible
    exact ⟨word.length, word, rfl, shrinks⟩
  obtain ⟨word, size, shrinks⟩ := Nat.find_spec lengths
  exact ⟨word, shrinks, fun other compresses => size.trans_le (Nat.find_min' lengths ⟨other, rfl, compresses⟩)⟩

variable [Fintype σ]

def exterior_doubletons (S : Finset σ) : Finset (Finset σ) :=
  doubleton_vertices σ \ S.powersetCard 2

theorem exterior_doubletons_card (S : Finset σ) :
    (exterior_doubletons S).card = (Fintype.card σ).choose 2 - S.card.choose 2 := by
  unfold exterior_doubletons doubleton_vertices
  rw [Finset.card_sdiff_of_subset (Finset.powersetCard_mono (Finset.subset_univ S))]
  simp

def compression_pair_trace (M : DFA α σ) (p q : σ) (word : List α)
    (i : Fin (word.length - 1)) : Finset σ :=
  dfa_state_image M {p, q} (word.take (i.val + 1))

theorem shortest_compression_trace_for_pair (M : DFA α σ) (S : Finset σ) (word : List α)
    {p q : σ} (hp : p ∈ S) (hq : q ∈ S) (distinct : p ≠ q)
    (finalMerge : SynchronizesOn M {p, q} word)
    (minimal : ∀ other : List α, (dfa_state_image M S other).card < S.card → word.length ≤ other.length) :
    Function.Injective (compression_pair_trace M p q word) ∧
      ∀ i, compression_pair_trace M p q word i ∈ exterior_doubletons S := by
  let pair : Finset σ := {p, q}
  let path (i : ℕ) := dfa_state_image M pair (word.take i)
  have pairCard : pair.card = 2 := by
    change ({p, q} : Finset σ).card = 2
    have pNotQ : p ∉ ({q} : Finset σ) := by simpa using distinct
    simp [Finset.card_insert_of_notMem pNotQ]
  have pairSubset : pair ⊆ S := Finset.insert_subset_iff.mpr ⟨hp, Finset.singleton_subset_iff.mpr hq⟩
  have completes (i : ℕ) : dfa_state_image M (path i) (word.drop i) = dfa_state_image M pair word := by
    dsimp only [path]
    rw [← dfa_state_image_append, List.take_append_drop]
  have countPath (i : ℕ) (beforeEnd : i < word.length) : (path i).card = 2 := by
    have atMost := dfa_state_image_card_le M pair (word.take i)
    have positive := Finset.card_pos.mpr (dfa_state_image_nonempty M
      (Finset.card_pos.mp (by omega : 0 < pair.card)) (word.take i))
    change (path i).card ≤ pair.card at atMost
    change 0 < (path i).card at positive
    by_contra nTwo
    have one : (path i).card = 1 := by omega
    have shrinksPair : (dfa_state_image M pair (word.take i)).card < pair.card := by
      change (path i).card < pair.card
      omega
    have tooShort := minimal (word.take i) (dfa_image_shrinks_of_subset_shrinks M pairSubset _ shrinksPair)
    rw [List.length_take] at tooShort
    omega
  have outside (i : ℕ) (positive : 0 < i) (beforeEnd : i < word.length) : ¬ path i ⊆ S := by
    intro contained
    have shrinksPair : (dfa_state_image M (path i) (word.drop i)).card < (path i).card := by
      rw [completes, countPath i beforeEnd]
      change (dfa_state_image M pair word).card = 1 at finalMerge
      omega
    have tooShort := minimal (word.drop i) (dfa_image_shrinks_of_subset_shrinks M contained _ shrinksPair)
    rw [List.length_drop] at tooShort
    omega
  have noRepeat (i j : ℕ) (ordered : i < j) (later : j ≤ word.length) : path i ≠ path j := by
    intro repeats
    let spliced := word.take i ++ word.drop j
    have shrinksPair : (dfa_state_image M pair spliced).card < pair.card := by
      rw [dfa_state_image_append]
      change (dfa_state_image M (path i) (word.drop j)).card < pair.card
      rw [repeats, completes]
      change (dfa_state_image M pair word).card = 1 at finalMerge
      omega
    have tooShort := minimal spliced (dfa_image_shrinks_of_subset_shrinks M pairSubset _ shrinksPair)
    dsimp only [spliced] at tooShort
    rw [List.length_append, List.length_take, List.length_drop] at tooShort
    omega
  refine ⟨?_, ?_⟩
  · intro i j equal
    change path (i.val + 1) = path (j.val + 1) at equal
    have iBound := i.isLt
    have jBound := j.isLt
    apply Fin.ext
    by_contra different
    rcases lt_or_gt_of_ne different with ordered | ordered
    · exact noRepeat _ _ (by omega) (by omega) equal
    · exact noRepeat _ _ (by omega) (by omega) equal.symm
  · intro i
    have iBound := i.isLt
    have beforeEnd : i.val + 1 < word.length := by omega
    change path (i.val + 1) ∈ doubleton_vertices σ \ S.powersetCard 2
    rw [Finset.mem_sdiff]
    refine ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, countPath _ beforeEnd⟩, ?_⟩
    exact fun inside => outside _ (Nat.succ_pos _) beforeEnd (Finset.mem_powersetCard.mp inside).1

/-- Math Workspace anchor: h-948c5fc4bd9606f6 (The distinct exterior pairs of a shortest compression). -/
theorem shortest_compression_trace (M : DFA α σ) (S : Finset σ) (word : List α)
    (shrinks : (dfa_state_image M S word).card < S.card)
    (minimal : ∀ other : List α, (dfa_state_image M S other).card < S.card → word.length ≤ other.length) :
    ∃ p ∈ S, ∃ q ∈ S, p ≠ q ∧ SynchronizesOn M {p, q} word ∧
      Function.Injective (compression_pair_trace M p q word) ∧
      ∀ i, compression_pair_trace M p q word i ∈ exterior_doubletons S := by
  obtain ⟨p, hp, q, hq, distinct, joins⟩ := (dfa_state_image_shrinks_iff_collision M S word).mp shrinks
  have merges := (synchronizes_pair_iff M p q word).mpr joins
  exact ⟨p, hp, q, hq, distinct, merges, shortest_compression_trace_for_pair M S word hp hq distinct merges minimal⟩

omit [Fintype σ] in
theorem least_pair_merge_is_shortest_compression (M : DFA α σ) (S : Finset σ)
    (word : List α) (minimum : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → ∀ other : List α,
      SynchronizesOn M {p, q} other → word.length ≤ other.length)
    (other : List α) (shrinks : (dfa_state_image M S other).card < S.card) :
    word.length ≤ other.length := by
  obtain ⟨p, hp, q, hq, distinct, joins⟩ := (dfa_state_image_shrinks_iff_collision M S other).mp shrinks
  exact minimum p hp q hq distinct other ((synchronizes_pair_iff M p q other).mpr joins)

theorem rank_dependent_compression_of_possible (M : DFA α σ) (S : Finset σ)
    (possible : ∃ word, (dfa_state_image M S word).card < S.card) :
    ∃ word : List α, (dfa_state_image M S word).card < S.card ∧
      word.length ≤ (Fintype.card σ).choose 2 - S.card.choose 2 + 1 := by
  obtain ⟨word, shrinks, minimum⟩ := shortest_compression M S possible
  obtain ⟨p, _, q, _, _, _, injective, inRange⟩ := shortest_compression_trace M S word shrinks minimum
  let trace (i : Fin (word.length - 1)) : exterior_doubletons S :=
    ⟨compression_pair_trace M p q word i, inRange i⟩
  have injectiveTrace : Function.Injective trace :=
    fun _ _ eq => injective (congrArg Subtype.val eq)
  have count := Fintype.card_le_of_injective trace injectiveTrace
  rw [Fintype.card_fin, Fintype.card_coe, exterior_doubletons_card] at count
  exact ⟨word, shrinks, by omega⟩

/-- Math Workspace anchor: h-948c5fc4bd9606f6 (The rank-sensitive one-step compression length). -/
theorem rank_dependent_compression (M : DFA α σ) {S : Finset σ}
    (atLeastTwo : 2 ≤ S.card) (sync : ∃ word, SynchronizingWord M word) :
    ∃ word : List α, (dfa_state_image M S word).card < S.card ∧
      word.length ≤ (Fintype.card σ).choose 2 - S.card.choose 2 + 1 := by
  obtain ⟨reset, collapses⟩ := sync
  have atMost := Finset.card_le_card (dfa_state_image_mono M (Finset.subset_univ S) reset)
  change (dfa_state_image M Finset.univ reset).card = 1 at collapses
  exact rank_dependent_compression_of_possible M S ⟨reset, by omega⟩

theorem mergeable_pair_length_bound (M : DFA α σ) {S : Finset σ} (two : S.card = 2)
    (mergeable : ∃ word : List α, SynchronizesOn M S word) :
    ∃ word : List α, SynchronizesOn M S word ∧ word.length ≤ (Fintype.card σ).choose 2 := by
  obtain ⟨original, merges⟩ := mergeable
  have possible : (dfa_state_image M S original).card < S.card := by
    change (dfa_state_image M S original).card = 1 at merges
    omega
  obtain ⟨word, shrinks, bound⟩ := rank_dependent_compression_of_possible M S ⟨original, possible⟩
  have originalCount : 2 ≤ Fintype.card σ :=
    two.symm.trans_le ((Finset.card_le_card (Finset.subset_univ S)).trans_eq Finset.card_univ)
  have atLeastOne : 1 ≤ (Fintype.card σ).choose 2 := Nat.choose_le_choose 2 originalCount
  have positive := Finset.card_pos.mpr
    (dfa_state_image_nonempty M (Finset.card_pos.mp (by omega : 0 < S.card)) word)
  rw [two, Nat.choose_self] at bound
  exact ⟨word, by unfold SynchronizesOn; omega, by omega⟩

end MathLibrary.MathematicalComputerScience
