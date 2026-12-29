import MathLibrary.MathematicalComputerScience.DFABreadthFirst
import Mathlib.Data.Finset.Powerset

/-!
# Simultaneous action on state sets

The same word acts on all states in a finite set. Pairwise mergeability is
enough to shrink any nonsingleton image, so repeated shrinking synchronizes
the entire state set. A closed family of doubletons gives the opposite
certificate.
-/

set_option autoImplicit false

namespace MathLibrary.MathematicalComputerScience

variable {α σ : Type*} [DecidableEq σ]

def dfa_state_image (M : DFA α σ) (S : Finset σ) (word : List α) : Finset σ :=
  S.image (fun q => M.evalFrom q word)

@[simp] theorem dfa_state_image_nil (M : DFA α σ) (S : Finset σ) :
    dfa_state_image M S [] = S := by simp [dfa_state_image]

/-- Math Workspace anchor: h-a97500b71d5ccc02 (A word acts on the actual finite state image). -/
theorem dfa_state_image_append (M : DFA α σ) (S : Finset σ) (first last : List α) :
    dfa_state_image M S (first ++ last) = dfa_state_image M (dfa_state_image M S first) last := by
  simp [dfa_state_image, DFA.evalFrom_of_append, Finset.image_image, Function.comp_def]

theorem dfa_state_image_card_le (M : DFA α σ) (S : Finset σ) (word : List α) :
    (dfa_state_image M S word).card ≤ S.card := Finset.card_image_le

theorem dfa_state_image_nonempty (M : DFA α σ) {S : Finset σ} (nonempty : S.Nonempty) (word : List α) :
    (dfa_state_image M S word).Nonempty := nonempty.image _

theorem dfa_state_image_mono (M : DFA α σ) {S T : Finset σ} (incl : S ⊆ T) (word : List α) :
    dfa_state_image M S word ⊆ dfa_state_image M T word := Finset.image_subset_image incl

def SynchronizesOn (M : DFA α σ) (S : Finset σ) (word : List α) : Prop :=
  (dfa_state_image M S word).card = 1

def SynchronizingWord [Fintype σ] (M : DFA α σ) (word : List α) : Prop :=
  SynchronizesOn M Finset.univ word

/-- Math Workspace anchor: h-5aee731c4f37d6b2 (A pair merges exactly when its terminal states agree). -/
theorem synchronizes_pair_iff (M : DFA α σ) (p q : σ) (word : List α) :
    SynchronizesOn M {p, q} word ↔ M.evalFrom p word = M.evalFrom q word := by
  unfold SynchronizesOn dfa_state_image
  rw [Finset.image_insert, Finset.image_singleton]
  by_cases same : M.evalFrom p word = M.evalFrom q word
  · simp [same]
  · have notMem : M.evalFrom p word ∉ ({M.evalFrom q word} : Finset σ) := by simpa using same
    simp [Finset.card_insert_of_notMem notMem, same]

theorem dfa_state_image_shrinks_iff_collision (M : DFA α σ) (S : Finset σ) (word : List α) :
    (dfa_state_image M S word).card < S.card ↔
      ∃ p ∈ S, ∃ q ∈ S, p ≠ q ∧ M.evalFrom p word = M.evalFrom q word := by
  constructor
  · exact Finset.exists_ne_map_eq_of_card_image_lt
  · rintro ⟨p, hp, q, hq, different, together⟩
    refine lt_of_le_of_ne (Finset.card_image_le) ?_
    intro eq
    exact different (Finset.card_image_iff.mp eq hp hq together)

theorem synchronize_subset_of_pairwise (M : DFA α σ)
    (merge : ∀ p q, p ≠ q → ∃ word : List α, M.evalFrom p word = M.evalFrom q word)
    (S : Finset σ) (nonempty : S.Nonempty) :
    ∃ word : List α, SynchronizesOn M S word := by
  induction size : S.card using Nat.strong_induction_on generalizing S with
  | h n ih =>
    by_cases single : S.card = 1
    · exact ⟨[], by simpa [SynchronizesOn] using single⟩
    · have count := Finset.card_pos.mpr nonempty
      obtain ⟨p, hp, q, hq, distinct⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
      obtain ⟨first, joins⟩ := merge p q distinct
      have smaller := (dfa_state_image_shrinks_iff_collision M S first).mpr ⟨p, hp, q, hq, distinct, joins⟩
      obtain ⟨last, collapses⟩ := ih (dfa_state_image M S first).card (by omega) _
        (dfa_state_image_nonempty M nonempty first) rfl
      exact ⟨first ++ last, by simpa only [SynchronizesOn, dfa_state_image_append] using collapses⟩

/-- Math Workspace anchor: h-fbd83bf5dfb4ab05 (Synchronization is equivalent to pairwise mergeability). -/
theorem synchronizing_iff_pairs_merge [Fintype σ] (M : DFA α σ) :
    (∃ word, SynchronizingWord M word) ↔ ∀ p q : σ, p ≠ q → ∃ word, SynchronizesOn M {p, q} word := by
  constructor
  · rintro ⟨word, sync⟩ p q _
    have smaller := Finset.card_le_card (dfa_state_image_mono M
      (Finset.subset_univ ({p, q} : Finset σ)) word)
    have nonempty := Finset.card_pos.mpr (dfa_state_image_nonempty M (by simp : ({p, q} : Finset σ).Nonempty) word)
    change (dfa_state_image M Finset.univ word).card = 1 at sync
    exact ⟨word, by unfold SynchronizesOn; omega⟩
  · intro allPairs
    have allStates : (Finset.univ : Finset σ).Nonempty := ⟨M.start, Finset.mem_univ _⟩
    apply synchronize_subset_of_pairwise M ?_ Finset.univ allStates
    intro p q distinct
    obtain ⟨word, sync⟩ := allPairs p q distinct
    exact ⟨word, (synchronizes_pair_iff M p q word).mp sync⟩

/-- Math Workspace anchor: h-5aee731c4f37d6b2 (Injective letters preserve every image size). -/
theorem injective_letters_keep_image_card (M : DFA α σ)
    (injections : ∀ a : α, Function.Injective (fun q => M.step q a)) (S : Finset σ) (word : List α) :
    (dfa_state_image M S word).card = S.card := by
  have injective : Function.Injective (fun q => M.evalFrom q word) := by
    induction word with
    | nil => exact fun _ _ same => same
    | cons a word ih =>
      exact fun _ _ same => injections a (ih same)
  exact Finset.card_image_of_injective _ injective

def ClosedDoubletonFamily (M : DFA α σ) (U : Set (Finset σ)) : Prop :=
  (∀ S ∈ U, S.card = 2) ∧ ∀ S ∈ U, ∀ a, dfa_state_image M S [a] ∈ U

theorem closed_doubleton_family_image (M : DFA α σ) {U : Set (Finset σ)}
    (valid : ClosedDoubletonFamily M U) {S : Finset σ} (inside : S ∈ U) (word : List α) :
    dfa_state_image M S word ∈ U := by
  induction word using List.reverseRecOn with
  | nil => simpa using inside
  | append_singleton word a ih =>
    rw [dfa_state_image_append]
    exact valid.2 _ ih a

theorem closed_doubleton_family_has_no_sync [Fintype σ] (M : DFA α σ) {U : Set (Finset σ)}
    (valid : ClosedDoubletonFamily M U) (nonempty : U.Nonempty) :
    ¬ ∃ word, SynchronizingWord M word := by
  rintro ⟨word, sync⟩
  obtain ⟨S, inside⟩ := nonempty
  have stays := valid.1 _ (closed_doubleton_family_image M valid inside word)
  have inclusion := Finset.card_le_card (dfa_state_image_mono M (Finset.subset_univ S) word)
  change (dfa_state_image M Finset.univ word).card = 1 at sync
  omega

end MathLibrary.MathematicalComputerScience
