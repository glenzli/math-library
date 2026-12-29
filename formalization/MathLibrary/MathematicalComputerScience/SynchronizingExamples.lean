import MathLibrary.MathematicalComputerScience.SynchronizingCubicBound
import Mathlib.Tactic.FinCases

/-!
# Synchronizing and nonsynchronizing finite examples

The three-state cycle has explicit shortest merges. The four-state example
has a closed set of cross-block pairs, and the same obstruction works for
any two-block quotient on which each letter acts bijectively.
-/

set_option autoImplicit false

namespace MathLibrary.MathematicalComputerScience

/-- False advances the cyclic state. True sends the last state to zero. -/
def cyclic_sync_dfa (n : ℕ) [NeZero n] : DFA Bool (Fin n) where
  start := 0
  step := fun q a => if a then (if q.val = n - 1 then 0 else q) else q + 1
  accept := ∅

def three_sync_pairs (i : Fin 3) : Finset (Fin 3) :=
  if i = 0 then {0, 1} else if i = 1 then {1, 2} else {0, 2}

def three_pair_shortest_words (i : Fin 3) : List Bool :=
  if i = 0 then [false, false, true] else if i = 1 then [false, true] else [true]

/-- Math Workspace anchor: h-29f265b6f7b50fad (The six actual transitions of the three doubleton vertices). -/
theorem three_pair_graph_table :
    dfa_state_image (cyclic_sync_dfa 3) (three_sync_pairs 0) [false] = three_sync_pairs 1 ∧
    dfa_state_image (cyclic_sync_dfa 3) (three_sync_pairs 0) [true] = three_sync_pairs 0 ∧
    dfa_state_image (cyclic_sync_dfa 3) (three_sync_pairs 1) [false] = three_sync_pairs 2 ∧
    dfa_state_image (cyclic_sync_dfa 3) (three_sync_pairs 1) [true] = three_sync_pairs 0 ∧
    dfa_state_image (cyclic_sync_dfa 3) (three_sync_pairs 2) [false] = three_sync_pairs 0 ∧
    dfa_state_image (cyclic_sync_dfa 3) (three_sync_pairs 2) [true] = {0} := by
  decide

/-- Math Workspace anchor: h-29f265b6f7b50fad (The shortest concrete word for each of the three pairs). -/
theorem three_pair_shortest_merges (i : Fin 3) :
    (three_pair_shortest_words i).length = 3 - i.val ∧
    SynchronizesOn (cyclic_sync_dfa 3) (three_sync_pairs i) (three_pair_shortest_words i) ∧
      ∀ second : List Bool, SynchronizesOn (cyclic_sync_dfa 3) (three_sync_pairs i) second →
        (three_pair_shortest_words i).length ≤ second.length := by
  have length : (three_pair_shortest_words i).length = 3 - i.val := by fin_cases i <;> decide
  refine ⟨length, ?_, ?_⟩
  · fin_cases i <;> unfold SynchronizesOn <;> decide
  · intro second sync
    rw [length]
    by_contra! tooShort
    have limit : second.length < 3 := by omega
    cases second with
    | nil =>
      have disagree : (dfa_state_image (cyclic_sync_dfa 3) (three_sync_pairs i) []).card ≠ 1 := by
        fin_cases i <;> decide
      exact disagree sync
    | cons a second =>
      cases second with
      | nil =>
        fin_cases i <;> cases a <;> first | (revert tooShort; decide) | (unfold SynchronizesOn at sync; revert sync; decide)
      | cons b second =>
        cases second with
        | nil =>
          fin_cases i <;> cases a <;> cases b <;> first | (revert tooShort; decide) | (unfold SynchronizesOn at sync; revert sync; decide)
        | cons c rest =>
          simp only [List.length_cons] at limit
          omega

/-- Math Workspace anchor: h-64340edaecf0ab18 (The actual images under the four-letter synchronization). -/
theorem three_merge_prefix_images :
    dfa_state_image (cyclic_sync_dfa 3) Finset.univ [true] = three_sync_pairs 0 ∧
    dfa_state_image (cyclic_sync_dfa 3) Finset.univ [true, false] = three_sync_pairs 1 ∧
    dfa_state_image (cyclic_sync_dfa 3) Finset.univ [true, false, false] = three_sync_pairs 2 ∧
    dfa_state_image (cyclic_sync_dfa 3) Finset.univ [true, false, false, true] = {0} ∧
    SynchronizingWord (cyclic_sync_dfa 3) [true, false, false, true] := by
  unfold SynchronizingWord SynchronizesOn
  decide

def disconnected_four_dfa : DFA Bool (Fin 4) where
  start := 0
  step := fun q a =>
    if a then (if q.val < 2 then 0 else 2)
    else if q = 0 then 1 else if q = 1 then 0 else if q = 2 then 3 else 2
  accept := ∅

def disconnected_four_cross_pairs : Finset (Finset (Fin 4)) :=
  {{0, 2}, {0, 3}, {1, 2}, {1, 3}}

/-- Math Workspace anchor: h-df32c27eff5406f7 (The explicit cross-pair successor table). -/
theorem disconnected_four_cross_pair_table :
    dfa_state_image disconnected_four_dfa {0, 2} [false] = {1, 3} ∧
    dfa_state_image disconnected_four_dfa {0, 3} [false] = {1, 2} ∧
    dfa_state_image disconnected_four_dfa {1, 2} [false] = {0, 3} ∧
    dfa_state_image disconnected_four_dfa {1, 3} [false] = {0, 2} ∧
    (∀ S ∈ disconnected_four_cross_pairs, dfa_state_image disconnected_four_dfa S [true] = {0, 2}) := by
  refine ⟨by decide, by decide, by decide, by decide, ?_⟩
  intro S inside
  simp only [disconnected_four_cross_pairs, Finset.mem_insert, Finset.mem_singleton] at inside
  rcases inside with rfl | rfl | rfl | rfl <;> decide

theorem disconnected_four_closed : ClosedDoubletonFamily disconnected_four_dfa
    (disconnected_four_cross_pairs : Set (Finset (Fin 4))) := by
  refine ⟨?_, ?_⟩
  · intro S inside
    change S ∈ disconnected_four_cross_pairs at inside
    simp only [disconnected_four_cross_pairs, Finset.mem_insert, Finset.mem_singleton] at inside
    rcases inside with rfl | rfl | rfl | rfl <;> decide
  · intro S inside a
    change S ∈ disconnected_four_cross_pairs at inside
    change dfa_state_image disconnected_four_dfa S [a] ∈ disconnected_four_cross_pairs
    simp only [disconnected_four_cross_pairs, Finset.mem_insert, Finset.mem_singleton] at inside
    rcases inside with rfl | rfl | rfl | rfl <;> cases a <;> decide

/-- Math Workspace anchor: h-96b6baba655e709e (The four-state counterexample merging only inside blocks). -/
theorem disconnected_four_unsynchronizable :
    SynchronizesOn disconnected_four_dfa {0, 1} [true] ∧
      SynchronizesOn disconnected_four_dfa {2, 3} [true] ∧
      ¬ ∃ word, SynchronizingWord disconnected_four_dfa word := by
  refine ⟨?_, ?_, closed_doubleton_family_has_no_sync _ disconnected_four_closed ?_⟩
  · unfold SynchronizesOn
    decide
  · unfold SynchronizesOn
    decide
  · exact ⟨{0, 2}, by decide⟩

def cross_block_doubletons {σ : Type*} [DecidableEq σ] (label : σ → Bool) : Set (Finset σ) :=
  {S | ∃ p q, label p ≠ label q ∧ S = {p, q}}

theorem block_permutation_cross_pairs_closed {α σ : Type*} [DecidableEq σ]
    (M : DFA α σ) (label : σ → Bool)
    (permutes : ∀ a, ∃ permutation : Bool ≃ Bool, ∀ q, label (M.step q a) = permutation (label q)) :
    ClosedDoubletonFamily M (cross_block_doubletons label) := by
  constructor
  · rintro S ⟨p, q, distinct, rfl⟩
    have different : p ≠ q := fun same => distinct (congrArg label same)
    have pNotQ : p ∉ ({q} : Finset σ) := by simpa using different
    simp [Finset.card_insert_of_notMem pNotQ]
  · rintro S ⟨p, q, distinct, rfl⟩ a
    obtain ⟨permutation, respects⟩ := permutes a
    refine ⟨M.step p a, M.step q a, ?_, ?_⟩
    · rw [respects, respects]
      exact fun equals => distinct (permutation.injective equals)
    · simp [dfa_state_image, DFA.evalFrom_cons]

/-- Math Workspace anchor: h-8f1dbbf985a33e26 (A two-block permutation quotient obstructs synchronization). -/
theorem block_permutation_prevents_synchronizing {α σ : Type*} [DecidableEq σ] [Fintype σ]
    (M : DFA α σ) (label : σ → Bool) (twoBlocks : Function.Surjective label)
    (permutes : ∀ a, ∃ permutation : Bool ≃ Bool, ∀ q, label (M.step q a) = permutation (label q)) :
    ¬ ∃ word, SynchronizingWord M word := by
  apply closed_doubleton_family_has_no_sync M (block_permutation_cross_pairs_closed M label permutes)
  obtain ⟨p, left⟩ := twoBlocks false
  obtain ⟨q, right⟩ := twoBlocks true
  exact ⟨{p, q}, p, q, by rw [left, right]; decide, rfl⟩

/-- Math Workspace anchor: h-38e6575f7cedc92a (The exact six-state arithmetic values). -/
theorem six_state_four_image_budget :
    (6 : ℕ).choose 2 - (4 : ℕ).choose 2 + 1 = 10 ∧
      ((List.range 5).map fun i => (6 : ℕ).choose 2 - (6 - i).choose 2 + 1) = [1, 6, 10, 13, 15] ∧
      compression_length_budget 6 6 = 45 := by
  decide

/-- Math Workspace anchor: h-38e6575f7cedc92a (The saturated compression trace visits all nine exterior pairs). -/
theorem six_state_ten_step_trace_exhausts_exterior {α : Type*} (M : DFA α (Fin 6))
    (S : Finset (Fin 6)) (four : S.card = 4) (word : List α) (ten : word.length = 10)
    {p q : Fin 6} (hp : p ∈ S) (hq : q ∈ S) (different : p ≠ q)
    (merges : SynchronizesOn M {p, q} word)
    (minimum : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ∀ other,
      SynchronizesOn M {i, j} other → word.length ≤ other.length) :
    Function.Injective (compression_pair_trace M p q word) ∧
      Finset.univ.image (compression_pair_trace M p q word) = exterior_doubletons S ∧
      (exterior_doubletons S).card = 9 := by
  have shortest := least_pair_merge_is_shortest_compression M S word minimum
  obtain ⟨injective, liesOutside⟩ :=
    shortest_compression_trace_for_pair M S word hp hq different merges shortest
  have outsideSize : (exterior_doubletons S).card = 9 := by
    rw [exterior_doubletons_card, Fintype.card_fin, four]
    decide
  refine ⟨injective, ?_, outsideSize⟩
  apply Finset.eq_of_subset_of_card_le
  · rintro pair inImage
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp inImage
    exact liesOutside i
  · rw [Finset.card_image_of_injective _ injective, Finset.card_univ, Fintype.card_fin, ten, outsideSize]

end MathLibrary.MathematicalComputerScience
