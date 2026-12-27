import MathLibrary.Combinatorics.BooleanBracketChains.RankCounts.ChainStarts
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Pi

/-!
# Worked exercises on Boolean bracket chains

All records and chains below use the actual left-to-right stack scan.
-/

namespace MathLibrary.Combinatorics.BooleanBracketChains.Exercises

open RankCounts

/-- List the members of a word's chain in the order of the cursor. -/
def chainWords {n : ℕ} (w : Word n) : List (Word n) :=
  (List.finRange ((freeSlots (matchingRecord w)).length + 1)).map (fun k => candidate w k.val)

theorem mem_chainWords_iff {n : ℕ} (w y : Word n) :
    y ∈ chainWords w ↔ matchingRecord y = matchingRecord w := by
  rw [matches_iff_candidate]
  constructor
  · intro hy
    obtain ⟨i, _, hi⟩ := List.mem_map.mp hy
    exact ⟨i.val, Nat.le_of_lt_succ i.isLt, hi.symm⟩
  · rintro ⟨k, hk, rfl⟩
    exact List.mem_map.mpr ⟨⟨k, Nat.lt_succ_of_le hk⟩, List.mem_finRange _, rfl⟩

/-- The word 10010100 in zero-based coordinates. -/
def wordEight : Word 8 := ![true, false, false, true, false, true, false, false]

theorem exercise_one_record :
    matchingRecord wordEight = {(2, 3), (4, 5)} ∧
      freeSlots (matchingRecord wordEight) = [0, 1, 6, 7] ∧
      (scan (tagged wordEight)).unmatchedOnes = [0] := by
  decide

theorem exercise_one_chain :
    chainWords wordEight =
      [![false, false, false, true, false, true, false, false],
       ![true, false, false, true, false, true, false, false],
       ![true, true, false, true, false, true, false, false],
       ![true, true, false, true, false, true, true, false],
       ![true, true, false, true, false, true, true, true]] ∧
    candidate wordEight 1 = wordEight := by
  decide

theorem exercise_one_covers {k : ℕ} (hk : k < 4) :
    candidate wordEight k ⋖ candidate wordEight (k + 1) :=
  candidate_cover wordEight (by simpa only [exercise_one_record.2.1, List.length_cons, List.length_nil] using hk)

section Trace

variable {ι : Type*} [DecidableEq ι]

private theorem mem_step_pairs {s : ScanState ι} {a : Token ι} {p : ι × ι} :
    p ∈ (step s a).pairs ↔ p ∈ s.pairs ∨ (s.stack.head? = some p.1 ∧ a = (true, p.2)) := by
  obtain ⟨b, j⟩ := a
  obtain ⟨x, y⟩ := p
  cases b
  · simp [step]
  · cases h : s.stack with
    | nil => simp [step, h]
    | cons i tail => simp [step, h, or_comm, eq_comm]

private theorem mem_step_stack {s : ScanState ι} {a : Token ι} {i : ι}
    (hi : i ∈ (step s a).stack) : i ∈ s.stack ∨ a = (false, i) := by
  obtain ⟨b, j⟩ := a
  cases b
  · simpa [step, or_comm, eq_comm] using hi
  · cases h : s.stack with
    | nil => simp [step, h] at hi
    | cons x tail =>
      simp only [step, h] at hi
      exact Or.inl (List.mem_cons_of_mem _ hi)

/-- If a pair is added during a scan segment, its right token is read in
that segment and its left position was either present initially or read there. -/
private theorem pair_sources {s : ScanState ι} {w : List (Token ι)} {p : ι × ι}
    (hp : p ∈ (run s w).pairs) :
    p ∈ s.pairs ∨ ((p.1 ∈ s.stack ∨ (false, p.1) ∈ w) ∧ (true, p.2) ∈ w) := by
  induction w generalizing s with
  | nil => exact Or.inl hp
  | cons a w ih =>
    change p ∈ (run (step s a) w).pairs at hp
    rcases ih hp with hs | ⟨hl, hr⟩
    · rcases mem_step_pairs.mp hs with hm | ⟨head, ht⟩
      · exact Or.inl hm
      · exact Or.inr ⟨Or.inl (List.mem_of_head? head), List.mem_cons.mpr (Or.inl ht.symm)⟩
    · refine Or.inr ⟨?_, List.mem_cons_of_mem _ hr⟩
      rcases hl with hin | hin
      · exact (mem_step_stack hin).elim Or.inl (fun h => Or.inr (List.mem_cons.mpr (Or.inl h.symm)))
      · exact Or.inr (List.mem_cons_of_mem _ hin)

end Trace

section Prefix

variable {n : ℕ}

private def before (w : Word n) (j : Fin n) : List (Token (Fin n)) := (tagged w).take j.val
private def after (w : Word n) (j : Fin n) : List (Token (Fin n)) := (tagged w).drop (j.val + 1)

/-- The actual state immediately before reading position j. -/
def stateBefore (w : Word n) (j : Fin n) : ScanState (Fin n) := scan (before w j)

private theorem tagged_split (w : Word n) (j : Fin n) :
    tagged w = before w j ++ (w j, j) :: after w j := by
  have hj : j.val < (tagged w).length := by simp [tagged]
  have read : (tagged w)[j.val] = (w j, j) := by simp [tagged]
  calc
    tagged w = (tagged w).take j.val ++ (tagged w).drop j.val := (List.take_append_drop _ _).symm
    _ = _ := by rw [List.drop_eq_getElem_cons hj, read]; rfl

private theorem segment_bounds (w : Word n) (j : Fin n) :
    (∀ t ∈ before w j, t.2 < j) ∧ (∀ t ∈ after w j, j < t.2) := by
  have h := tagged_ordered w
  rw [tagged_split w j] at h
  have hh := List.pairwise_append.mp h
  exact ⟨fun t ht => hh.2.2 t ht (w j, j) (by simp), (List.pairwise_cons.mp hh.2.1).1⟩

private theorem prefix_pair_right_lt (w : Word n) (j : Fin n) {p : Fin n × Fin n}
    (hp : p ∈ (stateBefore w j).pairs) : p.2 < j := by
  change p ∈ (run ⟨[], [], ∅⟩ (before w j)).pairs at hp
  rcases pair_sources hp with h | ⟨_, h⟩
  · simp at h
  · exact (segment_bounds w j).1 (true, p.2) h

/-- A pair ending at j must be popped from the actual stack top at j. -/
theorem paired_right_pops_top (w : Word n) {i j : Fin n} (hp : (i, j) ∈ matchingRecord w) :
    (stateBefore w j).stack.head? = some i := by
  change (i, j) ∈ (scan (tagged w)).pairs at hp
  rw [tagged_split w j] at hp
  have hh : (i, j) ∈ (run (step (stateBefore w j) (w j, j)) (after w j)).pairs := by
    simpa [scan, run, List.foldl_append, stateBefore] using hp
  rcases pair_sources hh with he | ⟨_, he⟩
  · exact ((mem_step_pairs.mp he).resolve_left (fun h => lt_irrefl _ (prefix_pair_right_lt w j h))).1
  · exact (lt_irrefl _ ((segment_bounds w j).2 (true, j) he)).elim

/-- For an actual pair (k,l), its left endpoint is pending before each position strictly inside. -/
theorem paired_left_pending (w : Word n) {k j l : Fin n} (hkj : k < j) (hjl : j < l)
    (hp : (k, l) ∈ matchingRecord w) : k ∈ (stateBefore w j).stack := by
  change (k, l) ∈ (scan (tagged w)).pairs at hp
  rw [tagged_split w j] at hp
  have hh : (k, l) ∈ (run (stateBefore w j) ((w j, j) :: after w j)).pairs := by
    simpa [scan, run, List.foldl_append, stateBefore] using hp
  rcases pair_sources hh with h | ⟨h | h, _⟩
  · exact (lt_asymm hjl (prefix_pair_right_lt w j h)).elim
  · exact h
  · rcases List.mem_cons.mp h with he | ha
    · exact (ne_of_lt hkj (congrArg Prod.snd he)).elim
    · exact (lt_asymm hkj ((segment_bounds w j).2 (false, k) ha)).elim

private theorem stackBefore_ordered (w : Word n) (j : Fin n) :
    (stateBefore w j).stack.Pairwise (fun a b => b < a) := by
  have h := tagged_ordered w
  rw [tagged_split w j] at h
  have ha : Ordered (stateBefore w j).residue :=
    List.Pairwise.sublist (scan_reduces (before w j)).sublist (List.pairwise_append.mp h).1
  have hb := List.pairwise_map.mp (List.pairwise_append.mp ha).2.1
  exact List.pairwise_reverse.mp hb

/-- At the alleged first pop j of a crossing, the later left endpoint k is
still pending. Its presence rules out i as the top. -/
theorem exercise_two_stack_contradiction (w : Word n) {i k j l : Fin n}
    (hik : i < k) (hkj : k < j) (hjl : j < l) (hkl : (k, l) ∈ matchingRecord w) :
    k ∈ (stateBefore w j).stack ∧ (stateBefore w j).stack.head? ≠ some i := by
  have pending := paired_left_pending w hkj hjl hkl
  refine ⟨pending, ?_⟩
  intro hhead
  obtain ⟨tail, htail⟩ := List.head?_eq_some_iff.mp hhead
  have hs := stackBefore_ordered w j
  rw [htail] at hs pending
  apply lt_asymm hik
  exact (List.pairwise_cons.mp hs).1 k ((List.mem_cons.mp pending).resolve_left (ne_of_gt hik))

theorem exercise_two_no_crossing (w : Word n) {i k j l : Fin n}
    (hik : i < k) (hkj : k < j) (hjl : j < l) :
    ¬ ((i, j) ∈ matchingRecord w ∧ (k, l) ∈ matchingRecord w) :=
  fun ⟨hij, hkl⟩ => (exercise_two_stack_contradiction w hik hkj hjl hkl).2 (paired_right_pops_top w hij)

end Prefix

theorem exercise_three_counts :
    Nat.card (Starts 6 0) = 1 ∧ Nat.card (Starts 6 1) = 5 ∧
      Nat.card (Starts 6 2) = 9 ∧ Nat.card (Starts 6 3) = 5 := by
  refine ⟨starts_zero_card 6, ?_, ?_, ?_⟩
  all_goals rw [starts_card (by decide)]; decide

theorem exercise_three_lengths (P : ActualRecord 6) :
    startRank P ≤ 3 ∧ Nat.card (Fiber P) = 6 - 2 * startRank P + 1 := by
  have h := record_width P
  exact ⟨by omega, chain_length P⟩

theorem exercise_three_length_table :
    (List.finRange 4).map (fun r => 6 - 2 * r.val + 1) = [7, 5, 3, 1] := by
  decide

theorem exercise_three_weighted_total :
    Nat.card (Starts 6 0) * 7 + Nat.card (Starts 6 1) * 5 +
      Nat.card (Starts 6 2) * 3 + Nat.card (Starts 6 3) * 1 = 2 ^ 6 := by
  obtain ⟨h₀, h₁, h₂, h₃⟩ := exercise_three_counts
  rw [h₀, h₁, h₂, h₃]
  decide

theorem exercise_three_total_chains :
    Nat.card (ActualRecord 6) = 20 ∧
      Nat.card (Starts 6 0) + Nat.card (Starts 6 1) +
        Nat.card (Starts 6 2) + Nat.card (Starts 6 3) = 20 := by
  obtain ⟨h₀, h₁, h₂, h₃⟩ := exercise_three_counts
  refine ⟨(total_chain_count 6).trans (by decide), ?_⟩
  rw [h₀, h₁, h₂, h₃]

theorem exercise_three_endpoints :
    matchingRecord (fun _ : Fin 6 => false) = ∅ ∧
      matchingRecord (fun _ : Fin 6 => true) = ∅ ∧
      wordRank (fun _ : Fin 6 => false) = 0 ∧ wordRank (fun _ : Fin 6 => true) = 6 := by
  decide

theorem exercise_three_middle_singleton (P : Starts 6 3) : Nat.card (Fiber P.val) = 1 := by
  rw [chain_length, P.property]

/-- The two three-bit words compared in Exercise 59.4. -/
def word010 : Word 3 := ![false, true, false]
def word100 : Word 3 := ![true, false, false]

theorem exercise_four_record_at_first_pair :
    (stateBefore word010 1).stack = [0] ∧
      matchingRecord word010 = {(0, 1)} ∧ matchingRecord word100 = ∅ := by
  decide

theorem exercise_four_empty_chain :
    chainWords word100 = [![false, false, false], word100, ![true, true, false], ![true, true, true]] := by
  decide

theorem exercise_four_equal_rank_different_records :
    wordRank word010 = wordRank word100 ∧ matchingRecord word010 ≠ matchingRecord word100 := by
  decide

/-- Present a word to the scan in the order given by a permutation of its original coordinates. -/
def readWord {n : ℕ} (e : Equiv.Perm (Fin n)) (w : Word n) : Word n := fun i => w (e i)

theorem readWord_inverse {n : ℕ} (e : Equiv.Perm (Fin n)) (w : Word n) :
    readWord e.symm (readWord e w) = w := by
  funext i
  simp [readWord]

/-- Return the chain back in the original coordinates after scanning in the chosen order. -/
def chainInOrder {n : ℕ} (e : Equiv.Perm (Fin n)) (w : Word n) : List (Word n) :=
  (chainWords (readWord e w)).map (readWord e.symm)

theorem mem_chainInOrder_iff {n : ℕ} (e : Equiv.Perm (Fin n)) (w y : Word n) :
    y ∈ chainInOrder e w ↔ matchingRecord (readWord e y) = matchingRecord (readWord e w) := by
  constructor
  · intro h
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp h
    have he := readWord_inverse e.symm v
    simp only [Equiv.symm_symm] at he
    rw [he]
    exact (mem_chainWords_iff _ _).mp hv
  · intro h
    exact List.mem_map.mpr ⟨readWord e y, (mem_chainWords_iff _ _).mpr h, readWord_inverse e y⟩

theorem readWord_rank {n : ℕ} (e : Equiv.Perm (Fin n)) (w : Word n) :
    wordRank (readWord e w) = wordRank w := by
  have hs : support (readWord e w) = (support w).map e.symm.toEmbedding := by
    ext i
    rw [mem_support, Finset.mem_map]
    constructor
    · intro hi
      exact ⟨e i, (mem_support w (e i)).mpr hi, e.symm_apply_apply i⟩
    · rintro ⟨a, ha, he⟩
      have hea : a = e i := by simpa using congrArg e he
      simpa only [readWord, ← hea] using (mem_support w a).mp ha
  rw [wordRank_eq_card_support, wordRank_eq_card_support, hs, Finset.card_map]

/-- Reordering the coordinates reaches the same possible read-order records. -/
theorem readWord_record_range {n : ℕ} (e : Equiv.Perm (Fin n)) :
    Set.range (fun w : Word n => matchingRecord (readWord e w)) = Set.range (matchingRecord : Word n → _) := by
  ext P
  constructor
  · rintro ⟨w, hw⟩
    exact ⟨readWord e w, hw⟩
  · rintro ⟨w, hw⟩
    exact ⟨readWord e.symm w, (congrArg matchingRecord (readWord_inverse e.symm w)).trans hw⟩

/-- Reverse the two reading positions, while the displayed coordinate labels stay fixed. -/
def reverseTwo : Equiv.Perm (Fin 2) := Equiv.swap 0 1

def word10 : Word 2 := ![true, false]
def word01 : Word 2 := ![false, true]

theorem exercise_five_records :
    matchingRecord word10 = ∅ ∧
      matchingRecord (readWord reverseTwo word10) = {(0, 1)} ∧
      freeSlots (matchingRecord (readWord reverseTwo word10)) = [] := by
  decide

theorem exercise_five_chains :
    chainWords word10 = [![false, false], word10, ![true, true]] ∧
      chainInOrder reverseTwo word10 = [word10] ∧
      chainWords word01 = [word01] ∧
      chainInOrder reverseTwo word01 = [![false, false], word01, ![true, true]] := by
  decide

end MathLibrary.Combinatorics.BooleanBracketChains.Exercises
