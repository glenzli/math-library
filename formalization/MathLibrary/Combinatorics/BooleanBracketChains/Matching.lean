import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Lemmas
import Mathlib.Data.Fin.Basic
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Sort
import Mathlib.Order.Cover
import Mathlib.Tactic.FinCases

/-!
# Boolean bracket matching

A zero pushes its position onto the stack. A one pops the most recent
available zero or is recorded as unmatched. Adjacent cancellation is a
proved description of this same scan, used to reason about its output.
-/

namespace MathLibrary.Combinatorics.BooleanBracketChains

universe u

abbrev Token (ι : Type u) := Bool × ι

structure ScanState (ι : Type u) where
  stack : List ι
  unmatchedOnes : List ι
  pairs : Finset (ι × ι)

section Scan

variable {ι : Type u} [DecidableEq ι]

/-- Process one bit. The head of the stack is the most recent available zero. -/
def step (s : ScanState ι) : Token ι → ScanState ι
  | (false, i) => { s with stack := i :: s.stack }
  | (true, j) => match s.stack with
    | [] => { s with unmatchedOnes := j :: s.unmatchedOnes }
    | i :: rest => { s with stack := rest, pairs := insert (i, j) s.pairs }

/-- Scan left to right, starting from an arbitrary already processed state. -/
def run (s : ScanState ι) (w : List (Token ι)) : ScanState ι := w.foldl step s

/-- Scan a word from the empty state. -/
def scan (w : List (Token ι)) : ScanState ι := run ⟨[], [], ∅⟩ w

/-- The unmatched tokens in their original order. -/
def ScanState.residue (s : ScanState ι) : List (Token ι) :=
  s.unmatchedOnes.reverse.map (true, ·) ++ s.stack.reverse.map (false, ·)

private def addPairs (P : Finset (ι × ι)) (s : ScanState ι) : ScanState ι :=
  { s with pairs := P ∪ s.pairs }

private theorem step_addPairs (P : Finset (ι × ι)) (s : ScanState ι) (a : Token ι) :
    step (addPairs P s) a = addPairs P (step s a) := by
  obtain ⟨b, j⟩ := a
  cases b
  · rfl
  · cases hs : s.stack
    · simp [step, addPairs, hs]
    · simp [step, addPairs, hs, Finset.union_insert]

private theorem run_addPairs (P : Finset (ι × ι)) (s : ScanState ι) (w : List (Token ι)) :
    run (addPairs P s) w = addPairs P (run s w) := by
  induction w generalizing s with
  | nil => rfl
  | cons a w ih =>
    simpa only [run, List.foldl_cons, step_addPairs] using ih (step s a)

private theorem run_delete_adjacent (s : ScanState ι) (l r : List (Token ι)) (i j : ι) :
    run s (l ++ (false, i) :: (true, j) :: r) =
      addPairs {(i, j)} (run s (l ++ r)) := by
  calc
    _ = run (step (step (run s l) (false, i)) (true, j)) r := by simp [run]
    _ = run (addPairs {(i, j)} (run s l)) r := by simp [step, addPairs]
    _ = _ := by rw [run_addPairs]; simp [run]

/-- Erase an adjacent zero and one in the remaining word, and record their indices. -/
inductive Reduces : List (Token ι) → List (Token ι) → Finset (ι × ι) → Prop where
  | refl (w) : Reduces w w ∅
  | cancel {w pre post P i j} (h : Reduces w (pre ++ (false, i) :: (true, j) :: post) P) :
      Reduces w (pre ++ post) (insert (i, j) P)

theorem Reduces.append {w r : List (Token ι)} {P : Finset (ι × ι)} (h : Reduces w r P)
    (tail : List (Token ι)) : Reduces (w ++ tail) (r ++ tail) P := by
  induction h with
  | refl => exact .refl _
  | @cancel pre post P i j h ih =>
    simpa only [List.append_assoc] using
      (Reduces.cancel (pre := pre) (post := post ++ tail)
        (by simpa only [List.append_assoc, List.cons_append] using ih))

/-- Every such cancellation removes exactly its displayed pair from the actual scan. -/
theorem Reduces.run_eq {w r : List (Token ι)} {P : Finset (ι × ι)} (h : Reduces w r P)
    (s : ScanState ι) : run s w = addPairs P (run s r) := by
  induction h with
  | refl => simp [addPairs]
  | @cancel pre post P i j h ih =>
    rw [ih, run_delete_adjacent]
    simp [addPairs, Finset.union_insert]

/-- The actual scan produces a cancellation sequence with exactly its recorded pairs. -/
theorem scan_reduces (w : List (Token ι)) : Reduces w (scan w).residue (scan w).pairs := by
  induction w using List.reverseRecOn with
  | nil => exact .refl []
  | append_singleton w a ih =>
    have ha := ih.append [a]
    have hstep : scan (w ++ [a]) = step (scan w) a := by simp [scan, run]
    rw [hstep]
    obtain ⟨b, j⟩ := a
    cases b
    · simpa [step, ScanState.residue, List.reverse_cons, List.append_assoc] using ha
    · cases hh : (scan w).stack with
      | nil =>
        simpa [step, hh, ScanState.residue, List.reverse_cons, List.append_assoc] using ha
      | cons i rest =>
        have hh' : Reduces (w ++ [(true, j)])
            (((scan w).unmatchedOnes.reverse.map (true, ·) ++ rest.reverse.map (false, ·)) ++
              [(false, i), (true, j)]) (scan w).pairs := by
          simpa [ScanState.residue, hh, List.reverse_cons, List.append_assoc] using ha
        simpa [step, hh, ScanState.residue] using
          (Reduces.cancel (post := []) hh')

/-- Relabelling an index changes its bit without changing its place in the word. -/
def relabel (f : ι → Bool) (a : Token ι) : Token ι := (f a.2, a.2)

/-- If the paired bits are kept fixed, the same cancellations still apply. -/
theorem Reduces.relabel_preserving_pairs {w r : List (Token ι)} {P : Finset (ι × ι)} (h : Reduces w r P) :
    ∀ f : ι → Bool, (∀ p ∈ P, f p.1 = false ∧ f p.2 = true) →
      Reduces (w.map (relabel f)) (r.map (relabel f)) P := by
  induction h with
  | refl =>
    intro f _
    exact .refl _
  | @cancel pre post P i j h ih =>
    intro f hf
    have he := hf (i, j) (Finset.mem_insert_self _ _)
    have ht := ih f fun p hp => hf p (Finset.mem_insert_of_mem hp)
    simpa only [List.map_append] using
      (Reduces.cancel (pre := pre.map (relabel f)) (post := post.map (relabel f))
        (by simpa [relabel, List.map_append, he.1, he.2] using ht))

private theorem run_true_segment (s : ScanState ι) (hs : s.stack = []) (is : List ι) :
    (run s (is.map (true, ·))).pairs = s.pairs := by
  induction is generalizing s with
  | nil => rfl
  | cons i is ih =>
    simpa [run, step, hs] using ih (step s (true, i)) (by simp [step, hs])

private theorem run_false_segment (s : ScanState ι) (is : List ι) :
    (run s (is.map (false, ·))).pairs = s.pairs := by
  induction is generalizing s with
  | nil => rfl
  | cons i is ih => exact ih (step s (false, i))

theorem scan_unmatched_word_pairs (ones zeros : List ι) :
    (scan (ones.map (true, ·) ++ zeros.map (false, ·))).pairs = ∅ := by
  rw [scan, show ∀ a b : List (Token ι), run (⟨[], [], ∅⟩ : ScanState ι) (a ++ b) =
    run (run ⟨[], [], ∅⟩ a) b by intro a b; simp [run], run_false_segment]
  exact run_true_segment _ rfl ones

end Scan

section Positions

variable {ι : Type u} [LinearOrder ι]

/-- Positions occur from left to right in strictly increasing order. -/
def Ordered (w : List (Token ι)) : Prop := w.Pairwise fun a b => a.2 < b.2

/-- The indices that occur in some pair. -/
def used (P : Finset (ι × ι)) : Finset ι := P.image Prod.fst ∪ P.image Prod.snd

theorem mem_used {P : Finset (ι × ι)} {i : ι} :
    i ∈ used P ↔ ∃ p ∈ P, i = p.1 ∨ i = p.2 := by
  simp only [used, Finset.mem_union, Finset.mem_image]
  constructor
  · rintro (⟨p, hp, he⟩ | ⟨p, hp, he⟩)
    · exact ⟨p, hp, Or.inl he.symm⟩
    · exact ⟨p, hp, Or.inr he.symm⟩
  · rintro ⟨p, hp, he | he⟩
    · exact Or.inl ⟨p, hp, he.symm⟩
    · exact Or.inr ⟨p, hp, he.symm⟩

private theorem used_insert (i j : ι) (P : Finset (ι × ι)) :
    used (insert (i, j) P) = insert i (insert j (used P)) := by
  ext k
  simp only [used, Finset.image_insert, Finset.mem_union, Finset.mem_insert]
  tauto

private theorem adjacent_bounds {pre post : List (Token ι)} {i j : ι}
    (hw : Ordered (pre ++ (false, i) :: (true, j) :: post)) :
    i < j ∧ (∀ a ∈ pre, a.2 < i) ∧ (∀ a ∈ post, j < a.2) := by
  have h := List.pairwise_append.mp hw
  have ht := List.pairwise_cons.mp h.2.1
  exact ⟨ht.1 (true, j) (by simp), fun a ha => h.2.2 a ha (false, i) (by simp),
    (List.pairwise_cons.mp ht.2).1⟩

theorem Reduces.sublist {w r : List (Token ι)} {P : Finset (ι × ι)} (h : Reduces w r P) :
    r.Sublist w := by
  induction h with
  | refl => exact List.Sublist.refl _
  | @cancel pre post P i j h ih =>
    exact ((List.sublist_cons_self (true, j) post).cons (false, i)).append_left pre |>.trans ih

/-- Each surviving token lies outside every interval already erased. -/
theorem Reduces.residual_outside {w r : List (Token ι)} {P : Finset (ι × ι)} (h : Reduces w r P)
    (hw : Ordered w) : ∀ p ∈ P, ∀ a ∈ r, a.2 < p.1 ∨ p.2 < a.2 := by
  induction h with
  | refl => simp
  | @cancel pre post P i j h ih =>
    intro p hp a ha
    have bounds := adjacent_bounds (List.Pairwise.sublist h.sublist hw)
    rcases Finset.mem_insert.mp hp with rfl | hp
    · exact (List.mem_append.mp ha).elim (fun hpre => Or.inl (bounds.2.1 a hpre))
        (fun hpost => Or.inr (bounds.2.2 a hpost))
    · apply ih p hp a
      exact (List.mem_append.mp ha).elim (fun hpre => List.mem_append.mpr (Or.inl hpre))
        (fun hpost => List.mem_append.mpr (Or.inr (by simp [hpost])))

/-- The stored pair has actual zero and one endpoints in the input. -/
theorem Reduces.endpoints {w r : List (Token ι)} {P : Finset (ι × ι)} (h : Reduces w r P)
    (hw : Ordered w) : ∀ p ∈ P, p.1 < p.2 ∧ (false, p.1) ∈ w ∧ (true, p.2) ∈ w := by
  induction h with
  | refl => simp
  | @cancel pre post P i j h ih =>
    intro p hp
    rcases Finset.mem_insert.mp hp with rfl | hp
    · exact ⟨(adjacent_bounds (List.Pairwise.sublist h.sublist hw)).1,
        h.sublist.subset (by simp), h.sublist.subset (by simp)⟩
    · exact ih p hp

/-- A token is retained or its index has been used in an actual cancellation. -/
theorem Reduces.mem_residue_or_used {w r : List (Token ι)} {P : Finset (ι × ι)} (h : Reduces w r P)
    {a : Token ι} (ha : a ∈ w) : a ∈ r ∨ a.2 ∈ used P := by
  induction h with
  | refl => exact Or.inl ha
  | @cancel pre post P i j h ih =>
    rw [used_insert]
    rcases ih with hm | hu
    · simp only [List.mem_append, List.mem_cons] at hm
      rcases hm with hm | rfl | rfl | hm
      · exact Or.inl (List.mem_append_left _ hm)
      · exact Or.inr (Finset.mem_insert_self _ _)
      · exact Or.inr (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
      · exact Or.inl (List.mem_append_right _ hm)
    · exact Or.inr (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu))

theorem Reduces.residue_index_unused {w r : List (Token ι)} {P : Finset (ι × ι)} (h : Reduces w r P)
    (hw : Ordered w) {a : Token ι} (ha : a ∈ r) : a.2 ∉ used P := by
  rintro hu
  obtain ⟨p, hp, he | he⟩ := mem_used.mp hu
  · have ho := h.residual_outside hw p hp a ha
    rw [he] at ho
    exact ho.elim (lt_irrefl _) (not_lt_of_gt (h.endpoints hw p hp).1)
  · have ho := h.residual_outside hw p hp a ha
    rw [he] at ho
    exact ho.elim (not_lt_of_gt (h.endpoints hw p hp).1) (lt_irrefl _)

/-- Distinct recorded intervals are disjoint or one is strictly inside the other. -/
theorem Reduces.nested_or_disjoint {w r : List (Token ι)} {P : Finset (ι × ι)} (h : Reduces w r P)
    (hw : Ordered w) : ∀ p ∈ P, ∀ q ∈ P, p ≠ q →
      p.2 < q.1 ∨ q.2 < p.1 ∨ (p.1 < q.1 ∧ q.2 < p.2) ∨ (q.1 < p.1 ∧ p.2 < q.2) := by
  induction h with
  | refl => simp
  | @cancel pre post P i j h ih =>
    have hij := (adjacent_bounds (List.Pairwise.sublist h.sublist hw)).1
    have hr {p : ι × ι} (hp : p ∈ P) :
        j < p.1 ∨ p.2 < i ∨ (i < p.1 ∧ p.2 < j) := by
      have hi := h.residual_outside hw p hp (false, i) (by simp)
      have hj := h.residual_outside hw p hp (true, j) (by simp)
      rcases hi with hi | hi <;> rcases hj with hj | hj
      · exact Or.inl hj
      · exact Or.inr (Or.inr ⟨hi, hj⟩)
      · exact (lt_irrefl _ (hi.trans (hij.trans (hj.trans (h.endpoints hw p hp).1)))).elim
      · exact Or.inr (Or.inl hi)
    intro p hp q hq he
    rcases Finset.mem_insert.mp hp with rfl | hp
    · rcases Finset.mem_insert.mp hq with rfl | hq
      · exact (he rfl).elim
      · rcases hr hq with h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h))
    · rcases Finset.mem_insert.mp hq with rfl | hq
      · rcases hr hp with h | h | h
        · exact Or.inr (Or.inl h)
        · exact Or.inl h
        · exact Or.inr (Or.inr (Or.inr h))
      · exact ih p hp q hq he

/-- Every input position strictly inside a pair belongs to a pair inside it. -/
theorem Reduces.internal_pair {w r : List (Token ι)} {P : Finset (ι × ι)} (h : Reduces w r P)
    (hw : Ordered w) {p : ι × ι} (hp : p ∈ P) {a : Token ι} (ha : a ∈ w)
    (hlo : p.1 < a.2) (hhi : a.2 < p.2) :
    ∃ q ∈ P, p.1 < q.1 ∧ q.2 < p.2 ∧ (a.2 = q.1 ∨ a.2 = q.2) := by
  rcases h.mem_residue_or_used ha with hr | hu
  · exact ((h.residual_outside hw p hp a hr).elim (lt_asymm hlo) (lt_asymm hhi)).elim
  · obtain ⟨q, hq, he⟩ := mem_used.mp hu
    have hneq : p ≠ q := by
      intro hpq
      rcases he with he | he
      · exact (ne_of_gt hlo) (he.trans (congrArg Prod.fst hpq).symm)
      · exact (ne_of_lt hhi) (he.trans (congrArg Prod.snd hpq).symm)
    have hqq := (h.endpoints hw q hq).1
    have hqa : q.1 ≤ a.2 := he.elim (fun v => le_of_eq v.symm) (fun v => v.symm ▸ le_of_lt hqq)
    have haq : a.2 ≤ q.2 := he.elim (fun v => v.symm ▸ le_of_lt hqq) le_of_eq
    rcases h.nested_or_disjoint hw p hp q hq hneq with hb | hb | hb | hb
    · exact (not_lt_of_ge ((le_of_lt hb).trans hqa) hhi).elim
    · exact (not_lt_of_ge (haq.trans (le_of_lt hb)) hlo).elim
    · exact ⟨q, hq, hb.1, hb.2, he⟩
    · rcases he with he | he
      · exact ((lt_asymm hlo) (he.symm ▸ hb.1)).elim
      · exact ((lt_asymm hhi) (he.symm ▸ hb.2)).elim

/-- The remaining word is exactly the input filtered to the unused indices. -/
theorem Reduces.residue_eq_filter {w r : List (Token ι)} {P : Finset (ι × ι)} (h : Reduces w r P)
    (hw : Ordered w) : r = w.filter (fun a => decide (a.2 ∉ used P)) := by
  induction h with
  | refl => simp [used]
  | @cancel pre post P i j h ih =>
    have bounds := adjacent_bounds (List.Pairwise.sublist h.sublist hw)
    let keep : Token ι → Bool := fun a => decide (a.2 ≠ i ∧ a.2 ≠ j)
    have before : pre.filter keep = pre := List.filter_eq_self.mpr fun a ha => by
      have ha' := bounds.2.1 a ha
      exact decide_eq_true ⟨ne_of_lt ha', ne_of_lt (ha'.trans bounds.1)⟩
    have after : post.filter keep = post := List.filter_eq_self.mpr fun a ha => by
      have ha' := bounds.2.2 a ha
      exact decide_eq_true ⟨ne_of_gt (bounds.1.trans ha'), ne_of_gt ha'⟩
    have hzero : keep (false, i) = false := by simp [keep]
    have hone : keep (true, j) = false := by simp [keep]
    calc
      pre ++ post = (pre ++ (false, i) :: (true, j) :: post).filter keep := by
        simp [List.filter_append, hzero, hone, before, after]
      _ = (w.filter fun a => decide (a.2 ∉ used P)).filter keep := by rw [ih]
      _ = _ := by
        rw [List.filter_filter]
        congr 1
        funext a
        simp [keep, used_insert, Finset.mem_insert, not_or, Bool.and_assoc]

/-- Number of one-bits in a tagged word. -/
def taggedRank (w : List (Token ι)) : ℕ := (w.map Prod.fst).count true

/-- Each actual cancellation removes two positions and one one-bit. -/
theorem Reduces.length_and_rank {w r : List (Token ι)} {P : Finset (ι × ι)} (h : Reduces w r P)
    (hw : Ordered w) :
    w.length = r.length + 2 * P.card ∧ taggedRank w = taggedRank r + P.card := by
  induction h with
  | refl => simp
  | @cancel pre post P i j h ih =>
    have fresh : (i, j) ∉ P := by
      intro he
      exact h.residue_index_unused hw (a := (false, i)) (by simp)
        (mem_used.mpr ⟨(i, j), he, Or.inl rfl⟩)
    obtain ⟨hlen, hrank⟩ := ih
    constructor
    · simp only [List.length_append, List.length_cons, Finset.card_insert_of_notMem fresh] at hlen ⊢
      omega
    · simp [taggedRank, List.count_append, Finset.card_insert_of_notMem fresh] at hrank ⊢
      omega

/-- In the actual scan, no unmatched zero precedes an unmatched one. -/
theorem scan_unmatched_ones_before_zeros (w : List (Token ι)) (hw : Ordered w) {i j : ι}
    (hi : (false, i) ∈ (scan w).residue) (hj : (true, j) ∈ (scan w).residue) : j < i := by
  have hsorted := List.Pairwise.sublist (scan_reduces w).sublist hw
  have hc := (List.pairwise_append.mp hsorted).2.2
  have hi' : (false, i) ∉ (scan w).unmatchedOnes.reverse.map (true, ·) := by simp
  have hj' : (true, j) ∉ (scan w).stack.reverse.map (false, ·) := by simp
  exact hc (true, j) ((List.mem_append.mp hj).resolve_right hj')
    (false, i) ((List.mem_append.mp hi).resolve_left hi')

end Positions

section BooleanWords

variable {n : ℕ}

/-- A Boolean word with the fixed increasing order on its positions. -/
abbrev Word (n : ℕ) := Fin n → Bool

/-- Attach the original coordinate to every bit, from left to right. -/
def tagged (w : Word n) : List (Token (Fin n)) := (List.finRange n).map (fun i => (w i, i))

theorem tagged_ordered (w : Word n) : Ordered (tagged w) :=
  List.pairwise_map.mpr (List.pairwise_lt_finRange n)

private theorem bit_of_mem_tagged {w : Word n} {b : Bool} {i : Fin n}
    (h : (b, i) ∈ tagged w) : w i = b := by
  obtain ⟨j, _, he⟩ := List.mem_map.mp h
  have hj : j = i := congrArg Prod.snd he
  simpa only [hj] using congrArg Prod.fst he

/-- The match record is a set of ordered pairs produced by the actual scan. -/
def matchingRecord (w : Word n) : Finset (Fin n × Fin n) := (scan (tagged w)).pairs

/-- All unmatched positions of the given record, listed in their original order. -/
def freeSlots (P : Finset (Fin n × Fin n)) : List (Fin n) :=
  (List.finRange n).filter fun i => decide (i ∉ used P)

private theorem mem_freeSlots {P : Finset (Fin n × Fin n)} {i : Fin n} :
    i ∈ freeSlots P ↔ i ∉ used P := by simp [freeSlots, List.mem_finRange]

private theorem freeSlots_nodup (P : Finset (Fin n × Fin n)) : (freeSlots P).Nodup :=
  (List.nodup_finRange n).filter _

theorem residue_word (w : Word n) :
    (scan (tagged w)).residue = (freeSlots (matchingRecord w)).map (fun i => (w i, i)) := by
  rw [(scan_reduces (tagged w)).residue_eq_filter (tagged_ordered w)]
  simp only [tagged, List.filter_map, freeSlots, matchingRecord, Function.comp_def]
  rfl

theorem free_slots_in_scan_order (w : Word n) :
    freeSlots (matchingRecord w) =
      (scan (tagged w)).unmatchedOnes.reverse ++ (scan (tagged w)).stack.reverse := by
  have h := congrArg (List.map Prod.snd) (residue_word w)
  simpa [ScanState.residue, List.map_map, Function.comp_def] using h.symm

/-- Keep the paired bits and write ones on the first `k` unmatched positions. -/
def candidate (w : Word n) (k : ℕ) : Word n := fun i =>
  if i ∈ used (matchingRecord w) then w i else decide (i ∈ (freeSlots (matchingRecord w)).take k)

private theorem not_mem_take_of_mem_drop {ι : Type*} {l : List ι}
    (h : l.Nodup) {k : ℕ} {a : ι} (ha : a ∈ l.drop k) : a ∉ l.take k := by
  intro hb
  have hn : (l.take k ++ l.drop k).Pairwise (· ≠ ·) := by
    simpa only [List.take_append_drop] using h
  exact (List.pairwise_append.mp hn).2.2 a hb a ha rfl

private theorem mark_at_cursor {ι : Type*} [DecidableEq ι] (l : List ι) (hl : l.Nodup) (k : ℕ) :
    (l.map fun i => (decide (i ∈ l.take k), i)) =
      (l.take k).map (true, ·) ++ (l.drop k).map (false, ·) := by
  let f : ι → Token ι := fun i => (decide (i ∈ l.take k), i)
  calc
    _ = (l.take k).map f ++ (l.drop k).map f := by
      rw [← List.map_append, List.take_append_drop]
    _ = _ := by
      congr 1
      · exact List.map_inj_left.mpr fun i hi => by simp [f, hi]
      · exact List.map_inj_left.mpr fun i hi => by
          simp [f, not_mem_take_of_mem_drop hl hi]

private theorem candidate_free_word (w : Word n) (k : ℕ) :
    ((freeSlots (matchingRecord w)).map fun i => (candidate w k i, i)) =
      ((freeSlots (matchingRecord w)).take k).map (true, ·) ++
        ((freeSlots (matchingRecord w)).drop k).map (false, ·) := by
  calc
    _ = ((freeSlots (matchingRecord w)).map fun i => (decide (i ∈ (freeSlots (matchingRecord w)).take k), i)) :=
      List.map_inj_left.mpr fun i hi => by simp [candidate, mem_freeSlots.mp hi]
    _ = _ := mark_at_cursor _ (freeSlots_nodup _) k

/-- Replacing the unmatched bits at any cursor leaves the actual scan record unchanged. -/
theorem candidate_matches (w : Word n) (k : ℕ) : matchingRecord (candidate w k) = matchingRecord w := by
  have hw := scan_reduces (tagged w)
  have fixed : ∀ p ∈ matchingRecord w, candidate w k p.1 = false ∧ candidate w k p.2 = true := by
    intro p hp
    have ha := hw.endpoints (tagged_ordered w) p hp
    have h₁ := mem_used.mpr ⟨p, hp, Or.inl rfl⟩
    have h₂ := mem_used.mpr ⟨p, hp, Or.inr rfl⟩
    exact ⟨by simpa [candidate, h₁] using bit_of_mem_tagged ha.2.1,
      by simpa [candidate, h₂] using bit_of_mem_tagged ha.2.2⟩
  have hr := hw.relabel_preserving_pairs (candidate w k) fixed
  have he : (tagged w).map (relabel (candidate w k)) = tagged (candidate w k) := by
    simp [tagged, List.map_map, Function.comp_def, relabel]
  have hu : (scan (tagged w)).residue.map (relabel (candidate w k)) =
      ((freeSlots (matchingRecord w)).take k).map (true, ·) ++
        ((freeSlots (matchingRecord w)).drop k).map (false, ·) := by
    rw [residue_word, List.map_map]
    exact candidate_free_word w k
  rw [he, hu] at hr
  have heq := congrArg ScanState.pairs (hr.run_eq ⟨[], [], ∅⟩)
  change matchingRecord (candidate w k) = matchingRecord w ∪
    (scan (((freeSlots (matchingRecord w)).take k).map (true, ·) ++
      ((freeSlots (matchingRecord w)).drop k).map (false, ·))).pairs at heq
  rwa [scan_unmatched_word_pairs, Finset.union_empty] at heq

private theorem bit_unmatched_iff (y : Word n) {i : Fin n} (hi : i ∉ used (matchingRecord y)) :
    y i = true ↔ i ∈ (scan (tagged y)).unmatchedOnes.reverse := by
  constructor
  · intro hy
    have ht : (true, i) ∈ (scan (tagged y)).residue := by
      rw [residue_word]
      exact List.mem_map.mpr ⟨i, mem_freeSlots.mpr hi, by rw [hy]⟩
    simp [ScanState.residue] at ht
    simpa only [List.mem_reverse] using ht
  · intro hy
    have ht : (true, i) ∈ (scan (tagged y)).residue :=
      List.mem_append_left _ (List.mem_map.mpr ⟨i, hy, rfl⟩)
    exact bit_of_mem_tagged ((scan_reduces (tagged y)).sublist.subset ht)

/-- The words having a given actual scan record are exactly its cursor words. -/
theorem matches_iff_candidate (w y : Word n) :
    matchingRecord y = matchingRecord w ↔ ∃ k ≤ (freeSlots (matchingRecord w)).length, y = candidate w k := by
  constructor
  · intro h
    let k := (scan (tagged y)).unmatchedOnes.length
    have free : freeSlots (matchingRecord w) =
        (scan (tagged y)).unmatchedOnes.reverse ++ (scan (tagged y)).stack.reverse := by
      rw [← h, free_slots_in_scan_order]
    have bound : k ≤ (freeSlots (matchingRecord w)).length := by
      rw [free]
      simp [k]
    have hprefix : (freeSlots (matchingRecord w)).take k = (scan (tagged y)).unmatchedOnes.reverse := by
      have hk : k = (scan (tagged y)).unmatchedOnes.reverse.length := by simp [k]
      rw [free, hk, List.take_append_of_le_length le_rfl, List.take_length]
    refine ⟨k, bound, ?_⟩
    funext i
    by_cases hi : i ∈ used (matchingRecord w)
    · obtain ⟨p, hp, hslot⟩ := mem_used.mp hi
      have hp' : p ∈ matchingRecord y := h.symm ▸ hp
      have ha := (scan_reduces (tagged w)).endpoints (tagged_ordered w) p hp
      have hb := (scan_reduces (tagged y)).endpoints (tagged_ordered y) p hp'
      rw [candidate, if_pos hi]
      rcases hslot with rfl | rfl
      · exact (bit_of_mem_tagged hb.2.1).trans (bit_of_mem_tagged ha.2.1).symm
      · exact (bit_of_mem_tagged hb.2.2).trans (bit_of_mem_tagged ha.2.2).symm
    · have hi' : i ∉ used (matchingRecord y) := h.symm ▸ hi
      apply Bool.eq_iff_iff.mpr
      simpa [candidate, hi, hprefix] using bit_unmatched_iff y hi'
  · rintro ⟨k, _, rfl⟩
    exact candidate_matches w k

/-- The Boolean rank counts the one-bits in the word. -/
def wordRank (w : Word n) : ℕ := taggedRank (tagged w)

private theorem rank_of_unmatched_word (ones zeros : List (Fin n)) :
    taggedRank (ones.map (true, ·) ++ zeros.map (false, ·)) = ones.length := by
  simp [taggedRank, List.map_map, List.count_append, Function.comp_def, List.count_replicate]

/-- At a cursor in range there are exactly its many unmatched one-bits. -/
theorem candidate_rank (w : Word n) {k : ℕ} (hk : k ≤ (freeSlots (matchingRecord w)).length) :
    wordRank (candidate w k) = (matchingRecord w).card + k := by
  have hr := (scan_reduces (tagged (candidate w k))).length_and_rank (tagged_ordered _)
  have hrank := hr.2
  change wordRank (candidate w k) =
    taggedRank (scan (tagged (candidate w k))).residue + (matchingRecord (candidate w k)).card at hrank
  rw [residue_word, candidate_matches, candidate_free_word, rank_of_unmatched_word,
    List.length_take, Nat.min_eq_left hk] at hrank
  exact hrank.trans (Nat.add_comm _ _)

/-- Consecutive cursors are one-step covers in the pointwise Boolean lattice. -/
theorem candidate_cover (w : Word n) {k : ℕ} (hk : k < (freeSlots (matchingRecord w)).length) :
    candidate w k ⋖ candidate w (k + 1) := by
  let l := freeSlots (matchingRecord w)
  have hk' : k < l.length := hk
  let i := l[k]
  have hi : i ∈ l := List.getElem_mem hk'
  have hunused : i ∉ used (matchingRecord w) := mem_freeSlots.mp hi
  have hstep : l.take (k + 1) = l.take k ++ [i] := List.take_succ_eq_append_getElem hk'
  have hdrop : i ∈ l.drop k := by
    rw [List.drop_eq_getElem_cons hk']
    exact List.mem_cons_self ..
  have hn : i ∉ l.take k := not_mem_take_of_mem_drop (freeSlots_nodup _) hdrop
  have hy : i ∈ l.take (k + 1) := by rw [hstep]; simp
  apply Pi.covBy_iff.mpr
  refine ⟨i, ?_, ?_⟩
  · have hn' : i ∉ (freeSlots (matchingRecord w)).take k := hn
    have hy' : i ∈ (freeSlots (matchingRecord w)).take (k + 1) := hy
    have hb₀ : candidate w k i = false := by simp [candidate, hunused, hn']
    have hb₁ : candidate w (k + 1) i = true := by simp [candidate, hunused, hy']
    rw [hb₀, hb₁]
    exact Bool.covBy_iff.mpr (by decide)
  · intro j hj
    by_cases huse : j ∈ used (matchingRecord w)
    · simp [candidate, huse]
    · have he : j ∈ l.take k ↔ j ∈ l.take (k + 1) := by
        rw [hstep, List.mem_append, List.mem_singleton]
        simp [hj]
      exact Bool.eq_iff_iff.mpr (by simpa [candidate, huse, l] using he)

theorem candidate_le (w : Word n) {k l : ℕ} (hkl : k ≤ l)
    (hl : l ≤ (freeSlots (matchingRecord w)).length) : candidate w k ≤ candidate w l := by
  induction l generalizing k with
  | zero =>
    have hk : k = 0 := by omega
    rw [hk]
  | succ l ih =>
    by_cases he : k = l + 1
    · rw [he]
    · exact (ih (by omega) (by omega)).trans (candidate_cover w (by omega)).lt.le

/-- The two extreme members of each actual record's fiber have ranks summing to `n`. -/
theorem candidate_endpoints_symmetric (w : Word n) :
    wordRank (candidate w 0) + wordRank (candidate w (freeSlots (matchingRecord w)).length) = n := by
  have hlen := ((scan_reduces (tagged w)).length_and_rank (tagged_ordered w)).1
  rw [residue_word] at hlen
  simp only [tagged, List.length_map, List.length_finRange] at hlen
  change n = (freeSlots (matchingRecord w)).length + 2 * (matchingRecord w).card at hlen
  have h₀ := candidate_rank w (Nat.zero_le (freeSlots (matchingRecord w)).length)
  have hm := candidate_rank w (le_refl (freeSlots (matchingRecord w)).length)
  omega

/-- The stack records partition the fixed-length words into symmetric saturated chains. -/
theorem symmetric_saturated_fibers (w : Word n) :
    let m := (freeSlots (matchingRecord w)).length
    (∀ y, matchingRecord y = matchingRecord w ↔ ∃ k ≤ m, y = candidate w k) ∧
    (∀ k l, k ≤ l → l ≤ m → candidate w k ≤ candidate w l) ∧
    (∀ k < m, candidate w k ⋖ candidate w (k + 1)) ∧
    wordRank (candidate w 0) + wordRank (candidate w m) = n :=
  ⟨matches_iff_candidate w, fun _ _ h hl => candidate_le w h hl,
    fun _ hk => candidate_cover w hk, candidate_endpoints_symmetric w⟩

/-- Every word belongs to the cursor chain of exactly one attainable record. -/
theorem partition_by_matching_records (w : Word n) :
    ∃! P : Finset (Fin n × Fin n), ∃ x : Word n, matchingRecord x = P ∧
      ∃ k ≤ (freeSlots P).length, w = candidate x k := by
  refine ⟨matchingRecord w, ?_, ?_⟩
  · exact ⟨w, rfl, (matches_iff_candidate w w).mp rfl⟩
  · rintro P ⟨x, hP, k, _, hw⟩
    exact hP.symm.trans ((candidate_matches x k).symm.trans (congrArg matchingRecord hw).symm)

theorem candidate_cursor_injective (w : Word n) {k l : ℕ}
    (hk : k ≤ (freeSlots (matchingRecord w)).length)
    (hl : l ≤ (freeSlots (matchingRecord w)).length)
    (h : candidate w k = candidate w l) : k = l := by
  have he := congrArg wordRank h
  rw [candidate_rank w hk, candidate_rank w hl] at he
  exact Nat.add_left_cancel he

/-- Decode using only a record and the number of unmatched ones. -/
def reconstruct (P : Finset (Fin n × Fin n)) (k : ℕ) : Word n := fun i =>
  if i ∈ used P then decide (i ∈ P.image Prod.snd)
  else decide (i ∈ (freeSlots P).take k)

private theorem bit_of_used_index (w : Word n) {i : Fin n} (hi : i ∈ used (matchingRecord w)) :
    w i = true ↔ i ∈ (matchingRecord w).image Prod.snd := by
  constructor
  · intro hb
    obtain ⟨p, hp, he | he⟩ := mem_used.mp hi
    · have hzero := bit_of_mem_tagged ((scan_reduces (tagged w)).endpoints (tagged_ordered w) p hp).2.1
      rw [he, hzero] at hb
      cases hb
    · exact Finset.mem_image.mpr ⟨p, hp, he.symm⟩
  · intro hp
    obtain ⟨p, hp, he⟩ := Finset.mem_image.mp hp
    rw [← he]
    exact bit_of_mem_tagged ((scan_reduces (tagged w)).endpoints (tagged_ordered w) p hp).2.2

theorem candidate_eq_reconstruct (w : Word n) (k : ℕ) :
    candidate w k = reconstruct (matchingRecord w) k := by
  funext i
  by_cases hi : i ∈ used (matchingRecord w)
  · rw [candidate, reconstruct, if_pos hi, if_pos hi]
    exact Bool.eq_iff_iff.mpr (by simpa using bit_of_used_index w hi)
  · simp [candidate, reconstruct, hi]

/-- The scan record and the number of unmatched ones recover the input word. -/
theorem reconstruct_input (w : Word n) :
    reconstruct (matchingRecord w) (scan (tagged w)).unmatchedOnes.length = w := by
  obtain ⟨k, hk, he⟩ := (matches_iff_candidate w w).mp rfl
  have hr := ((scan_reduces (tagged w)).length_and_rank (tagged_ordered w)).2
  change wordRank w = taggedRank (scan (tagged w)).residue + (matchingRecord w).card at hr
  rw [ScanState.residue, rank_of_unmatched_word, List.length_reverse] at hr
  have hc := candidate_rank w hk
  rw [← he] at hc
  have hcursor : (scan (tagged w)).unmatchedOnes.length = k := by omega
  rw [hcursor, ← candidate_eq_reconstruct]
  exact he.symm

end BooleanWords

end MathLibrary.Combinatorics.BooleanBracketChains
