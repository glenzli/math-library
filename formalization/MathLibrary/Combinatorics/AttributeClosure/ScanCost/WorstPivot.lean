import MathLibrary.Combinatorics.AttributeClosure.Next.LecticSuccessors
import Mathlib.Data.List.FinRange

/-!
# A descending scan that tests every position

Every nonempty input closes to the full record. Starting at the empty
record, only the smallest position preserves the prefix.
-/

namespace MathLibrary.Combinatorics.AttributeClosure

variable {n : ℕ}

/-- Record each closure candidate that is tested and stop at the first successful test. -/
def tracedScan (c : ClosureOperator (Finset (Fin n))) (A : Finset (Fin n)) :
    List (Fin n) → List (Fin n × Finset (Fin n)) × Option (Finset (Fin n))
  | [] => ([], none)
  | i :: rest =>
    if i ∈ A then tracedScan c A rest
    else
      let B := candidate c A i
      if prefixOf B i = prefixOf A i then ([(i, B)], some B)
      else
        let tail := tracedScan c A rest
        ((i, B) :: tail.1, tail.2)

/-- When each previous position is tested and rejected, its candidate appears in the trace. -/
theorem tracedScan_after_rejections (c : ClosureOperator (Finset (Fin n)))
    (A : Finset (Fin n)) (earlier : List (Fin n)) (last : Fin n)
    (failed : ∀ i ∈ earlier, i ∉ A ∧ ¬ Admissible c A i) (hit : Admissible c A last) :
    tracedScan c A (earlier ++ [last]) =
      ((earlier ++ [last]).map (fun i => (i, candidate c A i)), some (candidate c A last)) := by
  induction earlier with
  | nil => simp [tracedScan, hit.1, hit.2]
  | cons i rest ih =>
    obtain ⟨absent, rejected⟩ := failed i (List.mem_cons_self ..)
    have differs : prefixOf (candidate c A i) i ≠ prefixOf A i := fun equal => rejected ⟨absent, equal⟩
    have later := ih (fun j hj => failed j (List.mem_cons_of_mem _ hj))
    simp [tracedScan, absent, differs, later]

/-- The empty record is fixed, and every nonempty record closes to the full record. -/
def fullClosure (k : ℕ) : ClosureOperator (Finset (Fin (k + 1))) where
  toFun A := if A.Nonempty then Finset.univ else ∅
  monotone' := by
    intro A B included
    by_cases hA : A.Nonempty
    · have hB : B.Nonempty := hA.mono included
      simp [hA, hB]
    · simp [hA]
  le_closure' A := by
    rcases A.eq_empty_or_nonempty with empty | nonempty
    · simp [empty]
    · simp [nonempty]
  idempotent' A := by
    have full : (Finset.univ : Finset (Fin (k + 1))).Nonempty := ⟨0, Finset.mem_univ _⟩
    by_cases nonempty : A.Nonempty <;> simp [nonempty, full]

theorem candidate_fullClosure (k : ℕ) (i : Fin (k + 1)) :
    candidate (fullClosure k) ∅ i = Finset.univ := by
  have nonempty : (insert i (prefixOf ∅ i)).Nonempty := ⟨i, Finset.mem_insert_self _ _⟩
  change (if (insert i (prefixOf ∅ i)).Nonempty then Finset.univ else ∅) = Finset.univ
  simp [nonempty]

/-- The initial position is the only one with an unchanged prefix. -/
theorem admissible_fullClosure_iff_zero (k : ℕ) (i : Fin (k + 1)) :
    Admissible (fullClosure k) ∅ i ↔ i = 0 := by
  constructor
  · intro h
    by_contra different
    have positive : 0 < i := lt_of_le_of_ne (Fin.zero_le _) (Ne.symm different)
    have inside : (0 : Fin (k + 1)) ∈ prefixOf (candidate (fullClosure k) ∅ i) i := by
      simp [candidate_fullClosure, prefixOf, positive]
    rw [h.2] at inside
    simp [prefixOf] at inside
  · rintro rfl
    simp [Admissible, candidate_fullClosure, prefixOf]

/-- The actual NextClosure step returns the full record from the empty record. -/
theorem fullClosure_next (k : ℕ) : lecticNext (fullClosure k) ∅ = some Finset.univ := by
  have positions : admissiblePositions (fullClosure k) ∅ = {0} := by
    ext i
    rw [mem_admissiblePositions, admissible_fullClosure_iff_zero, Finset.mem_singleton]
  simp [lecticNext, positions, candidate_fullClosure]

/-- Every candidate is the full record, and the first success is the last scanned position. -/
theorem fullClosure_scan_trace (k : ℕ) :
    tracedScan (fullClosure k) ∅ (List.finRange (k + 1)).reverse =
      ((List.finRange (k + 1)).reverse.map (fun i => (i, Finset.univ)), some Finset.univ) := by
  rw [List.finRange_succ, List.reverse_cons]
  have rejected (i : Fin (k + 1)) (member : i ∈ ((List.finRange k).map Fin.succ).reverse) :
      i ∉ (∅ : Finset (Fin (k + 1))) ∧ ¬ Admissible (fullClosure k) ∅ i := by
    have inMap : i ∈ (List.finRange k).map Fin.succ := List.mem_reverse.mp member
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp inMap
    exact ⟨Finset.notMem_empty _, fun eligible => Fin.succ_ne_zero j
      ((admissible_fullClosure_iff_zero k j.succ).1 eligible)⟩
  simpa only [candidate_fullClosure] using
    tracedScan_after_rejections (fullClosure k) ∅ _ 0 rejected ((admissible_fullClosure_iff_zero k 0).2 rfl)

/-- Exercise 40.5: there are exactly `n` candidate tests before the next record is found. -/
theorem exists_full_cost_successor {n : ℕ} (positive : 0 < n) :
    ∃ c : ClosureOperator (Finset (Fin n)), c ∅ = ∅ ∧ lecticNext c ∅ = some Finset.univ ∧
      (tracedScan c ∅ (List.finRange n).reverse).1.length = n := by
  cases n with
  | zero => exact (Nat.not_lt_zero _ positive).elim
  | succ k =>
    refine ⟨fullClosure k, ?_, fullClosure_next k, ?_⟩
    · change (if (∅ : Finset (Fin (k + 1))).Nonempty then Finset.univ else ∅) = ∅
      simp
    · simp [fullClosure_scan_trace]

end MathLibrary.Combinatorics.AttributeClosure
