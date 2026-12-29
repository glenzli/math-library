import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Abel

/-!
# Finite cyclic intervals

A state belongs to an interval when its positive modular offset from
the start is less than the length. For a proper nonempty interval the
first state is the unique member whose predecessor is outside.
-/

set_option autoImplicit false

namespace MathLibrary.MathematicalComputerScience

variable {n : ℕ} [NeZero n]

def last_fin_state (n : ℕ) [NeZero n] : Fin n :=
  ⟨n - 1, Nat.sub_lt (Nat.pos_of_ne_zero (NeZero.ne n)) (by decide)⟩

theorem fin_one_val_of_two (two : 2 ≤ n) : (1 : Fin n).val = 1 :=
  (Fin.val_one' n).trans (Nat.mod_eq_of_lt (by omega))

theorem last_fin_state_add_one (two : 2 ≤ n) : last_fin_state n + 1 = 0 := by
  apply Fin.ext
  rw [Fin.val_add, fin_one_val_of_two two, Fin.val_zero]
  change (n - 1 + 1) % n = 0
  rw [Nat.sub_add_cancel (by omega), Nat.mod_self]

theorem zero_sub_one_last_fin_state (two : 2 ≤ n) : (0 : Fin n) - 1 = last_fin_state n :=
  sub_eq_iff_eq_add.mpr (last_fin_state_add_one two).symm

theorem fin_add_one_val_of_not_last (two : 2 ≤ n) {q : Fin n} (notLast : q ≠ last_fin_state n) :
    (q + 1).val = q.val + 1 := by
  have atMost := q.isLt
  have unequal : q.val ≠ n - 1 := fun equation => notLast (Fin.ext equation)
  rw [Fin.val_add, fin_one_val_of_two two, Nat.mod_eq_of_lt (by omega)]

def cyclic_state_interval (start : Fin n) (length : ℕ) : Finset (Fin n) :=
  Finset.univ.filter (fun q => (q - start).val < length)

omit [NeZero n] in
@[simp] theorem mem_cyclic_state_interval (start q : Fin n) (length : ℕ) :
    q ∈ cyclic_state_interval start length ↔ (q - start).val < length := by
  simp [cyclic_state_interval]

omit [NeZero n] in
@[simp] theorem cyclic_state_interval_zero (start : Fin n) : cyclic_state_interval start 0 = ∅ := by
  ext q
  simp

omit [NeZero n] in
@[simp] theorem cyclic_state_interval_full (start : Fin n) : cyclic_state_interval start n = Finset.univ := by
  ext q
  simp

@[simp] theorem cyclic_state_interval_one (start : Fin n) : cyclic_state_interval start 1 = {start} := by
  ext q
  rw [mem_cyclic_state_interval, Finset.mem_singleton]
  constructor
  · intro offset
    have zero : q - start = 0 := Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ offset))
    exact sub_eq_zero.mp zero
  · rintro rfl
    simp

theorem cyclic_offset_eq_iff (start q : Fin n) (j : ℕ) (within : j < n) :
    (q - start).val = j ↔ q = start + Fin.ofNat n j := by
  have reduce : (Fin.ofNat n j).val = j := Fin.val_ofNat n j |>.trans (Nat.mod_eq_of_lt within)
  rw [add_comm start, ← sub_eq_iff_eq_add, ← Fin.val_inj, reduce]

theorem cyclic_state_interval_card (start : Fin n) (length : ℕ) (within : length ≤ n) :
    (cyclic_state_interval start length).card = length := by
  let state (j : ℕ) := start + Fin.ofNat n j
  have image : cyclic_state_interval start length = (Finset.range length).image state := by
    ext q
    rw [mem_cyclic_state_interval, Finset.mem_image]
    constructor
    · intro offset
      exact ⟨(q - start).val, Finset.mem_range.mpr offset,
        ((cyclic_offset_eq_iff start q _ (q - start).isLt).mp rfl).symm⟩
    · rintro ⟨j, inRange, equals⟩
      have offset := (cyclic_offset_eq_iff start q j ((Finset.mem_range.mp inRange).trans_le within)).mpr equals.symm
      rw [offset]
      exact Finset.mem_range.mp inRange
  rw [image, Finset.card_image_of_injOn, Finset.card_range]
  intro i hi j hj same
  have values : Fin.ofNat n i = Fin.ofNat n j := add_left_cancel same
  have nI : i < n := (Finset.mem_range.mp hi).trans_le within
  have nJ : j < n := (Finset.mem_range.mp hj).trans_le within
  have numeric := congrArg Fin.val values
  simpa [Fin.val_ofNat, Nat.mod_eq_of_lt nI, Nat.mod_eq_of_lt nJ] using numeric

theorem cyclic_start_of_member_with_predecessor_outside (start q : Fin n)
    (length : ℕ) (member : q ∈ cyclic_state_interval start length)
    (outside : q - 1 ∉ cyclic_state_interval start length) : q = start := by
  by_contra different
  have nonzero : q - start ≠ 0 := fun eq => different (sub_eq_zero.mp eq)
  have stepped : (q - 1) - start = (q - start) - 1 := by abel
  apply outside
  rw [mem_cyclic_state_interval] at member ⊢
  rw [stepped, Fin.val_sub_one_of_ne_zero nonzero]
  exact (Nat.sub_le _ _).trans_lt member

/-- Math Workspace anchor: h-d0dd881c572a8e8d (A nonempty proper cyclic interval has a unique start). -/
theorem cyclic_state_interval_start_unique (two : 2 ≤ n) (start other : Fin n)
    {length otherLength : ℕ} (positive : 0 < length) (proper : length < n)
    (same : cyclic_state_interval start length = cyclic_state_interval other otherLength) :
    start = other := by
  have inside : start ∈ cyclic_state_interval start length := by simpa using positive
  have outside : start - 1 ∉ cyclic_state_interval start length := by
    rw [mem_cyclic_state_interval, show start - 1 - start = 0 - 1 by abel,
      zero_sub_one_last_fin_state two]
    change ¬ n - 1 < length
    omega
  rw [same] at inside outside
  exact cyclic_start_of_member_with_predecessor_outside other start otherLength inside outside

theorem cyclic_interval_insert_predecessor (two : 2 ≤ n) (start : Fin n) (k : ℕ) :
    insert (start - 1) (cyclic_state_interval start k) = cyclic_state_interval (start - 1) (k + 1) := by
  ext q
  rw [Finset.mem_insert, mem_cyclic_state_interval, mem_cyclic_state_interval]
  by_cases predecessor : q = start - 1
  · subst q
    simp
  · have stepped : q - (start - 1) = (q - start) + 1 := by abel
    have notLast : q - start ≠ last_fin_state n := by
      intro lands
      apply predecessor
      calc
        q = (q - start) + start := (sub_add_cancel _ _).symm
        _ = last_fin_state n + start := by rw [lands]
        _ = start - 1 := by rw [← zero_sub_one_last_fin_state two]; abel
    rw [stepped, fin_add_one_val_of_not_last two notLast]
    simp [predecessor]

theorem cyclic_interval_insert_final (start : Fin n) (k : ℕ) (proper : k < n) :
    insert (start + Fin.ofNat n k) (cyclic_state_interval start k) = cyclic_state_interval start (k + 1) := by
  ext q
  rw [Finset.mem_insert, mem_cyclic_state_interval, mem_cyclic_state_interval,
    ← cyclic_offset_eq_iff start q k proper]
  omega

theorem cyclic_final_offset (two : 2 ≤ n) (start q : Fin n) (length : ℕ)
    (member : q ∈ cyclic_state_interval start length)
    (outside : q + 1 ∉ cyclic_state_interval start length) :
    (q - start).val = length - 1 := by
  rw [mem_cyclic_state_interval] at member outside
  have stepped : (q + 1) - start = (q - start) + 1 := by abel
  rw [stepped] at outside
  by_cases atLast : q - start = last_fin_state n
  · rw [atLast] at member outside ⊢
    rw [last_fin_state_add_one two, Fin.val_zero] at outside
    omega
  · rw [fin_add_one_val_of_not_last two atLast] at outside
    omega

end MathLibrary.MathematicalComputerScience
