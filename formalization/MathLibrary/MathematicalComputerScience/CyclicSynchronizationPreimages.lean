import MathLibrary.MathematicalComputerScience.CyclicStateIntervals
import MathLibrary.MathematicalComputerScience.SynchronizingExamples

/-!
# Reversing the two cyclic reset letters

Preimages act on actual finite sets. The rotation moves an interval's start
back by one. The collapsing letter modifies just the membership of the last
state, producing exactly the growth, shrinkage, and unchanged cases.
-/

set_option autoImplicit false

namespace MathLibrary.MathematicalComputerScience

section FinitePreimage

variable {α σ : Type*} [Fintype σ] [DecidableEq σ]

def dfa_state_preimage (M : DFA α σ) (S : Finset σ) (word : List α) : Finset σ :=
  Finset.univ.filter (fun q => M.evalFrom q word ∈ S)

@[simp] theorem mem_dfa_state_preimage (M : DFA α σ) (S : Finset σ) (word : List α) (q : σ) :
    q ∈ dfa_state_preimage M S word ↔ M.evalFrom q word ∈ S := by
  simp [dfa_state_preimage]

@[simp] theorem dfa_state_preimage_nil (M : DFA α σ) (S : Finset σ) :
    dfa_state_preimage M S [] = S := by
  ext q
  simp

theorem dfa_state_preimage_append (M : DFA α σ) (S : Finset σ) (first last : List α) :
    dfa_state_preimage M S (first ++ last) =
      dfa_state_preimage M (dfa_state_preimage M S last) first := by
  ext q
  simp [DFA.evalFrom_of_append]

theorem reverse_letter_preimages (M : DFA α σ) (S : Finset σ) (word : List α) :
    word.reverse.foldl (fun states letter => dfa_state_preimage M states [letter]) S =
      dfa_state_preimage M S word := by
  induction word generalizing S with
  | nil => simp
  | cons a word ih =>
    rw [List.reverse_cons, List.foldl_append, ih]
    change dfa_state_preimage M (dfa_state_preimage M S word) [a] =
      dfa_state_preimage M S ([a] ++ word)
    rw [dfa_state_preimage_append]

/-- Math Workspace anchor: h-d0dd881c572a8e8d (Taking preimages of a reset terminal recovers all states). -/
theorem synchronizing_terminal_full_preimage (M : DFA α σ) (word : List α)
    (sync : SynchronizingWord M word) : ∃ q : σ, dfa_state_preimage M {q} word = Finset.univ := by
  obtain ⟨q, image⟩ := Finset.card_eq_one.mp sync
  refine ⟨q, ?_⟩
  ext p
  simp only [mem_dfa_state_preimage, Finset.mem_univ, iff_true]
  have target : M.evalFrom p word ∈ dfa_state_image M Finset.univ word :=
    Finset.mem_image.mpr ⟨p, Finset.mem_univ _, rfl⟩
  rwa [image] at target

end FinitePreimage

variable {n : ℕ} [NeZero n]

/-- Math Workspace anchor: h-83b8ceefbba56323 (The reverse rotation moves the start back). -/
theorem cyclic_preimage_a_interval (start : Fin n) (k : ℕ) :
    dfa_state_preimage (cyclic_sync_dfa n) (cyclic_state_interval start k) [false] =
      cyclic_state_interval (start - 1) k := by
  ext q
  rw [mem_dfa_state_preimage, mem_cyclic_state_interval, mem_cyclic_state_interval]
  change (q + 1 - start).val < k ↔ (q - (start - 1)).val < k
  rw [show q + 1 - start = q - (start - 1) by abel]

theorem cyclic_preimage_b_last (S : Finset (Fin n)) :
    last_fin_state n ∈ dfa_state_preimage (cyclic_sync_dfa n) S [true] ↔ (0 : Fin n) ∈ S := by
  rw [mem_dfa_state_preimage]
  change (if (last_fin_state n).val = n - 1 then 0 else last_fin_state n) ∈ S ↔ _
  rw [if_pos (show (last_fin_state n).val = n - 1 from rfl)]

theorem cyclic_preimage_b_other (S : Finset (Fin n)) {q : Fin n} (other : q ≠ last_fin_state n) :
    q ∈ dfa_state_preimage (cyclic_sync_dfa n) S [true] ↔ q ∈ S := by
  rw [mem_dfa_state_preimage]
  change (if q.val = n - 1 then 0 else q) ∈ S ↔ _
  have different : q.val ≠ n - 1 := fun equation => other (Fin.ext equation)
  rw [if_neg different]

/-- Math Workspace anchor: h-83b8ceefbba56323 (A growing reverse collapse prepends the last state). -/
theorem cyclic_preimage_b_grows (two : 2 ≤ n) (start : Fin n) (k : ℕ)
    (zeroInside : (0 : Fin n) ∈ cyclic_state_interval start k)
    (lastOutside : last_fin_state n ∉ cyclic_state_interval start k) :
    start = 0 ∧
      dfa_state_preimage (cyclic_sync_dfa n) (cyclic_state_interval start k) [true] =
        cyclic_state_interval (last_fin_state n) (k + 1) := by
  have previous : (0 : Fin n) - 1 ∉ cyclic_state_interval start k := by
    rwa [zero_sub_one_last_fin_state two]
  have zeroStart := (cyclic_start_of_member_with_predecessor_outside start 0 k zeroInside previous).symm
  refine ⟨zeroStart, ?_⟩
  subst start
  have inserted : dfa_state_preimage (cyclic_sync_dfa n) (cyclic_state_interval (0 : Fin n) k) [true] =
      insert (last_fin_state n) (cyclic_state_interval (0 : Fin n) k) := by
    ext q
    by_cases last : q = last_fin_state n
    · subst q
      exact iff_of_true ((cyclic_preimage_b_last _).mpr zeroInside) (Finset.mem_insert_self _ _)
    · rw [cyclic_preimage_b_other _ last, Finset.mem_insert]
      simp [last]
  rw [inserted, ← zero_sub_one_last_fin_state two, cyclic_interval_insert_predecessor two]

/-- Math Workspace anchor: h-83b8ceefbba56323 (A shrinking reverse collapse removes the last state). -/
theorem cyclic_preimage_b_shrinks (two : 2 ≤ n) (start : Fin n) {k : ℕ}
    (lastInside : last_fin_state n ∈ cyclic_state_interval start k)
    (zeroOutside : (0 : Fin n) ∉ cyclic_state_interval start k) :
    dfa_state_preimage (cyclic_sync_dfa n) (cyclic_state_interval start k) [true] =
      cyclic_state_interval start (k - 1) := by
  have finalOutside : last_fin_state n + 1 ∉ cyclic_state_interval start k := by
    rwa [last_fin_state_add_one two]
  have finalOffset := cyclic_final_offset two start (last_fin_state n) k lastInside finalOutside
  have positive : 1 ≤ k := by
    have comparison := (mem_cyclic_state_interval start (last_fin_state n) k).mp lastInside
    omega
  have lastAt : last_fin_state n = start + Fin.ofNat n (k - 1) :=
    (cyclic_offset_eq_iff start _ _ (by omega)).mp finalOffset
  have added : insert (last_fin_state n) (cyclic_state_interval start (k - 1)) =
      cyclic_state_interval start k := by
    rw [lastAt, cyclic_interval_insert_final start _ (by omega), Nat.sub_add_cancel positive]
  ext q
  by_cases last : q = last_fin_state n
  · subst q
    rw [cyclic_preimage_b_last]
    have removed : last_fin_state n ∉ cyclic_state_interval start (k - 1) := by
      rw [mem_cyclic_state_interval, finalOffset]
      exact Nat.lt_irrefl _
    exact iff_of_false zeroOutside removed
  · rw [cyclic_preimage_b_other _ last, ← added, Finset.mem_insert]
    simp [last]

/-- Math Workspace anchor: h-83b8ceefbba56323 (Equal endpoint membership makes the reverse collapse unchanged). -/
theorem cyclic_preimage_b_unchanged (S : Finset (Fin n))
    (same : (0 : Fin n) ∈ S ↔ last_fin_state n ∈ S) :
    dfa_state_preimage (cyclic_sync_dfa n) S [true] = S := by
  ext q
  by_cases last : q = last_fin_state n
  · subst q
    rw [cyclic_preimage_b_last]
    exact same
  · exact cyclic_preimage_b_other _ last

end MathLibrary.MathematicalComputerScience
