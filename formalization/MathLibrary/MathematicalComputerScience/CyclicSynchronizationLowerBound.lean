import MathLibrary.MathematicalComputerScience.CyclicSynchronizationPreimages
import Mathlib.Tactic.Ring

/-!
# The cyclic reset lower bound

Once the reverse interval has at least two states, its start records the
remaining rotations before another increase. One rotation can advance this
quantity by at most one. Shrinkage preserves the start and loses progress,
while an increase resets the start to the last cyclic position.
-/

set_option autoImplicit false

namespace MathLibrary.MathematicalComputerScience

variable {n : ℕ} [NeZero n]

def cyclic_interval_progress (start : Fin n) (k : ℕ) : ℕ :=
  if k ≤ 1 then 0 else if k = n then (n - 1) ^ 2 else (k - 1) * n - start.val

omit [NeZero n] in
theorem cyclic_progress_full (two : 2 ≤ n) (start : Fin n) :
    cyclic_interval_progress start n = (n - 1) ^ 2 := by
  simp [cyclic_interval_progress, show ¬ n ≤ 1 by omega]

private theorem cyclic_progress_top_identity (two : 2 ≤ n) :
    (n - 1) ^ 2 = (n - 2) * n + 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  change (m + 1) ^ 2 = m * (m + 2) + 1
  ring

theorem cyclic_progress_rotate (two : 2 ≤ n) (start : Fin n) {k : ℕ} (proper : k < n) :
    cyclic_interval_progress (start - 1) k ≤ cyclic_interval_progress start k + 1 := by
  by_cases small : k ≤ 1
  · simp [cyclic_interval_progress, small]
  · simp only [cyclic_interval_progress, if_neg small, if_neg (Nat.ne_of_lt proper)]
    by_cases atZero : start = 0
    · subst start
      rw [zero_sub_one_last_fin_state two, Fin.val_zero]
      omega
    · rw [Fin.val_sub_one_of_ne_zero atZero]
      omega

private theorem cyclic_progress_zero_start {k : ℕ} (proper : k < n) :
    cyclic_interval_progress (0 : Fin n) k = (k - 1) * n := by
  by_cases small : k ≤ 1
  · simp [cyclic_interval_progress, small, Nat.sub_eq_zero_of_le small]
  · simp [cyclic_interval_progress, small, Nat.ne_of_lt proper]

theorem cyclic_progress_grows (two : 2 ≤ n) {k : ℕ} (nonempty : 1 ≤ k) (proper : k < n) :
    cyclic_interval_progress (last_fin_state n) (k + 1) =
      cyclic_interval_progress (0 : Fin n) k + 1 := by
  rw [cyclic_progress_zero_start proper]
  by_cases fills : k + 1 = n
  · rw [fills, cyclic_progress_full two, cyclic_progress_top_identity two, show k - 1 = n - 2 by omega]
  · have newSize : ¬ k + 1 ≤ 1 := by omega
    rw [cyclic_interval_progress, if_neg newSize, if_neg fills]
    change k * n - (n - 1) = (k - 1) * n + 1
    have grew : k * n = (k - 1) * n + n := by
      calc
        _ = (k - 1 + 1) * n := by rw [Nat.sub_add_cancel nonempty]
        _ = _ := by rw [Nat.add_mul, Nat.one_mul]
    omega

omit [NeZero n] in
theorem cyclic_progress_shrinks (start : Fin n) {k : ℕ} (proper : k < n) :
    cyclic_interval_progress start (k - 1) ≤ cyclic_interval_progress start k := by
  by_cases small : k - 1 ≤ 1
  · simp [cyclic_interval_progress, small]
  · have oldNotSmall : ¬ k ≤ 1 := by omega
    have earlierProper : k - 1 < n := (Nat.sub_le _ _).trans_lt proper
    simp only [cyclic_interval_progress, if_neg small, if_neg oldNotSmall,
      if_neg (Nat.ne_of_lt proper), if_neg (Nat.ne_of_lt earlierProper)]
    exact Nat.sub_le_sub_right (Nat.mul_le_mul_right n (Nat.sub_le _ _)) _

theorem cyclic_preimage_interval_progress (two : 2 ≤ n) (start : Fin n) (a : Bool)
    {k : ℕ} (bounded : k ≤ n) :
    ∃ after : Fin n, ∃ l ≤ n,
      dfa_state_preimage (cyclic_sync_dfa n) (cyclic_state_interval start k) [a] =
        cyclic_state_interval after l ∧
      cyclic_interval_progress after l ≤ cyclic_interval_progress start k + 1 := by
  rcases eq_or_lt_of_le bounded with full | proper
  · subst k
    refine ⟨start, n, le_rfl, ?_, Nat.le_succ _⟩
    ext q
    simp
  by_cases empty : k = 0
  · subst k
    refine ⟨start, 0, Nat.zero_le _, ?_, Nat.le_succ _⟩
    ext q
    simp
  cases a with
  | false =>
    exact ⟨start - 1, k, bounded, cyclic_preimage_a_interval start k,
      cyclic_progress_rotate two start proper⟩
  | true =>
    by_cases zero : (0 : Fin n) ∈ cyclic_state_interval start k
    · by_cases last : last_fin_state n ∈ cyclic_state_interval start k
      · exact ⟨start, k, bounded, cyclic_preimage_b_unchanged _ (iff_of_true zero last), Nat.le_succ _⟩
      · obtain ⟨origin, grows⟩ := cyclic_preimage_b_grows two start k zero last
        refine ⟨last_fin_state n, k + 1, proper, grows, ?_⟩
        rw [origin, cyclic_progress_grows two (by omega) proper]
    · by_cases last : last_fin_state n ∈ cyclic_state_interval start k
      · exact ⟨start, k - 1, (Nat.sub_le _ _).trans bounded,
          cyclic_preimage_b_shrinks two start last zero,
          (cyclic_progress_shrinks start proper).trans (Nat.le_succ _)⟩
      · exact ⟨start, k, bounded, cyclic_preimage_b_unchanged _ (iff_of_false zero last), Nat.le_succ _⟩

theorem cyclic_reverse_run_progress (two : 2 ≤ n) (letters : List Bool)
    (start : Fin n) {k : ℕ} (bounded : k ≤ n) :
    ∃ endPoint : Fin n, ∃ l ≤ n,
      letters.foldl (fun states letter => dfa_state_preimage (cyclic_sync_dfa n) states [letter])
          (cyclic_state_interval start k) = cyclic_state_interval endPoint l ∧
      cyclic_interval_progress endPoint l ≤ cyclic_interval_progress start k + letters.length := by
  induction letters generalizing start k with
  | nil => exact ⟨start, k, bounded, rfl, by simp⟩
  | cons a letters ih =>
    obtain ⟨next, size, sizeBound, update, step⟩ := cyclic_preimage_interval_progress two start a bounded
    obtain ⟨endPoint, l, finalBound, final, length⟩ := ih next sizeBound
    refine ⟨endPoint, l, finalBound, ?_, ?_⟩
    · rw [List.foldl_cons, update]
      exact final
    · simp only [List.length_cons]
      omega

/-- Math Workspace anchor: h-4b2ec0e65723ce88 (The reverse interval progress bounds every reset word from below). -/
theorem cyclic_synchronizing_squared_lower (two : 2 ≤ n) (word : List Bool)
    (sync : SynchronizingWord (cyclic_sync_dfa n) word) :
    (n - 1) ^ 2 ≤ word.length := by
  obtain ⟨terminal, full⟩ := synchronizing_terminal_full_preimage (cyclic_sync_dfa n) word sync
  obtain ⟨final, size, bounded, actual, progress⟩ :=
    cyclic_reverse_run_progress two word.reverse terminal (by omega : 1 ≤ n)
  rw [cyclic_state_interval_one, reverse_letter_preimages, full] at actual
  have sizeFull : size = n := by
    rw [← cyclic_state_interval_card final size bounded, ← actual, Finset.card_univ, Fintype.card_fin]
  rw [sizeFull, cyclic_progress_full two, List.length_reverse] at progress
  simpa [cyclic_interval_progress] using progress

end MathLibrary.MathematicalComputerScience
