import MathLibrary.MathematicalComputerScience.SynchronizingCompression
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

/-!
# Summing the successive compression bounds

The image size decreases strictly at every chosen step; the range sum
therefore pays for each possible size at most once. Pascal's identity
evaluates the relevant sum of binomial coefficients.
-/

set_option autoImplicit false

namespace MathLibrary.MathematicalComputerScience

open scoped BigOperators

def compression_length_budget (states size : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (size - 1), (states.choose 2 - (i + 2).choose 2 + 1)

theorem compression_length_budget_mono (states : ℕ) {k l : ℕ} (order : k ≤ l) :
    compression_length_budget states k ≤ compression_length_budget states l :=
  Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.sub_le_sub_right order 1))

theorem compression_length_budget_step (states k : ℕ) (positive : 2 ≤ k) :
    compression_length_budget states k =
      compression_length_budget states (k - 1) + (states.choose 2 - k.choose 2 + 1) := by
  have count : k - 1 = (k - 1 - 1) + 1 := by omega
  unfold compression_length_budget
  conv_lhs => rw [count, Finset.sum_range_succ, show k - 1 - 1 + 2 = k by omega]

theorem synchronizes_on_with_budget {α σ : Type*} [DecidableEq σ] [Fintype σ]
    (M : DFA α σ) (sync : ∃ word, SynchronizingWord M word) (S : Finset σ) (nonempty : S.Nonempty) :
    ∃ word : List α, SynchronizesOn M S word ∧ word.length ≤ compression_length_budget (Fintype.card σ) S.card := by
  induction size : S.card using Nat.strong_induction_on generalizing S with
  | h k ih =>
    by_cases one : S.card = 1
    · exact ⟨[], by simpa [SynchronizesOn] using one, Nat.zero_le _⟩
    · have positive := Finset.card_pos.mpr nonempty
      have atLeastTwo : 2 ≤ S.card := by omega
      obtain ⟨first, smaller, firstBound⟩ := rank_dependent_compression M atLeastTwo sync
      obtain ⟨last, lastSync, lastBound⟩ :=
        ih (dfa_state_image M S first).card (by omega) _
          (dfa_state_image_nonempty M nonempty first) rfl
      have reduces : (dfa_state_image M S first).card ≤ S.card - 1 := by omega
      have lastSmaller := lastBound.trans (compression_length_budget_mono (Fintype.card σ) reduces)
      refine ⟨first ++ last, by simpa only [SynchronizesOn, dfa_state_image_append] using lastSync, ?_⟩
      rw [List.length_append, ← size, compression_length_budget_step _ _ atLeastTwo]
      omega

theorem synchronizing_word_cubic_sum {α σ : Type*} [DecidableEq σ] [Fintype σ]
    (M : DFA α σ) (sync : ∃ word, SynchronizingWord M word) :
    ∃ word, SynchronizingWord M word ∧
      word.length ≤ compression_length_budget (Fintype.card σ) (Fintype.card σ) := by
  obtain ⟨word, collapses, bound⟩ := synchronizes_on_with_budget M sync Finset.univ ⟨M.start, Finset.mem_univ _⟩
  exact ⟨word, collapses, by simpa only [Finset.card_univ] using bound⟩

theorem sum_consecutive_pair_counts (n : ℕ) :
    (∑ i ∈ Finset.range n, (i + 2).choose 2) = (n + 2).choose 3 := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    rw [Nat.choose_succ_succ (n + 2) 2, Nat.add_comm]

private theorem compression_budget_binomial (n : ℕ) (positive : 0 < n) :
    compression_length_budget n n = (n - 1) * (n.choose 2 + 1) - (n + 1).choose 3 := by
  have smaller (i : ℕ) (inside : i ∈ Finset.range (n - 1)) : (i + 2).choose 2 ≤ n.choose 2 := by
    have range := Finset.mem_range.mp inside
    exact Nat.choose_le_choose 2 (by omega)
  unfold compression_length_budget
  calc
    _ = ∑ i ∈ Finset.range (n - 1), (n.choose 2 + 1 - (i + 2).choose 2) := by
      apply Finset.sum_congr rfl
      intro i inside
      have enough := smaller i inside
      omega
    _ = _ := by
      rw [Finset.sum_tsub_distrib _ (fun i inside => (smaller i inside).trans (Nat.le_succ _)),
        sum_consecutive_pair_counts]
      simp [show n - 1 + 2 = n + 1 by omega]

theorem compression_length_budget_cubic (n : ℕ) (positive : 0 < n) :
    compression_length_budget n n = (n - 1) * (n ^ 2 - 2 * n + 3) / 3 := by
  cases n with
  | zero => omega
  | succ n =>
    cases n with
    | zero => decide
    | succ m =>
      change compression_length_budget (m + 2) (m + 2) = (m + 1) * ((m + 2) ^ 2 - 2 * (m + 2) + 3) / 3
      have chooseTwo : 2 * (m + 2).choose 2 = (m + 2) * (m + 1) := by
        have formula := (Nat.descFactorial_eq_factorial_mul_choose (m + 2) 2).symm
        norm_num [Nat.descFactorial_succ, Nat.mul_comm] at formula ⊢
        exact formula
      have chooseThree : 6 * (m + 3).choose 3 = (m + 3) * (m + 2) * (m + 1) := by
        have formula := (Nat.descFactorial_eq_factorial_mul_choose (m + 3) 3).symm
        norm_num [Nat.descFactorial_succ] at formula
        change 6 * (m + 3).choose 3 = _ at formula
        rw [formula, show m + 3 - 2 = m + 1 by omega]
        ring
      have squared : (m + 2) ^ 2 - 2 * (m + 2) = (m + 2) * m := by
        have expand : (m + 2) ^ 2 = (m + 2) * m + 2 * (m + 2) := by ring
        omega
      have scaled : 6 * compression_length_budget (m + 2) (m + 2) =
          2 * ((m + 1) * ((m + 2) * m + 3)) := by
        rw [compression_budget_binomial _ (by omega), Nat.mul_sub]
        change 6 * ((m + 1) * ((m + 2).choose 2 + 1)) - 6 * (m + 3).choose 3 = _
        have expand :
            6 * ((m + 1) * ((m + 2).choose 2 + 1)) =
              (m + 1) * (3 * (2 * (m + 2).choose 2) + 6) := by ring
        rw [expand, chooseTwo, chooseThree]
        have strip : (m + 1) * (3 * ((m + 2) * (m + 1)) + 6) =
            2 * ((m + 1) * ((m + 2) * m + 3)) + (m + 3) * (m + 2) * (m + 1) := by ring
        rw [strip, Nat.add_sub_cancel]
      rw [squared]
      omega

/-- Math Workspace anchor: h-e2b8ee65d0eba391 (The cubic length bound from successive compression). -/
theorem synchronizing_word_cubic_bound {α σ : Type*} [DecidableEq σ] [Fintype σ]
    (M : DFA α σ) (sync : ∃ word, SynchronizingWord M word) :
    let n := Fintype.card σ
    ∃ word, SynchronizingWord M word ∧ word.length ≤ (n - 1) * (n ^ 2 - 2 * n + 3) / 3 := by
  letI : Nonempty σ := ⟨M.start⟩
  obtain ⟨word, merges, bound⟩ := synchronizing_word_cubic_sum M sync
  rw [compression_length_budget_cubic _ Fintype.card_pos] at bound
  exact ⟨word, merges, bound⟩

end MathLibrary.MathematicalComputerScience
