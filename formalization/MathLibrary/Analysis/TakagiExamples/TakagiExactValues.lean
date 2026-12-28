import MathLibrary.Analysis.TakagiExamples.TakagiFunction

namespace MathLibrary.Analysis

private theorem takagiWave_one_quarter : takagiWave (1 / 4) = 1 / 4 :=
  takagiWave_eq_self (by norm_num) (by norm_num)

private theorem takagiWave_one_half : takagiWave (1 / 2) = 1 / 2 :=
  takagiWave_eq_self (by norm_num) (by norm_num)

private theorem takagiWave_one_fifth : takagiWave (1 / 5) = 1 / 5 :=
  takagiWave_eq_self (by norm_num) (by norm_num)

private theorem takagiWave_two_fifths : takagiWave (2 / 5) = 2 / 5 :=
  takagiWave_eq_self (by norm_num) (by norm_num)

/-- T(1/4)=1/2.

Math Workspace anchor: h-07d8762b55db181e
-/
theorem takagi_one_quarter : takagi (1 / 4) = 1 / 2 := by
  have h := takagi_eq_sum_range_of_dyadic 1 2
  norm_num [Finset.sum_range_succ, takagiTerm] at h
  rw [takagiWave_one_quarter, takagiWave_one_half] at h
  linarith only [h]

/-- T(3/8)=5/8.

Math Workspace anchor: h-07d8762b55db181e
-/
theorem takagi_three_eighths : takagi (3 / 8) = 5 / 8 := by
  have hw₀ : takagiWave (3 / 8) = 3 / 8 := takagiWave_eq_self (by norm_num) (by norm_num)
  have hw₁ : takagiWave (3 / 4) = 1 / 4 := by
    rw [show (3 / 4 : ℝ) = -(1 / 4) + ((1 : ℤ) : ℝ) by norm_num,
      takagiWave_add_intCast, takagiWave_neg, takagiWave_one_quarter]
  have hw₂ : takagiWave (3 / 2) = 1 / 2 := by
    rw [show (3 / 2 : ℝ) = (1 / 2) + ((1 : ℤ) : ℝ) by norm_num,
      takagiWave_add_intCast, takagiWave_one_half]
  have h := takagi_eq_sum_range_of_dyadic 3 3
  norm_num [Finset.sum_range_succ, takagiTerm] at h
  rw [hw₀, hw₁, hw₂] at h
  linarith only [h]

/-- Multiplication by four changes the rescaled argument at `1/5` to its negative mod `ℤ`.

Math Workspace anchor: h-07d8762b55db181e
-/
theorem takagiWave_one_fifth_two_period (j : ℕ) :
    takagiWave ((2 : ℝ)^(j + 2) * (1 / 5)) = takagiWave ((2 : ℝ)^j * (1 / 5)) := by
  have h : (2 : ℝ)^(j + 2) * (1 / 5) = -((2 : ℝ)^j * (1 / 5)) + ((2 ^ j : ℤ) : ℝ) := by
    push_cast
    rw [pow_add]
    ring
  rw [h, takagiWave_add_intCast, takagiWave_neg]

/-- The successive lattice distances alternate between `1/5` and `2/5`.

Math Workspace anchor: h-07d8762b55db181e
-/
theorem takagiWave_one_fifth_even_odd (k : ℕ) :
    takagiWave ((2 : ℝ)^(2 * k) * (1 / 5)) = 1 / 5 ∧
      takagiWave ((2 : ℝ)^(2 * k + 1) * (1 / 5)) = 2 / 5 := by
  induction k with
  | zero => norm_num [takagiWave_one_fifth, takagiWave_two_fifths]
  | succ k ih =>
    rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega,
      show 2 * (k + 1) = 2 * k + 2 by omega,
      takagiWave_one_fifth_two_period, takagiWave_one_fifth_two_period]
    exact ih

/-- The true summands never vanish at 1/5.

Math Workspace anchor: h-07d8762b55db181e
-/
theorem takagiTerm_one_fifth_pos (j : ℕ) : 0 < takagiTerm j (1 / 5) := by
  have h : 0 < takagiWave ((2 : ℝ)^j * (1 / 5)) := by
    have hEither : j = 2 * (j / 2) ∨ j = 2 * (j / 2) + 1 := by omega
    obtain ⟨hEven, hOdd⟩ := takagiWave_one_fifth_even_odd (j / 2)
    rcases hEither with he | ho
    · rw [← he] at hEven
      rw [hEven]
      norm_num
    · rw [← ho] at hOdd
      rw [hOdd]
      norm_num
  exact mul_pos (by positivity) h

/-- 1/5 is not any k/2^n, with k an integer and n natural.

Math Workspace anchor: h-07d8762b55db181e
-/
theorem takagi_one_fifth_ne_dyadic (k : ℤ) (n : ℕ) :
    (1 / 5 : ℝ) ≠ (k : ℝ) / (2 : ℝ)^n := by
  intro h
  have hPos := takagiTerm_one_fifth_pos n
  rw [h, takagiTerm_eq_zero_of_dyadic k le_rfl] at hPos
  exact (lt_irrefl 0) hPos

/-- T(1/5)=8/15 via the exact recurrence of the summands.

Math Workspace anchor: h-07d8762b55db181e
-/
theorem takagi_one_fifth : takagi (1 / 5) = 8 / 15 := by
  have h₀ : takagiTerm 0 (1 / 5) = 1 / 5 := by norm_num [takagiTerm, takagiWave_one_fifth]
  have h₁ : takagiTerm 1 (1 / 5) = 1 / 5 := by norm_num [takagiTerm, takagiWave_two_fifths]
  have hShift (j : ℕ) : takagiTerm (j + 2) (1 / 5) = (1 / 4 : ℝ) * takagiTerm j (1 / 5) := by
    unfold takagiTerm
    rw [takagiWave_one_fifth_two_period, pow_add]
    ring
  have hSum := (summable_takagiTerm (1 / 5)).sum_add_tsum_nat_add 2
  simp_rw [hShift] at hSum
  rw [(summable_takagiTerm (1 / 5)).tsum_mul_left] at hSum
  change ((∑ j ∈ Finset.range 2, takagiTerm j (1 / 5)) + 1 / 4 * takagi (1 / 5) = takagi (1 / 5)) at hSum
  norm_num [Finset.sum_range_succ, h₀, h₁] at hSum
  linarith only [hSum]

end MathLibrary.Analysis
