import MathLibrary.Analysis.TakagiExamples.TakagiFunction

namespace MathLibrary.Analysis

open Filter
open scoped Topology

/-- The positive step `2⁻ⁿ` for taking symmetric dyadic samples. -/
noncomputable def takagiDyadicStep (n : ℕ) : ℝ := (1 / 2 : ℝ)^n

theorem takagiDyadicStep_pos (n : ℕ) : 0 < takagiDyadicStep n := by
  unfold takagiDyadicStep
  positivity

theorem tendsto_takagiDyadicStep_zero : Tendsto takagiDyadicStep atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

private theorem takagiDyadicStep_succ (n : ℕ) :
    takagiDyadicStep (n + 1) = takagiDyadicStep n * (1 / 2) := pow_succ _ _

private theorem takagiDyadicStep_succ_le_half (n : ℕ) : takagiDyadicStep (n + 1) ≤ 1 / 2 := by
  rw [takagiDyadicStep_succ]
  exact mul_le_of_le_one_left (by norm_num) (pow_le_one₀ (by norm_num) (by norm_num))

theorem takagi_dyadicStep (n : ℕ) : takagi (takagiDyadicStep n) = (n : ℝ) * takagiDyadicStep n := by
  induction n with
  | zero =>
    have hOne : takagi 1 = 0 := by simpa only [Int.cast_one] using takagi_intCast 1
    simp [takagiDyadicStep, hOne]
  | succ n ih =>
    have hTwo : 2 * takagiDyadicStep (n + 1) = takagiDyadicStep n := by
      rw [takagiDyadicStep_succ]
      ring
    rw [takagi_eq_wave_add_half_takagi_two_mul (takagiDyadicStep (n + 1)),
      takagiWave_eq_self (takagiDyadicStep_pos _).le (takagiDyadicStep_succ_le_half n), hTwo, ih,
      Nat.cast_succ, takagiDyadicStep_succ]
    ring

/-- Reflecting about the centre of the unit interval preserves Takagi values. -/
theorem takagi_half_symm (h : ℝ) : takagi (1 / 2 + h) = takagi (1 / 2 - h) := by
  rw [show (1 / 2 : ℝ) + h = -(1 / 2 - h) + ((1 : ℤ) : ℝ) by norm_num; ring,
    takagi_add_intCast, takagi_neg]

theorem takagi_one_half : takagi (1 / 2) = 1 / 2 := by
  simpa [takagiDyadicStep] using takagi_dyadicStep 1

/-- Exact increment on the left of `1/2`, with both endpoints included when `n=1`.

Math Workspace anchor: h-766672635ef2713c
-/
theorem takagi_half_left_increment {n : ℕ} (hn : 1 ≤ n) :
    takagi (1 / 2 - takagiDyadicStep n) - takagi (1 / 2) = ((n : ℝ) - 2) * takagiDyadicStep n := by
  cases n with
  | zero => omega
  | succ n =>
    have hNonneg : 0 ≤ 1 / 2 - takagiDyadicStep (n + 1) :=
      sub_nonneg.mpr (takagiDyadicStep_succ_le_half n)
    have hLe : 1 / 2 - takagiDyadicStep (n + 1) ≤ 1 / 2 :=
      sub_le_self _ (takagiDyadicStep_pos _).le
    have hArg : 2 * (1 / 2 - takagiDyadicStep (n + 1)) = -takagiDyadicStep n + ((1 : ℤ) : ℝ) := by
      rw [takagiDyadicStep_succ, Int.cast_one]
      ring
    rw [takagi_eq_wave_add_half_takagi_two_mul (1 / 2 - takagiDyadicStep (n + 1)),
      takagiWave_eq_self hNonneg hLe, hArg, takagi_add_intCast, takagi_neg, takagi_dyadicStep,
      takagi_one_half, Nat.cast_succ, takagiDyadicStep_succ]
    ring

/-- Exact increment on the right of `1/2`.

Math Workspace anchor: h-766672635ef2713c
-/
theorem takagi_half_right_increment {n : ℕ} (hn : 1 ≤ n) :
    takagi (1 / 2 + takagiDyadicStep n) - takagi (1 / 2) = ((n : ℝ) - 2) * takagiDyadicStep n := by
  rw [takagi_half_symm]
  exact takagi_half_left_increment hn

/-- Exact right quotient n−2 for n≥1.

Math Workspace anchor: h-766672635ef2713c
-/
theorem takagi_half_right_difference_quotient {n : ℕ} (hn : 1 ≤ n) :
    (takagi (1 / 2 + takagiDyadicStep n) - takagi (1 / 2)) / takagiDyadicStep n = (n : ℝ) - 2 := by
  rw [takagi_half_right_increment hn]
  exact mul_div_cancel_right₀ _ (takagiDyadicStep_pos n).ne'

/-- Exact left quotient −(n−2) for n≥1.

Math Workspace anchor: h-766672635ef2713c
-/
theorem takagi_half_left_difference_quotient {n : ℕ} (hn : 1 ≤ n) :
    (takagi (1 / 2 - takagiDyadicStep n) - takagi (1 / 2)) / (-takagiDyadicStep n) = -((n : ℝ) - 2) := by
  rw [takagi_half_left_increment hn, div_neg, mul_div_cancel_right₀ _ (takagiDyadicStep_pos n).ne']

/-- The ordinary left difference quotients diverge to negative infinity along the dyadic steps.

Math Workspace anchor: h-766672635ef2713c
-/
theorem tendsto_takagi_half_left_difference_quotient :
    Tendsto (fun n : ℕ => (takagi (1 / 2 - takagiDyadicStep n) - takagi (1 / 2)) / (-takagiDyadicStep n))
      atTop atBot := by
  have hCast : Tendsto (fun n : ℕ => (n : ℝ) - 2) atTop atTop := by
    simpa only [sub_eq_add_neg] using
      (tendsto_atTop_add_const_right atTop (-2 : ℝ) (tendsto_natCast_atTop_atTop (R := ℝ)))
  have hNeg : Tendsto (fun n : ℕ => -((n : ℝ) - 2)) atTop atBot := tendsto_neg_atTop_atBot.comp hCast
  apply hNeg.congr'
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  exact (takagi_half_left_difference_quotient hn).symm

/-- The ordinary right difference quotients diverge to positive infinity along the dyadic steps.

Math Workspace anchor: h-766672635ef2713c
-/
theorem tendsto_takagi_half_right_difference_quotient :
    Tendsto (fun n : ℕ => (takagi (1 / 2 + takagiDyadicStep n) - takagi (1 / 2)) / takagiDyadicStep n)
      atTop atTop := by
  have hCast : Tendsto (fun n : ℕ => (n : ℝ) - 2) atTop atTop := by
    simpa only [sub_eq_add_neg] using
      (tendsto_atTop_add_const_right atTop (-2 : ℝ) (tendsto_natCast_atTop_atTop (R := ℝ)))
  apply hCast.congr'
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  exact (takagi_half_right_difference_quotient hn).symm

end MathLibrary.Analysis
