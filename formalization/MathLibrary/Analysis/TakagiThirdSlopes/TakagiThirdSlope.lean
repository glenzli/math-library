import MathLibrary.Analysis.TakagiThirdSlopes.TakagiDyadicSlopes

namespace MathLibrary.Analysis

open Set Filter
open scoped Topology

/-- The alternating remainders of the powers of two modulo three. -/
theorem takagi_pow_two_mod_three (n : ℕ) : (2 : ℕ)^n % 3 = if n % 2 = 0 then 1 else 2 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [pow_succ, Nat.mul_mod, ih]
    by_cases hn : n % 2 = 0
    · have hs : (n + 1) % 2 ≠ 0 := by omega
      simp [hn, hs]
    · have hs : (n + 1) % 2 = 0 := by omega
      simp [hn, hs]

/-- The fractional parts alternate between one third and two thirds.

Math Workspace anchor: h-d18f7a1c66190cd0
-/
theorem takagi_third_scaled_fract (n : ℕ) :
    Int.fract ((2 : ℝ)^n / 3) = if n % 2 = 0 then 1 / 3 else 2 / 3 := by
  have h := Int.fract_div_natCast_eq_div_natCast_mod (k := ℝ) (m := 2 ^ n) (n := 3)
  rw [takagi_pow_two_mod_three] at h
  by_cases hn : n % 2 = 0 <;> simpa [hn] using h

/-- The index of the open level-`n` dyadic cell containing `1/3`. -/
def takagiThirdCellIndex (n : ℕ) : ℕ := 2 ^ n / 3

private theorem takagiThirdCellIndex_decompose (n : ℕ) :
    3 * takagiThirdCellIndex n + (if n % 2 = 0 then 1 else 2) = 2 ^ n := by
  rw [takagiThirdCellIndex, add_comm, ← takagi_pow_two_mod_three]
  exact Nat.mod_add_div _ _

theorem takagiThirdCellIndex_lt (n : ℕ) : takagiThirdCellIndex n < 2 ^ n := by
  have h := takagiThirdCellIndex_decompose n
  by_cases hn : n % 2 = 0 <;> simp [hn] at h <;> omega

/-- The actual open grid cell contains one third.

Math Workspace anchor: h-d18f7a1c66190cd0
-/
theorem one_third_mem_takagiThirdCell (n : ℕ) :
    (1 / 3 : ℝ) ∈ Ioo (dyadicNode n (takagiThirdCellIndex n)) (dyadicNode n (takagiThirdCellIndex n + 1)) := by
  have h := takagiThirdCellIndex_decompose n
  have hLo : 3 * takagiThirdCellIndex n < 2 ^ n := by
    by_cases hn : n % 2 = 0 <;> simp [hn] at h <;> omega
  have hHi : 2 ^ n < 3 * (takagiThirdCellIndex n + 1) := by
    by_cases hn : n % 2 = 0 <;> simp [hn] at h <;> omega
  have hLoR : (3 : ℝ) * (takagiThirdCellIndex n : ℝ) < 2 ^ n := by exact_mod_cast hLo
  have hHiR : (2 : ℝ)^n < 3 * ((takagiThirdCellIndex n : ℝ) + 1) := by exact_mod_cast hHi
  have hPow : 0 < (2 : ℝ)^n := by positivity
  constructor
  · rw [dyadicNode, div_lt_iff₀ hPow]
    linarith
  · rw [dyadicNode, lt_div_iff₀ hPow, Nat.cast_succ]
    linarith

theorem takagiThirdCellIndex_succ (n : ℕ) : takagiThirdCellIndex (n + 1) =
    if n % 2 = 0 then 2 * takagiThirdCellIndex n else 2 * takagiThirdCellIndex n + 1 := by
  have h := takagiThirdCellIndex_decompose n
  have hNext := takagiThirdCellIndex_decompose (n + 1)
  rw [pow_succ] at hNext
  by_cases hn : n % 2 = 0
  · have hs : (n + 1) % 2 ≠ 0 := by omega
    simp [hn, hs] at h hNext ⊢
    omega
  · have hs : (n + 1) % 2 = 0 := by omega
    simp [hn, hs] at h hNext ⊢
    omega

/-- The actual interpolant slopes around `1/3` are alternately zero and one.

Math Workspace anchor: h-d18f7a1c66190cd0
-/
theorem takagiDyadicSlope_third (n : ℕ) :
    takagiDyadicSlope n (takagiThirdCellIndex n) = if n % 2 = 0 then 0 else 1 := by
  induction n with
  | zero =>
    have hOne : takagi (1 : ℝ) = 0 := by simpa only [Int.cast_one] using takagi_intCast 1
    norm_num [takagiDyadicSlope, takagiThirdCellIndex, dyadicNode, hOne]
  | succ n ih =>
    have ⟨hLeft, hRight⟩ := takagiDyadicSlope_succ_even_odd (takagiThirdCellIndex_lt n)
    by_cases hn : n % 2 = 0
    · have hs : (n + 1) % 2 ≠ 0 := by omega
      rw [takagiThirdCellIndex_succ, if_pos hn, hLeft, ih, if_pos hn, if_neg hs, zero_add]
    · have hs : (n + 1) % 2 = 0 := by omega
      rw [takagiThirdCellIndex_succ, if_neg hn, hRight, ih, if_neg hn, if_pos hs, sub_self]

/-- These are the ordinary interpolant derivatives at one third.

Math Workspace anchor: h-d18f7a1c66190cd0
-/
theorem hasDerivAt_takagi_interpolant_third (n : ℕ) :
    HasDerivAt (dyadicLinearInterp takagi n) (if n % 2 = 0 then 0 else 1) (1 / 3) := by
  rw [← takagiDyadicSlope_third n]
  exact hasDerivAt_dyadicLinearInterp_takagi (takagiThirdCellIndex_lt n) (one_third_mem_takagiThirdCell n)

end MathLibrary.Analysis
