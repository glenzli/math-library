import MathLibrary.Analysis.Gevrey.GevreyFlatDecayGeneral
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.Floor.Semiring

namespace MathLibrary.Analysis

open Set
open scoped ContDiff ENat

/-- The Gevrey-2 derivative bound gives a sharp factorial remainder estimate
at every positive order for a function flat at the left endpoint. -/
theorem gevrey_two_flat_taylor_bound {g : ℝ → ℝ} {ρ A C x : ℝ}
    (hSmooth : ContDiffOn ℝ ∞ g (Icc 0 ρ))
    (hFlat : ∀ n : ℕ, iteratedDerivWithin n g (Icc 0 ρ) 0 = 0)
    (hGevrey : ∀ (n : ℕ) (y : ℝ), y ∈ Icc 0 ρ →
      |iteratedDerivWithin n g (Icc 0 ρ) y| ≤ C * A ^ n * (n.factorial : ℝ) ^ 2)
    (hx : 0 < x) (hxρ : x ≤ ρ) {n : ℕ} (hn : 0 < n) :
    |g x| ≤ C * (A * x) ^ n * (n.factorial : ℝ) := by
  have hBound : ∀ (n : ℕ) (y : ℝ), y ∈ Icc 0 ρ →
      |iteratedDerivWithin n g (Icc 0 ρ) y| ≤ C * A ^ n * (n.factorial : ℝ) ^ (2 : ℝ) := by
    intro k y hy
    simpa only [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      using hGevrey k y hy
  have hResult := gevrey_flat_taylor_bound hSmooth hFlat hBound hx hxρ hn
  simpa only [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one] using hResult

/-- The Taylor order `⌊(2*A*x)⁻¹⌋` yields Gevrey-2 flat decay with the
explicit constant `log 2 / (4*A)` for all `0 < x ≤ min ρ (4*A)⁻¹`.

Math Workspace anchor: h-f37ff32fb56ee1d4
-/
theorem gevrey_two_flat_decay {g : ℝ → ℝ} {ρ A C x : ℝ} (hA : 0 < A)
    (hSmooth : ContDiffOn ℝ ∞ g (Icc 0 ρ))
    (hFlat : ∀ n : ℕ, iteratedDerivWithin n g (Icc 0 ρ) 0 = 0)
    (hGevrey : ∀ (n : ℕ) (y : ℝ), y ∈ Icc 0 ρ →
      |iteratedDerivWithin n g (Icc 0 ρ) y| ≤ C * A ^ n * (n.factorial : ℝ) ^ 2)
    (hx : 0 < x) (hxSmall : x ≤ min ρ (4 * A)⁻¹) :
    |g x| ≤ C * Real.exp (-(Real.log 2) / (4 * A * x)) := by
  have hxρ : x ≤ ρ := hxSmall.trans (min_le_left _ _)
  have hC : 0 ≤ C := (abs_nonneg _).trans (by
    simpa only [pow_zero, Nat.factorial_zero, Nat.cast_one, one_pow, mul_one] using
      hGevrey 0 0 ⟨le_rfl, hx.le.trans hxρ⟩)
  have hAx : 0 < A * x := mul_pos hA hx
  have hScaled : 4 * A * x ≤ 1 := by
    calc
      4 * A * x ≤ 4 * A * (4 * A)⁻¹ :=
        mul_le_mul_of_nonneg_left (hxSmall.trans (min_le_right _ _)) (by positivity)
      _ = 1 := mul_inv_cancel₀ (by positivity)
  let y : ℝ := (2 * A * x)⁻¹
  let n : ℕ := ⌊y⌋₊
  have hY : 2 ≤ y := by
    change (2 : ℝ) ≤ (2 * A * x)⁻¹
    rw [← one_div]
    exact (le_div_iff₀ (by positivity)).mpr (by nlinarith only [hScaled])
  have hUpper : (n : ℝ) ≤ y := Nat.floor_le ((by norm_num : (0 : ℝ) ≤ 2).trans hY)
  have hFloorLower : y / 2 ≤ (n : ℝ) := by
    have hSucc : y < (n : ℝ) + 1 := Nat.lt_floor_add_one y
    linarith only [hY, hSucc]
  have hn : 0 < n := Nat.cast_pos.mp (lt_of_lt_of_le (by linarith only [hY]) hFloorLower)
  have hLower : (4 * A * x)⁻¹ ≤ (n : ℝ) := by
    calc
      (4 * A * x)⁻¹ = y / 2 := by
        dsimp only [y]
        field_simp [hA.ne', hx.ne']
        ring
      _ ≤ _ := hFloorLower
  have hRatio : A * x * n ≤ 1 / 2 := by
    calc
      A * x * n ≤ A * x * y := mul_le_mul_of_nonneg_left hUpper hAx.le
      _ = _ := by
        dsimp only [y]
        field_simp [hA.ne', hx.ne']
  have hFact : (n.factorial : ℝ) ≤ (n : ℝ) ^ n := by exact_mod_cast Nat.factorial_le_pow n
  have hExp : (1 / 2 : ℝ) ^ n ≤ Real.exp (-(Real.log 2) / (4 * A * x)) := by
    calc
      (1 / 2 : ℝ) ^ n = Real.exp ((n : ℝ) * -Real.log 2) := by
        rw [Real.exp_nat_mul, Real.exp_neg, Real.exp_log (by norm_num), one_div]
      _ ≤ _ := by
        apply Real.exp_le_exp.mpr
        rw [mul_comm (n : ℝ), div_eq_mul_inv]
        exact mul_le_mul_of_nonpos_left hLower (neg_nonpos.mpr (Real.log_nonneg (by norm_num)))
  calc
    |g x| ≤ C * (A * x) ^ n * (n.factorial : ℝ) :=
      gevrey_two_flat_taylor_bound hSmooth hFlat hGevrey hx hxρ hn
    _ ≤ C * (A * x) ^ n * (n : ℝ) ^ n :=
      mul_le_mul_of_nonneg_left hFact (mul_nonneg hC (pow_nonneg hAx.le n))
    _ = C * (A * x * n) ^ n := by rw [mul_pow (A * x) (n : ℝ) n, ← mul_assoc]
    _ ≤ C * (1 / 2) ^ n :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hRatio _) hC
    _ ≤ _ := mul_le_mul_of_nonneg_left hExp hC

end MathLibrary.Analysis
