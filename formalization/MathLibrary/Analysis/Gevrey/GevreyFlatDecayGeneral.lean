import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.Floor.Semiring

namespace MathLibrary.Analysis

open Set
open scoped ContDiff ENat

/-- Taylor's Lagrange remainder for a function flat at the left endpoint,
with its actual real Gevrey exponent. -/
theorem gevrey_flat_taylor_bound {g : ℝ → ℝ} {ρ A C σ x : ℝ}
    (hSmooth : ContDiffOn ℝ ∞ g (Icc 0 ρ))
    (hFlat : ∀ n : ℕ, iteratedDerivWithin n g (Icc 0 ρ) 0 = 0)
    (hGevrey : ∀ (n : ℕ) (y : ℝ), y ∈ Icc 0 ρ →
      |iteratedDerivWithin n g (Icc 0 ρ) y| ≤ C * A ^ n * (n.factorial : ℝ) ^ σ)
    (hx : 0 < x) (hxρ : x ≤ ρ) {n : ℕ} (hn : 0 < n) :
    |g x| ≤ C * (A * x) ^ n * (n.factorial : ℝ) ^ (σ - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have hSub : Icc (0 : ℝ) x ⊆ Icc 0 ρ := Icc_subset_Icc_right hxρ
  have hFinite (j : ℕ) : (j : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
  have hSmall : ContDiffOn ℝ (k + 1) g (Icc 0 x) := by
    simpa only [Nat.cast_add, Nat.cast_one] using (hSmooth.of_le (hFinite (k + 1))).mono hSub
  have hSame (j : ℕ) {y : ℝ} (hy : y ∈ Icc 0 x) :
      iteratedDerivWithin j g (Icc 0 x) y = iteratedDerivWithin j g (Icc 0 ρ) y := by
    simp only [iteratedDerivWithin_eq_iteratedFDerivWithin]
    rw [iteratedFDerivWithin_subset hSub (uniqueDiffOn_Icc hx) (uniqueDiffOn_Icc (hx.trans_le hxρ))
      (hSmooth.of_le (hFinite j)) hy]
  have hDiff : DifferentiableOn ℝ (iteratedDerivWithin k g (Icc 0 x)) (Ioo 0 x) :=
    (hSmall.differentiableOn_iteratedDerivWithin (by exact_mod_cast k.lt_succ_self)
      (uniqueDiffOn_Icc hx)).mono Ioo_subset_Icc_self
  obtain ⟨y, hy, hTaylor⟩ := taylor_mean_remainder_lagrange hx hSmall.of_succ hDiff
  have hPoly : taylorWithinEval g k (Icc 0 x) 0 x = 0 := by
    rw [taylor_within_apply]
    exact Finset.sum_eq_zero fun j _ => by
      rw [hSame j (left_mem_Icc.mpr hx.le), hFlat j, smul_zero]
  have hySmall : y ∈ Icc 0 x := Ioo_subset_Icc_self hy
  rw [hPoly, sub_zero, sub_zero, hSame _ hySmall] at hTaylor
  have hFact : 0 < ((k + 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  calc
    |g x| = |iteratedDerivWithin (k + 1) g (Icc 0 ρ) y| * x ^ (k + 1) /
        ((k + 1).factorial : ℝ) := by
      rw [hTaylor, abs_div, abs_mul, abs_of_nonneg hFact.le, abs_of_nonneg (pow_nonneg hx.le _)]
    _ ≤ C * A ^ (k + 1) * ((k + 1).factorial : ℝ) ^ σ * x ^ (k + 1) /
        ((k + 1).factorial : ℝ) :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (hGevrey _ _ (hSub hySmall)) (pow_nonneg hx.le _)) hFact.le
    _ = _ := by
      simp only [Nat.succ_eq_add_one]
      rw [mul_pow, Real.rpow_sub hFact, Real.rpow_one]
      ring

/-- A function flat at the left endpoint with a Gevrey bound of order
`σ > 1` satisfies the exponential decay of order `1 / (σ - 1)`.

Math Workspace anchor: h-d21006ffabd2b399
-/
theorem gevrey_flat_exp_decay {g : ℝ → ℝ} {ρ A C σ : ℝ}
    (hρ : 0 < ρ) (hA : 0 < A) (hC : 0 < C) (hσ : 1 < σ)
    (hSmooth : ContDiffOn ℝ ∞ g (Icc 0 ρ))
    (hFlat : ∀ n : ℕ, iteratedDerivWithin n g (Icc 0 ρ) 0 = 0)
    (hGevrey : ∀ (n : ℕ) (y : ℝ), y ∈ Icc 0 ρ →
      |iteratedDerivWithin n g (Icc 0 ρ) y| ≤ C * A ^ n * (n.factorial : ℝ) ^ σ) :
    ∃ c > 0, ∃ ρ₀ > 0, ∀ x : ℝ, 0 < x → x < ρ₀ →
      |g x| ≤ C * Real.exp (-c * x ^ (-(σ - 1)⁻¹)) := by
  let d : ℝ := σ - 1
  have hd : 0 < d := sub_pos.mpr hσ
  let c : ℝ := Real.log 2 / 2 * (2 * A) ^ (-d⁻¹)
  let radius : ℝ := min ρ ((2 : ℝ) ^ (-d) / (2 * A))
  have hLog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hc : 0 < c := mul_pos (div_pos hLog (by norm_num)) (Real.rpow_pos_of_pos (by positivity) _)
  have hRadius : 0 < radius := lt_min hρ
    (div_pos (Real.rpow_pos_of_pos (by norm_num) _) (by positivity))
  refine ⟨c, hc, radius, hRadius, ?_⟩
  intro x hx hxRadius
  have hxρ : x ≤ ρ := hxRadius.le.trans (min_le_left _ _)
  have hxScale : 2 * A * x ≤ (2 : ℝ) ^ (-d) := by
    rw [mul_comm (2 * A) x, ← le_div_iff₀ (by positivity : (0 : ℝ) < 2 * A)]
    exact hxRadius.le.trans (min_le_right _ _)
  have hScaledPos : 0 < 2 * A * x := by positivity
  let R : ℝ := (2 * A * x) ^ (-d⁻¹)
  have hRPos : 0 < R := Real.rpow_pos_of_pos hScaledPos _
  have hRPower : R ^ d = (2 * A * x)⁻¹ := by
    dsimp only [R]
    rw [← Real.rpow_mul hScaledPos.le, neg_mul, inv_mul_cancel₀ hd.ne', Real.rpow_neg_one]
  have hR : 2 ≤ R := by
    apply (Real.rpow_le_rpow_iff (by norm_num) hRPos.le hd).mp
    rw [hRPower, ← one_div]
    apply (le_div_iff₀ hScaledPos).mpr
    calc
      (2 : ℝ) ^ d * (2 * A * x) ≤ (2 : ℝ) ^ d * (2 : ℝ) ^ (-d) :=
        mul_le_mul_of_nonneg_left hxScale (Real.rpow_nonneg (by norm_num) _)
      _ = 1 := by rw [← Real.rpow_add (by norm_num), add_neg_cancel, Real.rpow_zero]
  let n : ℕ := ⌊R⌋₊
  have hUpper : (n : ℝ) ≤ R := Nat.floor_le hRPos.le
  have hLower : R / 2 ≤ (n : ℝ) := by
    have hNext : R < (n : ℝ) + 1 := Nat.lt_floor_add_one R
    linarith only [hR, hNext]
  have hn : 0 < n := Nat.cast_pos.mp (lt_of_lt_of_le (by positivity : 0 < R / 2) hLower)
  have hRatio : A * x * (n : ℝ) ^ d ≤ 1 / 2 := by
    calc
      A * x * (n : ℝ) ^ d ≤ A * x * R ^ d := by
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) hUpper hd.le)
          (mul_nonneg hA.le hx.le)
      _ = 1 / 2 := by
        rw [hRPower]
        field_simp [hA.ne', hx.ne']
  have hFact : (n.factorial : ℝ) ^ d ≤ ((n : ℝ) ^ d) ^ n := by
    have hFactNat : (n.factorial : ℝ) ≤ (n : ℝ) ^ n := by
      exact_mod_cast Nat.factorial_le_pow n
    calc
      (n.factorial : ℝ) ^ d ≤ ((n : ℝ) ^ n) ^ d :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) hFactNat hd.le
      _ = ((n : ℝ) ^ d) ^ n := by
        rw [← Real.rpow_natCast_mul (Nat.cast_nonneg _), ← Real.rpow_mul_natCast (Nat.cast_nonneg _),
          mul_comm (n : ℝ) d]
  have hExponent : -(Real.log 2) * (R / 2) = -c * x ^ (-(σ - 1)⁻¹) := by
    dsimp only [R, c, d]
    rw [Real.mul_rpow (by positivity) hx.le]
    ring
  have hExp : (1 / 2 : ℝ) ^ n ≤ Real.exp (-c * x ^ (-(σ - 1)⁻¹)) := by
    calc
      (1 / 2 : ℝ) ^ n = Real.exp ((n : ℝ) * -Real.log 2) := by
        rw [Real.exp_nat_mul, Real.exp_neg, Real.exp_log (by norm_num), one_div]
      _ ≤ Real.exp (-(Real.log 2) * (R / 2)) := by
        apply Real.exp_le_exp.mpr
        rw [mul_comm (n : ℝ)]
        exact mul_le_mul_of_nonpos_left hLower (neg_nonpos.mpr hLog.le)
      _ = _ := by rw [hExponent]
  calc
    |g x| ≤ C * (A * x) ^ n * (n.factorial : ℝ) ^ d :=
      gevrey_flat_taylor_bound hSmooth hFlat hGevrey hx hxρ hn
    _ ≤ C * (A * x) ^ n * ((n : ℝ) ^ d) ^ n :=
      mul_le_mul_of_nonneg_left hFact (mul_nonneg hC.le (pow_nonneg (mul_nonneg hA.le hx.le) n))
    _ = C * (A * x * (n : ℝ) ^ d) ^ n := by
      rw [mul_pow (A * x) ((n : ℝ) ^ d), ← mul_assoc]
    _ ≤ C * (1 / 2) ^ n :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hRatio _) hC.le
    _ ≤ _ := mul_le_mul_of_nonneg_left hExp hC.le

end MathLibrary.Analysis
