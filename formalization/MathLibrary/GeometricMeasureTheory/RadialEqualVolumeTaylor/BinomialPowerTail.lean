import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Data.Nat.Choose.Sum

/-! # Finite binomial tails on a closed interval -/

open Finset

namespace MathLibrary.GeometricMeasureTheory

/-- The terms of `(1 + x)^d` of degree at least `q`. -/
noncomputable def binomialPowerTail (d q : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Ico q (d + 1), (d.choose k : ℝ) * x ^ k

theorem one_add_pow_eq_sum_below_add_tail (d q : ℕ) (hq : q ≤ d + 1) (x : ℝ) :
    (1 + x) ^ d = (∑ k ∈ range q, (d.choose k : ℝ) * x ^ k) + binomialPowerTail d q x := by
  calc
    (1 + x) ^ d = (x + 1) ^ d := by rw [add_comm]
    _ = ∑ k ∈ range (d + 1), (d.choose k : ℝ) * x ^ k := by
      rw [add_pow]
      simp only [one_pow, mul_one, mul_comm]
    _ = (∑ k ∈ range q, (d.choose k : ℝ) * x ^ k) + binomialPowerTail d q x :=
      (sum_range_add_sum_Ico (fun k => (d.choose k : ℝ) * x ^ k) hq).symm

theorem one_add_pow_eq_linear_add_tail {d : ℕ} (hd : 1 ≤ d) (x : ℝ) :
    (1 + x) ^ d = 1 + (d : ℝ) * x + binomialPowerTail d 2 x := by
  simpa [sum_range_succ] using one_add_pow_eq_sum_below_add_tail d 2 (by omega) x

theorem one_add_pow_eq_quadratic_add_tail {d : ℕ} (hd : 2 ≤ d) (x : ℝ) :
    (1 + x) ^ d = 1 + (d : ℝ) * x + (d.choose 2 : ℝ) * x ^ 2 + binomialPowerTail d 3 x := by
  simpa [sum_range_succ] using one_add_pow_eq_sum_below_add_tail d 3 (by omega) x

theorem continuous_binomialPowerTail (d q : ℕ) : Continuous (binomialPowerTail d q) := by
  unfold binomialPowerTail
  exact continuous_finset_sum _ (fun k _ => continuous_const.mul (continuous_id.pow k))

/-- For radii with `|x| ≤ ε ≤ 1`, a tail starting at degree `q ≥ 2` has a
pointwise bound by the squared deviation times `ε^(q-2)`. -/
theorem abs_binomialPowerTail_le (d q : ℕ) (hq : 2 ≤ q) {x ε : ℝ}
    (hx : |x| ≤ ε) (hε : ε ≤ 1) :
    |binomialPowerTail d q x| ≤ (2 : ℝ) ^ d * ε ^ (q - 2) * x ^ 2 := by
  have hCore : |x| ^ q ≤ ε ^ (q - 2) * x ^ 2 := by
    calc
      |x| ^ q = |x| ^ (q - 2) * x ^ 2 := by
        rw [← sq_abs x, ← pow_add, Nat.sub_add_cancel hq]
      _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hx _) (sq_nonneg _)
  have hSubset : Ico q (d + 1) ⊆ range (d + 1) :=
    fun _ hk => mem_range.mpr (mem_Ico.mp hk).2
  have hChoose : (∑ k ∈ range (d + 1), (d.choose k : ℝ)) = (2 : ℝ) ^ d := by
    exact_mod_cast Nat.sum_range_choose d
  unfold binomialPowerTail
  calc
    |∑ k ∈ Ico q (d + 1), (d.choose k : ℝ) * x ^ k| ≤
        ∑ k ∈ Ico q (d + 1), |(d.choose k : ℝ) * x ^ k| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ Ico q (d + 1), (d.choose k : ℝ) * (ε ^ (q - 2) * x ^ 2) := by
      apply sum_le_sum
      intro k hk
      have hPower := pow_le_pow_of_le_one (abs_nonneg x) (hx.trans hε) (mem_Ico.mp hk).1
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_pow]
      exact mul_le_mul_of_nonneg_left (hPower.trans hCore) (Nat.cast_nonneg _)
    _ ≤ ∑ k ∈ range (d + 1), (d.choose k : ℝ) * (ε ^ (q - 2) * x ^ 2) :=
      sum_le_sum_of_subset_of_nonneg hSubset (fun _ _ _ => by
        have hεNonneg := (abs_nonneg x).trans hx
        positivity)
    _ = _ := by rw [← sum_mul, hChoose, mul_assoc]

end MathLibrary.GeometricMeasureTheory
