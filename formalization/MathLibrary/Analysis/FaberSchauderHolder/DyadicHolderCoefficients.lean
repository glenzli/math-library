import MathLibrary.Analysis.FaberSchauder.FaberSchauderExpansion
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace MathLibrary.Analysis

open Set

theorem dyadic_half_pow_rpow (n : ℕ) (α : ℝ) :
    (((1 / 2 : ℝ)^n)^α) = (2 : ℝ)^(-α * (n : ℝ)) := by
  rw [← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 1 / 2),
    show -α * (n : ℝ) = -((n : ℝ) * α) by ring, Real.rpow_neg_eq_inv_rpow]
  norm_num

theorem dyadic_decay_pow (n : ℕ) (α : ℝ) :
    (2 : ℝ)^(-α * (n : ℝ)) = ((1 / 2 : ℝ)^α)^n := by
  rw [← dyadic_half_pow_rpow, ← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 1 / 2),
    mul_comm (n : ℝ) α, Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 1 / 2)]

private theorem dyadic_midpoint_distances (j k : ℕ) :
    |dyadicNode (j + 1) (2 * k + 1) - dyadicNode j k| = (1 / 2 : ℝ)^(j + 1) ∧
      |dyadicNode (j + 1) (2 * k + 1) - dyadicNode j (k + 1)| = (1 / 2 : ℝ)^(j + 1) := by
  have hA : dyadicNode (j + 1) (2 * k + 1) - dyadicNode j k = (1 / 2 : ℝ)^(j + 1) := by
    rw [dyadicNode_succ_odd, pow_succ]
    linarith only [dyadicNode_width j k]
  have hB : dyadicNode (j + 1) (2 * k + 1) - dyadicNode j (k + 1) = -((1 / 2 : ℝ)^(j + 1)) := by
    rw [dyadicNode_succ_odd, pow_succ]
    linarith only [dyadicNode_width j k]
  have hPow : 0 ≤ (1 / 2 : ℝ)^(j + 1) := by positivity
  rw [hA, hB, abs_neg, abs_of_nonneg hPow]
  exact ⟨rfl, rfl⟩

/-- A genuine Hölder bound controls each midpoint defect at the distance
from the midpoint to the endpoints, with the same constant. -/
theorem dyadicMaxCoeff_le_of_holder {f : ℝ → ℝ} {α K : ℝ}
    (h : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, |f x - f y| ≤ K * |x - y|^α)
    (j : ℕ) :
    dyadicMaxCoeff (dyadicMidpointCoeff f) j ≤ K * (2 : ℝ)^(-α * ((j : ℝ) + 1)) := by
  obtain ⟨k, hk, hMax⟩ := exists_dyadicMaxCoeff (dyadicMidpointCoeff f) j
  let a := dyadicNode j k
  let b := dyadicNode j (k + 1)
  let m := dyadicNode (j + 1) (2 * k + 1)
  have hm : m ∈ Icc 0 1 := dyadicNode_mem_unit _ _ (by rw [pow_succ]; omega)
  have hA := h m hm a (dyadicNode_mem_unit j k hk.le)
  have hB := h m hm b (dyadicNode_mem_unit j (k + 1) hk)
  have hOne : |m - a| = (1 / 2 : ℝ)^(j + 1) := (dyadic_midpoint_distances j k).1
  have hTwo : |m - b| = (1 / 2 : ℝ)^(j + 1) := (dyadic_midpoint_distances j k).2
  rw [hOne] at hA
  rw [hTwo] at hB
  rw [hMax, dyadicMidpointCoeff]
  change |f m - (f a + f b) / 2| ≤ _
  rw [show f m - (f a + f b) / 2 = ((f m - f a) + (f m - f b)) / 2 by ring, abs_div]
  have hSum := (abs_add_le (f m - f a) (f m - f b)).trans (add_le_add hA hB)
  rw [dyadic_half_pow_rpow, Nat.cast_add, Nat.cast_one] at hSum
  have hDenom : |(2 : ℝ)| = 2 := by norm_num
  rw [hDenom, div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
  linarith only [hSum]

end MathLibrary.Analysis
