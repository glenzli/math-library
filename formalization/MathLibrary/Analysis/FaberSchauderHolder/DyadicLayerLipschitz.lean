import MathLibrary.Analysis.FaberSchauder.FaberSchauderExpansion
import Mathlib.Topology.MetricSpace.Lipschitz

namespace MathLibrary.Analysis

open Set
open scoped NNReal

private theorem abs_dyadicHat_sub_le (j k : ℕ) (x y : ℝ) :
    |dyadicHat j k x - dyadicHat j k y| ≤ 2 * (2 : ℝ)^j * |x - y| := by
  have hMax : LipschitzWith 1 (fun t : ℝ => max 0 t) :=
    (LipschitzWith.id : LipschitzWith 1 (id : ℝ → ℝ)).const_max 0
  unfold dyadicHat
  refine (by
    simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using
      hMax.dist_le_mul (1 - 2 * |dyadicCoord j k x - 1 / 2|) (1 - 2 * |dyadicCoord j k y - 1 / 2|)
    : |max 0 _ - max 0 _| ≤ |(1 - 2 * |dyadicCoord j k x - 1 / 2|) -
      (1 - 2 * |dyadicCoord j k y - 1 / 2|)|).trans ?_
  rw [show (1 - 2 * |dyadicCoord j k x - 1 / 2|) - (1 - 2 * |dyadicCoord j k y - 1 / 2|) =
    -2 * (|dyadicCoord j k x - 1 / 2| - |dyadicCoord j k y - 1 / 2|) by ring,
    abs_mul, show |(-2 : ℝ)| = 2 by norm_num, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine (abs_abs_sub_abs_le_abs_sub _ _).trans ?_
  rw [show (dyadicCoord j k x - 1 / 2) - (dyadicCoord j k y - 1 / 2) =
    (2 : ℝ)^j * (x - y) by unfold dyadicCoord; ring, abs_mul, abs_of_nonneg (by positivity)]

private theorem dyadicHat_le_coord {j k : ℕ} {x : ℝ} (hx : dyadicCoord j k x ∈ Icc 0 1) :
    dyadicHat j k x ≤ 2 * dyadicCoord j k x ∧
      dyadicHat j k x ≤ 2 * (1 - dyadicCoord j k x) := by
  unfold dyadicHat
  constructor
  · exact max_le (by linarith [hx.1]) (by linarith [neg_le_abs (dyadicCoord j k x - 1 / 2)])
  · exact max_le (by linarith [hx.2]) (by linarith [le_abs_self (dyadicCoord j k x - 1 / 2)])

/-- The Lipschitz bound for an entire hat layer, including across different
dyadic cells. -/
theorem abs_dyadicLayer_sub_le_maxCoeff (c : ℕ → ℕ → ℝ) (j : ℕ) {x y : ℝ}
    (hx : x ∈ Icc 0 1) (hy : y ∈ Icc 0 1) :
    |dyadicLayer c j x - dyadicLayer c j y| ≤
      2 * dyadicMaxCoeff c j * (2 : ℝ)^j * |x - y| := by
  wlog hxy : x ≤ y generalizing x y with H
  · simpa only [abs_sub_comm] using H hy hx (le_of_not_ge hxy)
  by_cases he : x = y
  · subst y
    simp
  obtain ⟨k, hk, hX⟩ := exists_dyadic_cell_coord j hx
  obtain ⟨l, hl, hY⟩ := exists_dyadic_cell_coord j hy
  have hM : 0 ≤ dyadicMaxCoeff c j := NNReal.coe_nonneg _
  by_cases hkl : k = l
  · subst l
    rw [dyadicLayer_on_cell c hk hX, dyadicLayer_on_cell c hk hY, ← mul_sub, abs_mul]
    calc
      |c j k| * |dyadicHat j k x - dyadicHat j k y| ≤
          dyadicMaxCoeff c j * |dyadicHat j k x - dyadicHat j k y| :=
        mul_le_mul_of_nonneg_right (abs_le_dyadicMaxCoeff c hk) (abs_nonneg _)
      _ ≤ dyadicMaxCoeff c j * (2 * (2 : ℝ)^j * |x - y|) :=
        mul_le_mul_of_nonneg_left (abs_dyadicHat_sub_le j k x y) hM
      _ = 2 * dyadicMaxCoeff c j * (2 : ℝ)^j * |x - y| := by ring
  · have hOrder : k < l := by
      by_contra! hOrder
      have hStrict : l + 1 ≤ k := by omega
      have hCast : (l : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hStrict
      have hScaled : (2 : ℝ)^j * x < (2 : ℝ)^j * y :=
        mul_lt_mul_of_pos_left (lt_of_le_of_ne hxy he) (by positivity)
      have h₁ := hX.1
      have h₂ := hY.2
      unfold dyadicCoord at h₁ h₂
      linarith
    have hIndex : (k : ℝ) + 1 ≤ (l : ℝ) := by exact_mod_cast hOrder
    have hSlope :
        2 * (1 - dyadicCoord j k x) + 2 * dyadicCoord j l y ≤ (2 : ℝ) * (2 : ℝ)^j * |x - y| := by
      rw [abs_of_nonpos (sub_nonpos.mpr hxy)]
      unfold dyadicCoord
      linarith only [hIndex]
    rw [dyadicLayer_on_cell c hk hX, dyadicLayer_on_cell c hl hY]
    calc
      |c j k * dyadicHat j k x - c j l * dyadicHat j l y| ≤
          |c j k * dyadicHat j k x| + |c j l * dyadicHat j l y| := abs_sub _ _
      _ = |c j k| * dyadicHat j k x + |c j l| * dyadicHat j l y := by
        rw [abs_mul, abs_mul, abs_of_nonneg (dyadicHat_mem_unit j k x).1,
          abs_of_nonneg (dyadicHat_mem_unit j l y).1]
      _ ≤ dyadicMaxCoeff c j * dyadicHat j k x + dyadicMaxCoeff c j * dyadicHat j l y :=
        add_le_add
          (mul_le_mul_of_nonneg_right (abs_le_dyadicMaxCoeff c hk) (dyadicHat_mem_unit j k x).1)
          (mul_le_mul_of_nonneg_right (abs_le_dyadicMaxCoeff c hl) (dyadicHat_mem_unit j l y).1)
      _ ≤ dyadicMaxCoeff c j * (2 * (1 - dyadicCoord j k x)) +
          dyadicMaxCoeff c j * (2 * dyadicCoord j l y) :=
        add_le_add (mul_le_mul_of_nonneg_left (dyadicHat_le_coord hX).2 hM)
          (mul_le_mul_of_nonneg_left (dyadicHat_le_coord hY).1 hM)
      _ = dyadicMaxCoeff c j * (2 * (1 - dyadicCoord j k x) + 2 * dyadicCoord j l y) := by ring
      _ ≤ dyadicMaxCoeff c j * ((2 : ℝ) * (2 : ℝ)^j * |x - y|) :=
        mul_le_mul_of_nonneg_left hSlope hM
      _ = 2 * dyadicMaxCoeff c j * (2 : ℝ)^j * |x - y| := by ring

end MathLibrary.Analysis
