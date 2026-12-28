import MathLibrary.Analysis.FaberSchauder.DyadicSchauderInterpolation
import MathLibrary.Analysis.TakagiExamples.TakagiFunction

namespace MathLibrary.Analysis

open Set
open scoped BigOperators

private theorem takagiWave_on_dyadic_cell {j k : ℕ} {x : ℝ}
    (hx : dyadicCoord j k x ∈ Icc 0 1) :
    takagiWave ((2 : ℝ)^j * x) = (1 / 2 : ℝ) * dyadicHat j k x := by
  have hShift : (2 : ℝ)^j * x = dyadicCoord j k x + ((k : ℤ) : ℝ) := by
    rw [dyadicCoord, Int.cast_natCast, sub_add_cancel]
  rw [hShift, takagiWave_add_intCast]
  by_cases hHalf : dyadicCoord j k x ≤ 1 / 2
  · rw [takagiWave_eq_self hx.1 hHalf, dyadicHat_left ⟨hx.1, hHalf⟩]
    ring
  · have hRefl : takagiWave (dyadicCoord j k x) = takagiWave (1 - dyadicCoord j k x) := by
      calc
        _ = takagiWave (-(1 - dyadicCoord j k x) + ((1 : ℤ) : ℝ)) := by
          rw [Int.cast_one]
          congr 1
          ring
        _ = _ := by rw [takagiWave_add_intCast, takagiWave_neg]
    have hAbove : 1 / 2 ≤ dyadicCoord j k x := le_of_not_ge hHalf
    rw [hRefl, takagiWave_eq_self (sub_nonneg.mpr hx.2) (by linarith), dyadicHat_right ⟨hAbove, hx.2⟩]
    ring

/-- The `j`-th Takagi summand is the layer of hats of height `2⁻⁽ʲ⁺¹⁾` on the unit interval. -/
theorem takagiTerm_eq_dyadicLayer (j : ℕ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    takagiTerm j x = dyadicLayer (fun i _ => (1 / 2 : ℝ)^(i + 1)) j x := by
  obtain ⟨k, hk, hUnit⟩ := exists_dyadic_cell_coord j hx
  rw [takagiTerm, dyadicLayer_on_cell _ hk hUnit, takagiWave_on_dyadic_cell hUnit, pow_succ]
  ring

/-- The partial Takagi sum ending just before level `n`. -/
noncomputable def takagiPartialSum (n : ℕ) (x : ℝ) : ℝ := ∑ j ∈ Finset.range n, takagiTerm j x

private theorem takagiPartialSum_eq_dyadicPartial (n : ℕ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    takagiPartialSum n x = dyadicPartial 0 0 (fun j _ => (1 / 2 : ℝ)^(j + 1)) n x := by
  simp only [takagiPartialSum, dyadicPartial, dyadicBlend, mul_zero, add_zero, zero_add]
  exact Finset.sum_congr rfl (fun j _ => takagiTerm_eq_dyadicLayer j hx)

private theorem takagi_dyadicNode_mem_unit {n k : ℕ} (hk : k ≤ 2^n) : dyadicNode n k ∈ Icc (0 : ℝ) 1 := by
  constructor
  · unfold dyadicNode
    positivity
  · rw [dyadicNode, div_le_iff₀ (by positivity), one_mul]
    exact_mod_cast hk

/-- The partial sum agrees with the full series at every grid node.

Math Workspace anchor: h-7843224f96287cca
-/
theorem takagiPartialSum_node (n k : ℕ) : takagiPartialSum n (dyadicNode n k) = takagi (dyadicNode n k) := by
  simpa only [takagiPartialSum, dyadicNode, Int.cast_natCast] using
    (takagi_eq_sum_range_of_dyadic (k : ℤ) n).symm

/-- On each level-`n` cell the partial sum is the affine blend of its two nodal values.

Math Workspace anchor: h-7843224f96287cca
-/
theorem takagiPartialSum_on_cell {n k : ℕ} (hk : k < 2^n) {x : ℝ}
    (hx : x ∈ Icc (dyadicNode n k) (dyadicNode n (k + 1))) :
    takagiPartialSum n x = dyadicBlend (takagiPartialSum n (dyadicNode n k))
      (takagiPartialSum n (dyadicNode n (k + 1))) (dyadicCoord n k x) := by
  have hLeft := takagi_dyadicNode_mem_unit (n := n) hk.le
  have hRight := takagi_dyadicNode_mem_unit (n := n) (Nat.succ_le_of_lt hk)
  have hxUnit : x ∈ Icc (0 : ℝ) 1 := ⟨hLeft.1.trans hx.1, hx.2.trans hRight.2⟩
  rw [takagiPartialSum_eq_dyadicPartial n hxUnit, takagiPartialSum_eq_dyadicPartial n hLeft,
    takagiPartialSum_eq_dyadicPartial n hRight]
  exact dyadicPartial_on_cell 0 0 _ hk ((dyadicCoord_mem_iff n k x).2 hx)

/-- Piecewise affineness and the Takagi nodal data determine the interpolant on `[0,1]`.

Math Workspace anchor: h-7843224f96287cca
-/
theorem eqOn_dyadicLinearInterp_takagi_of_affine_on_cells {n : ℕ} {g : ℝ → ℝ}
    (hNodes : ∀ k ≤ 2 ^ n, g (dyadicNode n k) = takagi (dyadicNode n k))
    (hAffine : ∀ k < 2 ^ n, ∃ slope offset : ℝ,
      ∀ x ∈ Icc (dyadicNode n k) (dyadicNode n (k + 1)), g x = slope * x + offset) :
    EqOn g (dyadicLinearInterp takagi n) (Icc (0 : ℝ) 1) := by
  intro x hx
  obtain ⟨k, hk, hcoord⟩ := exists_dyadic_cell_coord n hx
  have hCell := (dyadicCoord_mem_iff n k x).1 hcoord
  have hOrder := hCell.1.trans hCell.2
  obtain ⟨slope, offset, hFormula⟩ := hAffine k hk
  have hLeft := hFormula (dyadicNode n k) ⟨le_rfl, hOrder⟩
  have hRight := hFormula (dyadicNode n (k + 1)) ⟨hOrder, le_rfl⟩
  have hBlend : dyadicBlend (dyadicNode n k) (dyadicNode n (k + 1)) (dyadicCoord n k x) = x := by
    simp only [dyadicBlend, dyadicCoord, dyadicNode, Nat.cast_add, Nat.cast_one]
    field_simp
    ring
  rw [hFormula x hCell, dyadicLinearInterp_on_cell takagi hk hCell,
    ← hNodes k hk.le, ← hNodes (k + 1) (Nat.succ_le_of_lt hk), hLeft, hRight]
  calc
    _ = slope * dyadicBlend (dyadicNode n k) (dyadicNode n (k + 1)) (dyadicCoord n k x) + offset := by
      rw [hBlend]
    _ = _ := by unfold dyadicBlend; ring

/-- The existing dyadic interpolant of `takagi` on `[0,1]` is exactly the finite Takagi sum.

Math Workspace anchor: h-7843224f96287cca
-/
theorem dyadicLinearInterp_takagi_eqOn_partialSum (n : ℕ) :
    EqOn (dyadicLinearInterp takagi n) (takagiPartialSum n) (Icc (0 : ℝ) 1) := by
  have hAffine (k : ℕ) (hk : k < 2 ^ n) : ∃ slope offset : ℝ,
      ∀ x ∈ Icc (dyadicNode n k) (dyadicNode n (k + 1)), takagiPartialSum n x = slope * x + offset := by
    let left := takagiPartialSum n (dyadicNode n k)
    let difference := takagiPartialSum n (dyadicNode n (k + 1)) - left
    refine ⟨(2 : ℝ)^n * difference, left - (k : ℝ) * difference, ?_⟩
    intro x hx
    rw [takagiPartialSum_on_cell hk hx]
    dsimp only [left, difference, dyadicBlend, dyadicCoord]
    ring
  exact (eqOn_dyadicLinearInterp_takagi_of_affine_on_cells (fun k _ => takagiPartialSum_node n k) hAffine).symm

end MathLibrary.Analysis
