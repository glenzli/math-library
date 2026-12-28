import MathLibrary.Analysis.FaberSchauder.FaberSchauderExpansion
import MathLibrary.Analysis.TakagiDyadicInterpolants.TakagiDyadicInterpolation
import MathLibrary.Analysis.TakagiExamples.TakagiHalfDifferenceQuotients
import Mathlib.Analysis.Calculus.Deriv.Mul

namespace MathLibrary.Analysis

open Set Filter
open scoped Topology

/-- The secant through the actual Takagi values at the endpoints of a dyadic cell. -/
noncomputable def takagiDyadicSlope (n k : ℕ) : ℝ :=
  (takagi (dyadicNode n (k + 1)) - takagi (dyadicNode n k)) /
    (dyadicNode n (k + 1) - dyadicNode n k)

/-- The actual ordinary derivative of the known interpolant inside a dyadic cell.

Math Workspace anchor: h-d18f7a1c66190cd0
-/
theorem hasDerivAt_dyadicLinearInterp_takagi {n k : ℕ} (hk : k < 2 ^ n) {x : ℝ}
    (hx : x ∈ Ioo (dyadicNode n k) (dyadicNode n (k + 1))) :
    HasDerivAt (dyadicLinearInterp takagi n) (takagiDyadicSlope n k) x := by
  let L := takagi (dyadicNode n k)
  let D := takagi (dyadicNode n (k + 1)) - L
  let m := (2 : ℝ) ^ n * D
  have hSlope : takagiDyadicSlope n k = m := by
    unfold takagiDyadicSlope m D L
    rw [dyadicNode_width, one_div, inv_pow, div_inv_eq_mul, mul_comm]
  have hEq : dyadicLinearInterp takagi n =ᶠ[𝓝 x] (fun y => m * y + L - (k : ℝ) * D) := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
    rw [dyadicLinearInterp_on_cell takagi hk (Ioo_subset_Icc_self hy)]
    dsimp only [m, D, L, dyadicBlend, dyadicCoord]
    ring
  have hAffine : HasDerivAt (fun y => m * y + L - (k : ℝ) * D) m x := by
    simpa only [mul_one] using (((hasDerivAt_id' (x := x)).const_mul m).add_const L).sub_const ((k : ℝ) * D)
  rw [hSlope]
  exact hAffine.congr_of_eventuallyEq hEq

/-- The next Takagi layer adds its exact height at the midpoint of a coarser cell. -/
theorem takagi_dyadic_midpoint_value {n k : ℕ} (hk : k < 2 ^ n) :
    takagi (dyadicNode (n + 1) (2 * k + 1)) =
      (takagi (dyadicNode n k) + takagi (dyadicNode n (k + 1))) / 2 + takagiDyadicStep (n + 1) := by
  let t := dyadicNode (n + 1) (2 * k + 1)
  have hCoord : dyadicCoord n k t = 1 / 2 := dyadicCoord_midpoint n k
  have hCell : t ∈ Icc (dyadicNode n k) (dyadicNode n (k + 1)) := by
    apply (dyadicCoord_mem_iff n k t).1
    rw [hCoord]
    norm_num
  have hArg : (2 : ℝ)^n * t = 1 / 2 + ((k : ℤ) : ℝ) := by
    rw [dyadicCoord] at hCoord
    rw [Int.cast_natCast]
    linarith
  have hTerm : takagiTerm n t = takagiDyadicStep (n + 1) := by
    rw [takagiTerm, hArg, takagiWave_add_intCast, takagiWave_eq_self (by norm_num) le_rfl,
      takagiDyadicStep, pow_succ]
  have hOld : takagiPartialSum n t = (takagi (dyadicNode n k) + takagi (dyadicNode n (k + 1))) / 2 := by
    rw [takagiPartialSum_on_cell hk hCell, takagiPartialSum_node, takagiPartialSum_node, hCoord, dyadicBlend]
    ring
  have hNew : takagi t = takagiPartialSum n t + takagiTerm n t := by
    change takagi (dyadicNode (n + 1) (2 * k + 1)) = _
    rw [← takagiPartialSum_node]
    simp only [takagiPartialSum, Finset.sum_range_succ, t]
  change takagi t = _
  rw [hNew, hOld, hTerm]

/-- The left child gains slope one and the right child loses slope one.

Math Workspace anchor: h-d18f7a1c66190cd0
-/
theorem takagiDyadicSlope_succ_even_odd {n k : ℕ} (hk : k < 2 ^ n) :
    takagiDyadicSlope (n + 1) (2 * k) = takagiDyadicSlope n k + 1 ∧
    takagiDyadicSlope (n + 1) (2 * k + 1) = takagiDyadicSlope n k - 1 := by
  have hMid := takagi_dyadic_midpoint_value hk
  have hRight : dyadicNode (n + 1) (2 * k + 1 + 1) = dyadicNode n (k + 1) := by
    rw [show 2 * k + 1 + 1 = 2 * (k + 1) by omega, dyadicNode_succ_even]
  have hPow : (1 / 2 : ℝ)^n ≠ 0 := by positivity
  constructor
  · simp only [takagiDyadicSlope]
    rw [dyadicNode_width, dyadicNode_width, dyadicNode_succ_even, hMid]
    simp only [takagiDyadicStep, pow_succ]
    field_simp
    ring
  · simp only [takagiDyadicSlope]
    rw [dyadicNode_width, dyadicNode_width, hRight, hMid]
    simp only [takagiDyadicStep, pow_succ]
    field_simp
    ring

end MathLibrary.Analysis
