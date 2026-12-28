import MathLibrary.Analysis.FaberSchauder.FaberSchauderExpansion

namespace MathLibrary.Analysis

open Set

private theorem dyadicNode_monotone (j : ℕ) : Monotone (dyadicNode j) :=
  fun _ _ hk => div_le_div_of_nonneg_right (by exact_mod_cast hk) (by positivity)

private theorem dyadicNode_half (j : ℕ) : dyadicNode (j + 1) (2^j) = 1 / 2 := by
  simp only [dyadicNode, Nat.cast_pow, Nat.cast_ofNat, pow_succ]
  field_simp

/-- The affine part of the expansion of the absolute-value midpoint cusp. -/
theorem dyadicLinearInterp_zero_abs_half (x : ℝ) :
    dyadicLinearInterp (fun t : ℝ => |t - 1 / 2|) 0 x = 1 / 2 := by
  have h0 : |(0 : ℝ) - 1 / 2| = 1 / 2 := by norm_num
  have h1 : |(1 : ℝ) - 1 / 2| = 1 / 2 := by norm_num
  rw [dyadicLinearInterp, dyadicPartial, h0, h1, Finset.range_zero, Finset.sum_empty, add_zero]
  unfold dyadicBlend
  ring

/-- The one-hat formula for the cusp on the whole closed unit interval.

Math Workspace anchor: h-b1acb79ed0448d7b
-/
theorem abs_half_eq_one_dyadicHat {x : ℝ} (hx : x ∈ Icc 0 1) :
    |x - 1 / 2| = 1 / 2 - (1 / 2) * dyadicHat 0 0 x := by
  have hBound : |x - 1 / 2| ≤ 1 / 2 :=
    abs_le.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hCoord : dyadicCoord 0 0 x = x := by simp [dyadicCoord]
  rw [dyadicHat, hCoord, max_eq_right (by linarith)]
  ring

private theorem dyadicMidpointCoeff_abs_half_first :
    dyadicMidpointCoeff (fun t : ℝ => |t - 1 / 2|) 0 0 = -(1 / 2 : ℝ) := by
  norm_num [dyadicMidpointCoeff, dyadicNode]

/-- The midpoint is a grid node from level one onward, so no cell has its
interior on both sides of the cusp. All such midpoint defects are zero. -/
theorem dyadicMidpointCoeff_abs_half_succ (j k : ℕ) :
    dyadicMidpointCoeff (fun t : ℝ => |t - 1 / 2|) (j + 1) k = 0 := by
  let a := dyadicNode (j + 1) k
  let b := dyadicNode (j + 1) (k + 1)
  have hab : a ≤ b := dyadicNode_monotone (j + 1) (Nat.le_succ k)
  have hHalf := dyadicNode_half j
  rw [dyadicMidpointCoeff, dyadicNode_succ_odd]
  change |(a + b) / 2 - 1 / 2| - (|a - 1 / 2| + |b - 1 / 2|) / 2 = 0
  by_cases hIndex : k + 1 ≤ (2 : ℕ)^j
  · have hb : b ≤ 1 / 2 := (dyadicNode_monotone (j + 1) hIndex).trans_eq hHalf
    have ha := hab.trans hb
    rw [abs_of_nonpos (by linarith : (a + b) / 2 - 1 / 2 ≤ 0),
      abs_of_nonpos (sub_nonpos.mpr ha), abs_of_nonpos (sub_nonpos.mpr hb)]
    ring
  · have hi : (2 : ℕ)^j ≤ k := by omega
    have ha : 1 / 2 ≤ a := hHalf.symm.le.trans (dyadicNode_monotone (j + 1) hi)
    have hb := ha.trans hab
    rw [abs_of_nonneg (by linarith : 0 ≤ (a + b) / 2 - 1 / 2),
      abs_of_nonneg (sub_nonneg.mpr ha), abs_of_nonneg (sub_nonneg.mpr hb)]
    ring

/-- Every coefficient of the cusp, indexed by a genuine cell of the layer.

Math Workspace anchor: h-b1acb79ed0448d7b
-/
theorem dyadicMidpointCoeff_abs_half (j k : ℕ) (hk : k < 2^j) :
    dyadicMidpointCoeff (fun t : ℝ => |t - 1 / 2|) j k =
      if j = 0 then -(1 / 2 : ℝ) else 0 := by
  cases j with
  | zero =>
    have hk' : k = 0 := by simpa only [pow_zero, Nat.lt_one_iff] using hk
    subst k
    simpa only [if_pos rfl] using dyadicMidpointCoeff_abs_half_first
  | succ j =>
    rw [if_neg (Nat.succ_ne_zero j)]
    exact dyadicMidpointCoeff_abs_half_succ j k

end MathLibrary.Analysis
