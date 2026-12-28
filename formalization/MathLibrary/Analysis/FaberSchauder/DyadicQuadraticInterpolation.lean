import MathLibrary.Analysis.FaberSchauder.FaberSchauderExpansion

namespace MathLibrary.Analysis

open Set
open scoped BigOperators

private theorem dyadic_width_sq (j : ℕ) : (((1 / 2 : ℝ)^j)^2) = (1 / 4 : ℝ)^j := by
  rw [pow_right_comm]
  norm_num

private theorem dyadic_cell_parameter (j k : ℕ) (x : ℝ) :
    x = dyadicNode j k + dyadicCoord j k x * (dyadicNode j (k + 1) - dyadicNode j k) := by
  rw [dyadicNode_width]
  simp only [dyadicNode, dyadicCoord, div_pow, one_pow]
  field_simp; ring

/-- Every hat coefficient of the square function is the same within a level.

Math Workspace anchor: h-d7b17bd59c206dc3
-/
theorem dyadicMidpointCoeff_sq (j k : ℕ) :
    dyadicMidpointCoeff (fun x : ℝ => x^2) j k = -((1 / 4 : ℝ)^j / 4) := by
  rw [dyadicMidpointCoeff, dyadicNode_succ_odd]
  calc
    ((dyadicNode j k + dyadicNode j (k + 1)) / 2)^2 -
        ((dyadicNode j k)^2 + (dyadicNode j (k + 1))^2) / 2 =
      -(dyadicNode j (k + 1) - dyadicNode j k)^2 / 4 := by ring
    _ = _ := by rw [dyadicNode_width, dyadic_width_sq, neg_div]

/-- The secant of the square function has the exact cellwise quadratic error. -/
theorem dyadicLinearInterp_sq_sub {j k : ℕ} (hk : k < 2 ^ j) {x : ℝ}
    (hx : x ∈ Icc (dyadicNode j k) (dyadicNode j (k + 1))) :
    dyadicLinearInterp (fun y : ℝ => y^2) j x - x^2 =
      (x - dyadicNode j k) * (dyadicNode j (k + 1) - x) := by
  rw [dyadicLinearInterp_on_cell _ hk hx]
  let a := dyadicNode j k
  let b := dyadicNode j (k + 1)
  let t := dyadicCoord j k x
  change dyadicBlend (a^2) (b^2) t - x^2 = (x - a) * (b - x)
  have hX : x = a + t * (b - a) := dyadic_cell_parameter j k x
  rw [hX]
  unfold dyadicBlend
  ring

/-- The square's exact uniform interpolation error, attained at a midpoint.

Math Workspace anchor: h-d7b17bd59c206dc3
-/
theorem isGreatest_abs_sq_sub_dyadicLinearInterp (j : ℕ) :
    IsGreatest ((fun x : ℝ => |x^2 - dyadicLinearInterp (fun y => y^2) j x|) '' Icc 0 1)
      ((1 / 4 : ℝ)^j / 4) := by
  have hEvaluate {k : ℕ} (hk : k < 2 ^ j) {x : ℝ}
      (hx : x ∈ Icc (dyadicNode j k) (dyadicNode j (k + 1))) :
      |x^2 - dyadicLinearInterp (fun y => y^2) j x| =
        (x - dyadicNode j k) * (dyadicNode j (k + 1) - x) := by
    rw [abs_sub_comm, dyadicLinearInterp_sq_sub hk hx,
      abs_of_nonneg (mul_nonneg (sub_nonneg.mpr hx.1) (sub_nonneg.mpr hx.2))]
  have hk : 0 < (2 : ℕ)^j := by positivity
  have hMid : dyadicNode (j + 1) (2 * 0 + 1) ∈ Icc 0 1 :=
    dyadicNode_mem_unit _ _ (by
      have h : 0 < (2 : ℕ)^(j + 1) := by positivity
      omega)
  have hCell : dyadicNode (j + 1) (2 * 0 + 1) ∈ Icc (dyadicNode j 0) (dyadicNode j (0 + 1)) := by
    apply (dyadicCoord_mem_iff _ _ _).1
    rw [dyadicCoord_midpoint]
    norm_num
  refine ⟨⟨dyadicNode (j + 1) (2 * 0 + 1), hMid, ?_⟩, ?_⟩
  · change |(dyadicNode (j + 1) (2 * 0 + 1))^2 -
      dyadicLinearInterp (fun y => y^2) j (dyadicNode (j + 1) (2 * 0 + 1))| = _
    rw [hEvaluate hk hCell, dyadicNode_succ_odd]
    calc
      ((dyadicNode j 0 + dyadicNode j (0 + 1)) / 2 - dyadicNode j 0) *
          (dyadicNode j (0 + 1) - (dyadicNode j 0 + dyadicNode j (0 + 1)) / 2) =
        (dyadicNode j (0 + 1) - dyadicNode j 0)^2 / 4 := by ring
      _ = _ := by rw [dyadicNode_width, dyadic_width_sq]
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨k, hk', ht⟩ := exists_dyadic_cell_coord j hx
    change |x^2 - dyadicLinearInterp (fun y => y^2) j x| ≤ _
    rw [hEvaluate hk' ((dyadicCoord_mem_iff _ _ _).1 ht)]
    calc
      (x - dyadicNode j k) * (dyadicNode j (k + 1) - x) ≤
          (dyadicNode j (k + 1) - dyadicNode j k)^2 / 4 := by
        nlinarith only [sq_nonneg (x - (dyadicNode j k + dyadicNode j (k + 1)) / 2)]
      _ = _ := by rw [dyadicNode_width, dyadic_width_sq]

private theorem dyadicMaxCoeff_sq (j : ℕ) :
    dyadicMaxCoeff (dyadicMidpointCoeff (fun x : ℝ => x^2)) j = (1 / 4 : ℝ)^j / 4 := by
  obtain ⟨k, _, hEq⟩ := exists_dyadicMaxCoeff (dyadicMidpointCoeff (fun x : ℝ => x^2)) j
  rw [hEq, dyadicMidpointCoeff_sq, abs_neg, abs_of_nonneg (by positivity)]

/-- The geometric coefficient tail is exactly four thirds of the actual square
interpolation error.

Math Workspace anchor: h-d7b17bd59c206dc3
-/
theorem dyadicQuadratic_coefficient_tail (n : ℕ) :
    Summable (fun i : ℕ => dyadicMaxCoeff (dyadicMidpointCoeff (fun x : ℝ => x^2)) (i + n)) ∧
      (∑' i : ℕ, dyadicMaxCoeff (dyadicMidpointCoeff (fun x : ℝ => x^2)) (i + n)) =
        (1 / 4 : ℝ)^n / 3 ∧
      (1 / 4 : ℝ)^n / 3 = (4 / 3) * ((1 / 4 : ℝ)^n / 4) := by
  have hTerm (i : ℕ) :
      dyadicMaxCoeff (dyadicMidpointCoeff (fun x : ℝ => x^2)) (i + n) =
        ((1 / 4 : ℝ)^n / 4) * (1 / 4 : ℝ)^i := by
    rw [dyadicMaxCoeff_sq, pow_add]
    ring
  have hGeom : Summable (fun i : ℕ => (1 / 4 : ℝ)^i) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  simp_rw [hTerm]
  refine ⟨hGeom.mul_left _, ?_, by ring⟩
  rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num)]
  ring

end MathLibrary.Analysis
