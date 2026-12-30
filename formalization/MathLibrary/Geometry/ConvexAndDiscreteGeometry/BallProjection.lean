import MathLibrary.Geometry.ConvexAndDiscreteGeometry.PlaneProjectionExamples
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

namespace MathLibrary.Geometry.ConvexAndDiscreteGeometry

open Metric
open scoped RealInnerProductSpace

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/--
The nearest-point projection onto the metric closed ball of nonnegative radius.
Math Workspace anchor: h-35ab869776ddd232
-/
def closedBallProjection [ProperSpace E] (c : E) {R : ℝ} (hR : 0 ≤ R) (x : E) : E :=
  convexProjection (nonempty_closedBall.mpr hR) isClosed_closedBall (convex_closedBall c R) x

private theorem closedBall_radial_nearest (c x : E) {R : ℝ} (hR : 0 ≤ R) (hx : R < ‖x - c‖) :
    let p := c + (R / ‖x - c‖) • (x - c)
    IsNearestPoint (closedBall c R) x p ∧ ‖x - p‖ = ‖x - c‖ - R := by
  let s := ‖x - c‖
  let u : E := s⁻¹ • (x - c)
  let p := c + R • u
  have hs : 0 < s := hR.trans_lt hx
  have hu : ‖u‖ = 1 := by
    change ‖s⁻¹ • (x - c)‖ = 1
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hs)]
    exact inv_mul_cancel₀ hs.ne'
  have hxu : x - c = s • u := by
    change x - c = s • (s⁻¹ • (x - c))
    rw [smul_smul, mul_inv_cancel₀ hs.ne', one_smul]
  have hxp : x - p = (s - R) • u := by
    calc
      x - p = (x - c) - R • u := by dsimp only [p]; abel
      _ = (s - R) • u := by rw [hxu, sub_smul]
  have hp : c + (R / ‖x - c‖) • (x - c) = p := by
    dsimp only [p, u, s]
    rw [smul_smul, div_eq_mul_inv]
  dsimp only
  rw [hp]
  refine ⟨(isNearestPoint_iff_inner_nonpos (convex_closedBall c R)).mpr ⟨?_, ?_⟩, ?_⟩
  · rw [mem_closedBall, dist_eq_norm, show p - c = R • u by dsimp only [p]; abel,
      norm_smul, Real.norm_eq_abs, abs_of_nonneg hR, hu, mul_one]
  · intro y hy
    have hy' : ‖y - c‖ ≤ R := by simpa only [mem_closedBall, dist_eq_norm] using hy
    have hinner : ⟪u, y - c⟫ ≤ R := by
      calc
        _ ≤ ‖u‖ * ‖y - c‖ := real_inner_le_norm _ _
        _ ≤ R := by simpa only [hu, one_mul] using hy'
    rw [hxp, show y - p = (y - c) - R • u by dsimp only [p]; abel,
      real_inner_smul_left, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      hu, one_pow, mul_one]
    exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hx.le) (sub_nonpos.mpr hinner)
  · rw [hxp, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hx.le), hu, mul_one]

/--
The ball projection fixes points in the ball and moves exterior points radially to its sphere.
Math Workspace anchor: h-35ab869776ddd232
-/
theorem closedBallProjection_formula [ProperSpace E] (c x : E) {R : ℝ} (hR : 0 ≤ R) :
    closedBallProjection c hR x =
      if ‖x - c‖ ≤ R then x else c + (R / ‖x - c‖) • (x - c) := by
  unfold closedBallProjection
  by_cases hx : ‖x - c‖ ≤ R
  · rw [if_pos hx]
    exact convexProjection_of_mem _ _ _ (by simpa only [mem_closedBall, dist_eq_norm] using hx)
  · rw [if_neg hx]
    exact (projectionOfUnique_eq_iff
      (existsUnique_nearestPoint (nonempty_closedBall.mpr hR) isClosed_closedBall (convex_closedBall c R) x)).mpr
      (closedBall_radial_nearest c x hR (lt_of_not_ge hx)).1

/--
The distance to the closed ball is its nonnegative radial excess.
Math Workspace anchor: h-35ab869776ddd232
-/
theorem infDist_closedBall (c x : E) {R : ℝ} (hR : 0 ≤ R) :
    infDist x (closedBall c R) = max 0 (‖x - c‖ - R) := by
  by_cases hx : ‖x - c‖ ≤ R
  · rw [max_eq_left (sub_nonpos.mpr hx)]
    exact infDist_zero_of_mem (by simpa only [mem_closedBall, dist_eq_norm] using hx)
  · have hout := lt_of_not_ge hx
    obtain ⟨hnear, hnorm⟩ := closedBall_radial_nearest c x hR hout
    rw [max_eq_right (sub_nonneg.mpr hout.le)]
    exact hnear.2.symm.trans hnorm

/--
The radius-zero ball projection is constant at the center.
Math Workspace anchor: h-35ab869776ddd232
-/
theorem closedBallProjection_zero [ProperSpace E] (c x : E) :
    closedBallProjection c (le_refl (0 : ℝ)) x = c := by
  rw [closedBallProjection_formula]
  split_ifs with hx
  · exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hx (norm_nonneg _)))
  · simp

/--
The disc in example 2.8 has nearest point `(11/5,3/5)` and distance `3` from `(4,3)`.
Math Workspace anchor: h-35ab869776ddd232
-/
theorem disc_projection_example :
    let c := planePoint 1 (-1)
    let x := planePoint 4 3
    closedBallProjection c (by norm_num : (0 : ℝ) ≤ 2) x = planePoint (11 / 5) (3 / 5) ∧
      infDist x (closedBall c 2) = 3 := by
  dsimp only
  have hdiff : planePoint 4 3 - planePoint 1 (-1) = planePoint 3 4 := by
    rw [planePoint_sub]
    norm_num
  have hnorm : ‖planePoint 4 3 - planePoint 1 (-1)‖ = 5 := by
    rw [hdiff, planePoint_norm]
    calc
      Real.sqrt (3 ^ 2 + 4 ^ 2) = Real.sqrt (5 ^ 2) := by norm_num
      _ = 5 := Real.sqrt_sq (by norm_num)
  constructor
  · rw [closedBallProjection_formula, hnorm, if_neg (by norm_num : ¬ (5 : ℝ) ≤ 2), hdiff,
      planePoint_smul]
    apply PiLp.ext
    intro i
    fin_cases i <;> norm_num [planePoint]
  · rw [infDist_closedBall _ _ (by norm_num : (0 : ℝ) ≤ 2), hnorm]
    norm_num

end

end MathLibrary.Geometry.ConvexAndDiscreteGeometry
