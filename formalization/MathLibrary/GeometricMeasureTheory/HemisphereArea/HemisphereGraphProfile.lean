import MathLibrary.GeometricMeasureTheory.SmoothGraph.ScalarGraphArea
import Mathlib.Analysis.SpecialFunctions.Sqrt

namespace MathLibrary.GeometricMeasureTheory

open Metric
open scoped Gradient RealInnerProductSpace

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- Height of the upper sphere above its equatorial plane.

Math Workspace anchor: h-457ba871783f57ca
-/
noncomputable def hemisphereHeight (R : ℝ) (x : Plane) : ℝ :=
  Real.sqrt (R^2 - ‖x‖^2)

private theorem hemisphere_radicand_pos {R : ℝ} {x : Plane} (hx : x ∈ ball 0 R) :
    0 < R^2 - ‖x‖^2 := by
  have hxR : ‖x‖ < R := by simpa only [mem_ball, dist_zero_right] using hx
  have hp := mul_pos (sub_pos.2 hxR) (add_pos_of_pos_of_nonneg
    (lt_of_le_of_lt (norm_nonneg x) hxR) (norm_nonneg x))
  nlinarith only [hp]

/-- The hemisphere height is smooth on the open equatorial disk.

Math Workspace anchor: h-457ba871783f57ca
-/
theorem hemisphereHeight_contDiffOn (R : ℝ) :
    ContDiffOn ℝ 1 (hemisphereHeight R) (ball (0 : Plane) R) :=
  (contDiffOn_const.sub (contDiff_norm_sq ℝ).contDiffOn).sqrt
    fun _ hx => (hemisphere_radicand_pos hx).ne'

/-- The gradient computed from the actual Fréchet derivative in the plane.

Math Workspace anchor: h-457ba871783f57ca
-/
theorem hemisphereHeight_gradient {R : ℝ} {x : Plane} (hx : x ∈ ball 0 R) :
    ∇ (hemisphereHeight R) x = -(hemisphereHeight R x)⁻¹ • x := by
  have hp := hemisphere_radicand_pos hx
  have hs := Real.sqrt_pos.2 hp
  have hRad := (hasFDerivAt_const (R^2) x).sub (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  have hRoot := (Real.hasDerivAt_sqrt hp.ne').comp_hasFDerivAt x hRad
  apply HasGradientAt.gradient
  rw [hasGradientAt_iff_hasFDerivAt]
  change HasFDerivAt (Real.sqrt ∘ (fun y : Plane => R^2 - ‖y‖^2)) _ x
  convert hRoot using 1
  ext v
  rw [InnerProductSpace.toDual_apply_apply, real_inner_smul_left]
  simp only [ContinuousLinearMap.smul_apply, zero_sub, ContinuousLinearMap.neg_apply,
    innerSL_apply_apply, smul_eq_mul, hemisphereHeight]
  field_simp
  ring

/-- Squared length of the real gradient at any point of the open disk.

Math Workspace anchor: h-61377aa154e198ca
-/
theorem hemisphereHeight_gradient_norm_sq {R : ℝ} {x : Plane} (hx : x ∈ ball 0 R) :
    ‖∇ (hemisphereHeight R) x‖^2 = ‖x‖^2 / (R^2 - ‖x‖^2) := by
  rw [hemisphereHeight_gradient hx, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, neg_sq,
    inv_pow, hemisphereHeight, Real.sq_sqrt (hemisphere_radicand_pos hx).le]
  rw [div_eq_mul_inv, mul_comm]

/-- The graph Jacobian on the entire open disk is the genuine radial height
profile, with its singular boundary retained as an open-domain endpoint.

Math Workspace anchor: h-457ba871783f57ca
-/
theorem hemisphereHeight_area_profile {R : ℝ} {x : Plane} (hx : x ∈ ball 0 R) :
    Real.sqrt (1 + ‖∇ (hemisphereHeight R) x‖^2) =
      R / Real.sqrt (R^2 - ‖x‖^2) := by
  have hR : 0 < R := nonempty_ball.mp ⟨x, hx⟩
  have hp := hemisphere_radicand_pos hx
  have hs := Real.sqrt_pos.2 hp
  have hSquare : 1 + ‖∇ (hemisphereHeight R) x‖^2 =
      (R / Real.sqrt (R^2 - ‖x‖^2))^2 := by
    rw [hemisphereHeight_gradient hx, norm_smul, Real.norm_eq_abs, mul_pow,
      sq_abs, neg_sq, inv_pow, div_pow]
    rw [hemisphereHeight, Real.sq_sqrt hp.le]
    field_simp
    ring
  rw [hSquare, Real.sqrt_sq (div_nonneg hR.le hs.le)]

end MathLibrary.GeometricMeasureTheory
