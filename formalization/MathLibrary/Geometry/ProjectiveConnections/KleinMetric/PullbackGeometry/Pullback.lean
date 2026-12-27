import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# The Klein metric in Euclidean coordinates

The radial lift to the upper unit hyperboloid pulls back the Lorentz form.
The computation uses the actual derivative of the lift and works in any real
inner-product space.
-/

open scoped RealInnerProductSpace

namespace MathLibrary.Geometry.ProjectiveConnections.KleinMetric

universe u

variable {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Positive on the open unit ball. -/
def rho (x : V) : ℝ := 1 - ‖x‖ ^ 2

/-- The scaling factor in the hyperboloid model. -/
noncomputable def scale (x : V) : ℝ := (Real.sqrt (rho x))⁻¹

/-- The coordinate covector `⟪x, u⟫ / ρ`. -/
noncomputable def beta (x : V) : V →L[ℝ] ℝ :=
  (rho x)⁻¹ • innerSL ℝ x

theorem beta_apply (x u : V) : beta x u = ⟪x, u⟫ / rho x := by
  simp only [beta, ContinuousLinearMap.smul_apply, smul_eq_mul, innerSL_apply_apply, div_eq_mul_inv]
  exact mul_comm _ _

/-- The actual Lorentz bilinear form on the ambient product. -/
def lorentz (p q : ℝ × V) : ℝ := -(p.1 * q.1) + ⟪p.2, q.2⟫

private theorem lorentz_comm (p q : ℝ × V) : lorentz p q = lorentz q p := by
  rw [lorentz, lorentz, mul_comm p.1, real_inner_comm p.2 q.2]

private theorem lorentz_add_left (p q z : ℝ × V) : lorentz (p + q) z = lorentz p z + lorentz q z := by
  simp only [lorentz, Prod.fst_add, Prod.snd_add, inner_add_left]
  ring

private theorem lorentz_add_right (p q z : ℝ × V) : lorentz p (q + z) = lorentz p q + lorentz p z := by
  rw [lorentz_comm p (q + z), lorentz_add_left, lorentz_comm q p, lorentz_comm z p]

private theorem lorentz_smul_left (a : ℝ) (p q : ℝ × V) : lorentz (a • p) q = a * lorentz p q := by
  change -(a * p.1 * q.1) + ⟪a • p.2, q.2⟫ = a * (-(p.1 * q.1) + ⟪p.2, q.2⟫)
  rw [real_inner_smul_left]
  ring

private theorem lorentz_smul_right (a : ℝ) (p q : ℝ × V) : lorentz p (a • q) = a * lorentz p q := by
  rw [lorentz_comm p (a • q), lorentz_smul_left, lorentz_comm q p]

/-- Radial coordinates from the open unit disc to the upper hyperboloid. -/
noncomputable def lift (x : V) : ℝ × V := scale x • (1, x)

omit [InnerProductSpace ℝ V] in
private theorem scale_sq {x : V} (hx : 0 < rho x) : scale x ^ 2 = (rho x)⁻¹ := by
  rw [scale, inv_pow, Real.sq_sqrt hx.le]

/-- The lift has Lorentz length squared −1 and positive first coordinate. -/
theorem lift_mem_upper_hyperboloid {x : V} (hx : 0 < rho x) :
    lorentz (lift x) (lift x) = -1 ∧ 0 < (lift x).1 := by
  constructor
  · rw [lift, lorentz_smul_left, lorentz_smul_right]
    have h : lorentz ((1 : ℝ), x) (1, x) = -rho x := by
      simp [lorentz, rho]
      ring
    rw [h, ← mul_assoc, ← pow_two, scale_sq hx]
    rw [mul_neg, inv_mul_cancel₀ hx.ne']
  · change 0 < scale x * 1
    simpa only [scale, mul_one] using inv_pos.mpr (Real.sqrt_pos.mpr hx)

/-- The hyperboloid projection divides the spatial part by the positive time coordinate. -/
theorem lift_spatial_div_time {x : V} (hx : 0 < rho x) :
    ((lift x).1)⁻¹ • (lift x).2 = x := by
  change ((scale x * 1)⁻¹ : ℝ) • (scale x • x) = x
  have hn : scale x ≠ 0 := (inv_pos.mpr (Real.sqrt_pos.mpr hx)).ne'
  rw [mul_one, smul_smul, inv_mul_cancel₀ hn, one_smul]

/--
Math Workspace anchor: #h-9cba31da5177ba7f

Division by the time coordinate is an inverse on the positive upper hyperboloid.
-/
theorem lift_spatial_inverse {a : ℝ} {w : V} (ha : 0 < a) (hL : lorentz (a, w) (a, w) = -1) :
    0 < rho (a⁻¹ • w) ∧ lift (a⁻¹ • w) = (a, w) := by
  have hnorm : ‖w‖ ^ 2 = a ^ 2 - 1 := by
    change -(a * a) + ⟪w, w⟫ = -1 at hL
    rw [real_inner_self_eq_norm_sq] at hL
    linear_combination hL
  have hi := inv_pos.mpr ha
  have hr : rho (a⁻¹ • w) = (a⁻¹) ^ 2 := by
    simp only [rho, norm_smul, Real.norm_eq_abs, abs_of_pos hi, mul_pow, hnorm]
    field_simp [ha.ne']
    ring
  refine ⟨hr.symm ▸ sq_pos_of_pos hi, ?_⟩
  change (Real.sqrt (rho (a⁻¹ • w)))⁻¹ • ((1 : ℝ), a⁻¹ • w) = (a, w)
  rw [hr, Real.sqrt_sq_eq_abs, abs_of_pos hi, inv_inv]
  ext
  · change a * 1 = a
    rw [mul_one]
  · change a • (a⁻¹ • w) = w
    rw [smul_smul, mul_inv_cancel₀ ha.ne', one_smul]

theorem hasFDerivAt_rho (x : V) : HasFDerivAt rho ((-2 : ℝ) • innerSL ℝ x) x := by
  convert (hasFDerivAt_const (𝕜 := ℝ) (1 : ℝ) x).sub ((hasFDerivAt_id x).norm_sq) using 1
  ext u
  simp

/--
Math Workspace anchor: #h-88fc9de3d4121eac

The logarithmic derivative of the defining function gives the covector β.
-/
theorem hasFDerivAt_log_rho {x : V} (hx : 0 < rho x) :
    HasFDerivAt (fun y => Real.log (rho y)) ((-2 : ℝ) • beta x) x := by
  convert (Real.hasDerivAt_log hx.ne').comp_hasFDerivAt x (hasFDerivAt_rho x) using 1
  simp [beta, smul_smul, mul_comm]

theorem hasFDerivAt_scale {x : V} (hx : 0 < rho x) :
    HasFDerivAt scale (scale x • beta x) x := by
  have hs := Real.sqrt_pos.mpr hx
  have h := ((Real.hasDerivAt_sqrt hx.ne').inv hs.ne').comp_hasFDerivAt x (hasFDerivAt_rho x)
  convert h using 1
  ext u
  simp only [ContinuousLinearMap.smul_apply, smul_eq_mul, beta, innerSL_apply_apply, scale]
  rw [Real.sq_sqrt hx.le]
  field_simp [hx.ne', hs.ne']

/-- The derivative of the radial lift, as a continuous linear map. -/
noncomputable def tangent (x : V) : V →L[ℝ] (ℝ × V) :=
  scale x • ContinuousLinearMap.inr ℝ ℝ V + (beta x).smulRight (lift x)

theorem tangent_apply (x u : V) : tangent x u = scale x • ((0 : ℝ), u) + beta x u • lift x := by
  simp [tangent, ContinuousLinearMap.inr]

/--
Math Workspace anchor: #h-28ae181d7c5525c6

The actual derivative of the radial lift is the sum of its spatial term
and the normal scaling term determined by the covector β.
-/
theorem hasFDerivAt_lift {x : V} (hx : 0 < rho x) : HasFDerivAt lift (tangent x) x := by
  have hp : HasFDerivAt (fun y : V => ((1 : ℝ), y)) (ContinuousLinearMap.inr ℝ ℝ V) x := by
    exact (hasFDerivAt_const (𝕜 := ℝ) (1 : ℝ) x).prodMk (hasFDerivAt_id x)
  convert (hasFDerivAt_scale hx).smul hp using 1
  apply ContinuousLinearMap.ext
  intro u
  rw [tangent_apply]
  change scale x • ((0 : ℝ), u) + beta x u • lift x =
    scale x • ((0 : ℝ), u) + (scale x * beta x u) • ((1 : ℝ), x)
  rw [lift, smul_smul, mul_comm (beta x u)]

private theorem lorentz_lift_spatial (x u : V) :
    lorentz (lift x) (0, u) = scale x * ⟪x, u⟫ := by
  rw [lift, lorentz_smul_left]
  simp [lorentz]

/-- Derivative vectors are Lorentz-orthogonal to the hyperboloid normal. -/
theorem lorentz_lift_tangent {x : V} (hx : 0 < rho x) (u : V) :
    lorentz (lift x) (tangent x u) = 0 := by
  rw [tangent_apply, lorentz_add_right, lorentz_smul_right, lorentz_smul_right,
    lorentz_lift_spatial, (lift_mem_upper_hyperboloid hx).1, beta_apply,
    ← mul_assoc, ← pow_two, scale_sq hx]
  ring

/-- The induced metric uses the Lorentz inner product of the actual tangent maps. -/
noncomputable def metric (x u v : V) : ℝ := lorentz (tangent x u) (tangent x v)

/--
Math Workspace anchor: #h-e45d6c97462d831e

The actual pullback of the Lorentz form is the Klein metric in Euclidean
coordinates, with one Euclidean term and one radial correction.
-/
theorem metric_eq {x : V} (hx : 0 < rho x) (u v : V) :
    metric x u v =
      ⟪u, v⟫ / rho x + (⟪x, u⟫ * ⟪x, v⟫) / rho x ^ 2 := by
  unfold metric
  rw [tangent_apply x u, lorentz_add_left, lorentz_smul_left, lorentz_smul_left, lorentz_lift_tangent hx]
  rw [tangent_apply x v, lorentz_add_right, lorentz_smul_right, lorentz_smul_right,
    lorentz_comm ((0 : ℝ), u) (lift x), lorentz_lift_spatial]
  have hspatial : lorentz ((0 : ℝ), u) (0, v) = ⟪u, v⟫ := by simp [lorentz]
  rw [hspatial, mul_zero, add_zero]
  calc
    scale x * (scale x * ⟪u, v⟫ + beta x v * (scale x * ⟪x, u⟫)) =
        scale x ^ 2 * ⟪u, v⟫ + scale x ^ 2 * ⟪x, u⟫ * beta x v := by ring
    _ = _ := by
      rw [scale_sq hx, beta_apply]
      field_simp [hx.ne']

theorem metric_pos {x : V} (hx : 0 < rho x) {u : V} (hu : u ≠ 0) : 0 < metric x u u := by
  rw [metric_eq hx, real_inner_self_eq_norm_sq]
  exact add_pos_of_pos_of_nonneg (div_pos (sq_pos_of_pos (norm_pos_iff.mpr hu)) hx)
    (div_nonneg (mul_self_nonneg _) (sq_nonneg _))

/-- Projection to the Lorentz-orthogonal complement of the lifted position. -/
noncomputable def tangentProjection (x : V) (w : ℝ × V) : ℝ × V :=
  w + lorentz (lift x) w • lift x

private theorem tangentProjection_add (x : V) (w z : ℝ × V) :
    tangentProjection x (w + z) = tangentProjection x w + tangentProjection x z := by
  simp only [tangentProjection, lorentz_add_right, add_smul]
  abel

private theorem tangentProjection_smul (x : V) (a : ℝ) (w : ℝ × V) :
    tangentProjection x (a • w) = a • tangentProjection x w := by
  rw [tangentProjection, tangentProjection, lorentz_smul_right, smul_add, smul_smul]

theorem tangentProjection_lift {x : V} (hx : 0 < rho x) : tangentProjection x (lift x) = 0 := by
  rw [tangentProjection, (lift_mem_upper_hyperboloid hx).1, neg_one_smul, add_neg_cancel]

theorem tangentProjection_tangent {x : V} (hx : 0 < rho x) (u : V) :
    tangentProjection x (tangent x u) = tangent x u := by
  rw [tangentProjection, lorentz_lift_tangent hx, zero_smul, add_zero]

private theorem tangentProjection_spatial {x : V} (hx : 0 < rho x) (v : V) :
    tangentProjection x (scale x • ((0 : ℝ), v)) = tangent x v := by
  have hin := tangentProjection_tangent hx v
  rwa [tangent_apply, tangentProjection_add, tangentProjection_smul x (beta x v) (lift x),
    tangentProjection_lift hx, smul_zero, add_zero, ← tangent_apply] at hin

private theorem differentiableAt_beta_apply {x : V} (hx : 0 < rho x) (v : V) :
    DifferentiableAt ℝ (fun y => beta y v) x := by
  have hinner : DifferentiableAt ℝ (fun y : V => ⟪y, v⟫) x := by
    have h := ((innerSL ℝ) v).differentiableAt (x := x)
    convert h using 1
    funext y
    rw [innerSL_apply_apply, real_inner_comm]
  have hinv : DifferentiableAt ℝ (fun y => (rho y)⁻¹) x :=
    ((hasDerivAt_inv hx.ne').comp_hasFDerivAt x (hasFDerivAt_rho x)).differentiableAt
  convert hinner.mul hinv using 1
  funext y
  rw [beta_apply, div_eq_mul_inv]
  rfl

/--
Math Workspace anchor: #h-bbc7e2f6a7519fa0

The projected derivative of a lifted differentiable coordinate vector field.
-/
theorem tangentProjection_fderiv_field {x : V} (hx : 0 < rho x)
    {w : V → V} {w' : V →L[ℝ] V} (hw : HasFDerivAt w w' x) (u : V) :
    tangentProjection x (fderiv ℝ (fun y => tangent y (w y)) x u) =
      tangent x (w' u + beta x u • w x + beta x (w x) • u) := by
  let E : V →L[ℝ] (ℝ × V) := ContinuousLinearMap.inr ℝ ℝ V
  have hspace : HasFDerivAt (fun y => ((0 : ℝ), w y)) (E.comp w') x :=
    E.hasFDerivAt.comp x hw
  have hinv : DifferentiableAt ℝ (fun y => (rho y)⁻¹) x :=
    ((hasDerivAt_inv hx.ne').comp_hasFDerivAt x (hasFDerivAt_rho x)).differentiableAt
  have hbeta : DifferentiableAt ℝ (fun y => beta y (w y)) x := by
    convert ((hasFDerivAt_id x).inner ℝ hw).differentiableAt.mul hinv using 1
    funext y
    rw [beta_apply, div_eq_mul_inv]
    rfl
  let D := fderiv ℝ (fun y : V => beta y (w y)) x
  let L : V →L[ℝ] (ℝ × V) :=
    scale x • E.comp w' + (scale x • beta x).smulRight ((0 : ℝ), w x) +
      (beta x (w x) • tangent x + D.smulRight (lift x))
  have ht : HasFDerivAt (fun y => tangent y (w y)) L x := by
    convert ((hasFDerivAt_scale hx).smul hspace).add (hbeta.hasFDerivAt.smul (hasFDerivAt_lift hx)) using 1
  rw [ht.fderiv]
  change tangentProjection x
      (scale x • ((0 : ℝ), w' u) + (scale x * beta x u) • ((0 : ℝ), w x) +
        (beta x (w x) • tangent x u + D u • lift x)) = _
  rw [mul_comm (scale x) (beta x u), ← smul_smul,
    tangentProjection_add, tangentProjection_add, tangentProjection_add,
    tangentProjection_smul x (beta x u), tangentProjection_smul x (beta x (w x)),
    tangentProjection_smul x (D u), tangentProjection_lift hx, smul_zero, add_zero,
    tangentProjection_spatial hx, tangentProjection_spatial hx, tangentProjection_tangent hx]
  simp only [map_add, map_smul]

/--
Math Workspace anchor: #h-bbc7e2f6a7519fa0

For a constant coordinate vector field, the projected derivative consists
of exactly the two covector terms in the stated Klein connection.
-/
theorem tangentProjection_fderiv_tangent {x : V} (hx : 0 < rho x) (u v : V) :
    tangentProjection x (fderiv ℝ (fun y => tangent y v) x u) =
      tangent x (beta x u • v + beta x v • u) := by
  simpa only [ContinuousLinearMap.zero_apply, zero_add] using
    tangentProjection_fderiv_field hx (hasFDerivAt_const (𝕜 := ℝ) v x) u

/-- The lifted tangent map is injective on the open coordinate ball. -/
theorem tangent_injective {x : V} (hx : 0 < rho x) : Function.Injective (tangent x) := by
  have hs : scale x ≠ 0 := (inv_pos.mpr (Real.sqrt_pos.mpr hx)).ne'
  have kernel (v : V) (hv : tangent x v = 0) : v = 0 := by
    rw [tangent_apply] at hv
    have hfst := congrArg Prod.fst hv
    change scale x * 0 + beta x v * (scale x * 1) = 0 at hfst
    rw [mul_zero, zero_add, mul_one] at hfst
    have hβ := (mul_eq_zero.mp hfst).resolve_right hs
    rw [hβ, zero_smul, add_zero] at hv
    have hsnd := congrArg Prod.snd hv
    change scale x • v = 0 at hsnd
    calc
      v = (scale x)⁻¹ • (scale x • v) := by rw [smul_smul, inv_mul_cancel₀ hs, one_smul]
      _ = 0 := by rw [hsnd, smul_zero]
  intro v w h
  exact sub_eq_zero.mp (kernel (v - w) (by rw [map_sub, h, sub_self]))

/-- The Lorentz tangent hyperplane is exactly the image of the coordinate differential. -/
theorem mem_range_tangent_iff {x : V} (hx : 0 < rho x) (w : ℝ × V) :
    w ∈ Set.range (tangent x) ↔ lorentz (lift x) w = 0 := by
  constructor
  · rintro ⟨u, rfl⟩
    exact lorentz_lift_tangent hx u
  · intro hw
    have hs : scale x ≠ 0 := (inv_pos.mpr (Real.sqrt_pos.mpr hx)).ne'
    let v : V := (scale x)⁻¹ • (w.2 - w.1 • x)
    have hnorm : lorentz ((1 : ℝ), x) w = 0 := by
      rw [lift, lorentz_smul_left] at hw
      exact (mul_eq_zero.mp hw).resolve_left hs
    have hinner : ⟪x, w.2⟫ = w.1 := by
      change -(1 * w.1) + ⟪x, w.2⟫ = 0 at hnorm
      linarith
    have hβ : beta x v = (scale x)⁻¹ * w.1 := by
      rw [beta_apply]
      change ⟪x, (scale x)⁻¹ • (w.2 - w.1 • x)⟫ / rho x = (scale x)⁻¹ * w.1
      rw [real_inner_smul_right, inner_sub_right, real_inner_smul_right,
        real_inner_self_eq_norm_sq, hinner, div_eq_iff hx.ne']
      simp only [rho]
      ring
    refine ⟨v, ?_⟩
    rw [tangent_apply, hβ, lift, smul_smul]
    have hc : (scale x)⁻¹ * w.1 * scale x = w.1 := by
      rw [mul_comm (scale x)⁻¹ w.1, mul_assoc, inv_mul_cancel₀ hs, mul_one]
    rw [hc]
    ext
    · change scale x * 0 + w.1 * 1 = w.1
      ring
    · change scale x • ((scale x)⁻¹ • (w.2 - w.1 • x)) + w.1 • x = w.2
      rw [smul_smul, mul_inv_cancel₀ hs, one_smul, sub_add_cancel]

end MathLibrary.Geometry.ProjectiveConnections.KleinMetric
