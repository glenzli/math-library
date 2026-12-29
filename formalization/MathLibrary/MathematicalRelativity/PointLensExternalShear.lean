import MathLibrary.MathematicalRelativity.PointMassLensProjection
import MathLibrary.MathematicalRelativity.ThinLensProjectedPoisson
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! A point lens with a constant external shear on its Euclidean screen. -/

open InnerProductSpace
open scoped Gradient RealInnerProductSpace Topology

namespace MathLibrary.MathematicalRelativity

/-- Cartesian coordinates in the common Einstein-angle normalization.
Math Workspace anchor: h-055ab05647d0f089 -/
def pointLensPlane (u v : ℝ) : ThinLensScreen := !₂[u, v]

/-- Both coordinate entries of the Euclidean screen point.
Math Workspace anchor: h-055ab05647d0f089 -/
theorem point_lens_plane_coordinates (u v : ℝ) :
    pointLensPlane u v 0 = u ∧ pointLensPlane u v 1 = v := ⟨rfl, rfl⟩

private noncomputable abbrev shearCoord (i : Fin 2) : ThinLensScreen →L[ℝ] ℝ :=
  PiLp.proj 2 (fun _ : Fin 2 => ℝ) i

private noncomputable def shearLinear : ThinLensScreen →L[ℝ] ThinLensScreen :=
  (shearCoord 0).smulRight (EuclideanSpace.single 0 1) -
    (shearCoord 1).smulRight (EuclideanSpace.single 1 1)

private theorem shear_linear_zero (x : ThinLensScreen) : shearLinear x 0 = x 0 := by
  simp [shearLinear]

private theorem shear_linear_one (x : ThinLensScreen) : shearLinear x 1 = -x 1 := by
  simp [shearLinear]

/-- The Euclidean radius is the sum of the coordinate squares.
Math Workspace anchor: h-055ab05647d0f089 -/
theorem point_lens_plane_norm_sq (x : ThinLensScreen) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

/-- The harmonic external shear term in the angular lensing potential.
Math Workspace anchor: h-055ab05647d0f089 -/
noncomputable def pointLensShearTerm (γ : ℝ) (x : ThinLensScreen) : ℝ :=
  (γ / 2) * (x 0 ^ 2 - x 1 ^ 2)

/-- The logarithmic point lens with the prescribed quadratic shear.
Math Workspace anchor: h-055ab05647d0f089 -/
noncomputable def pointLensShearedPotential (γ : ℝ) (x : ThinLensScreen) : ℝ :=
  Real.log ‖x‖ + pointLensShearTerm γ x

/-- The observed angle minus the gradient of the actual sheared potential.
Math Workspace anchor: h-055ab05647d0f089 -/
noncomputable def pointLensShearMap (γ : ℝ) : ThinLensScreen → ThinLensScreen :=
  thinLensImageToSource (pointLensShearedPotential γ)

private theorem shear_term_gradient (γ : ℝ) (x : ThinLensScreen) :
    HasGradientAt (pointLensShearTerm γ) (γ • shearLinear x) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have h0 := (shearCoord 0).hasFDerivAt (x := x)
  have h1 := (shearCoord 1).hasFDerivAt (x := x)
  convert ((h0.pow 2).sub (h1.pow 2)).const_mul (γ / 2) using 1
  ext v
  have hsingle (i : Fin 2) : ⟪(EuclideanSpace.single i 1 : ThinLensScreen), v⟫_ℝ = v i := by
    simpa only [map_one, one_mul] using EuclideanSpace.inner_single_left i (1 : ℝ) v
  simp [shearLinear, toDual_apply_apply, hsingle]
  ring

private theorem sheared_potential_gradient (γ : ℝ) {x : ThinLensScreen} (hx : x ≠ 0) :
    HasGradientAt (pointLensShearedPotential γ) ((‖x‖ ^ 2)⁻¹ • x + γ • shearLinear x) x := by
  rw [hasGradientAt_iff_hasFDerivAt, map_add]
  exact (point_lens_log_norm_gradient hx).hasFDerivAt.add (shear_term_gradient γ x).hasFDerivAt

/-- The shear has zero Laplacian because the two diagonal contributions cancel.
Math Workspace anchor: h-055ab05647d0f089 -/
theorem point_lens_shear_harmonic (γ : ℝ) (x : ThinLensScreen) :
    thinLensTransverseLaplacian (pointLensShearTerm γ) x = 0 := by
  have he : (∇ (pointLensShearTerm γ)) = fun v : ThinLensScreen => γ • shearLinear v :=
    funext fun v => (shear_term_gradient γ v).gradient
  have hDeriv : fderiv ℝ (fun v : ThinLensScreen => γ • shearLinear v) x = γ • shearLinear :=
    ((γ • shearLinear).hasFDerivAt (x := x)).fderiv
  unfold thinLensTransverseLaplacian
  rw [he, hDeriv]
  let basis := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  rw [LinearMap.trace_eq_matrix_trace ℝ basis]
  simp [Matrix.trace, Fin.sum_univ_two, LinearMap.toMatrix_apply, basis, EuclideanSpace.basisFun_apply,
    shear_linear_zero, shear_linear_one]

/-- The puncture excludes the point-mass singularity. On its complement the map has the
stated two components, with `s` equal to the inverse squared physical screen radius.
Math Workspace anchor: h-055ab05647d0f089 -/
theorem point_lens_shear_map_coordinates (γ : ℝ) {x : ThinLensScreen} (hx : x ≠ 0) :
    pointLensShearMap γ x =
      pointLensPlane ((1 - γ - (‖x‖ ^ 2)⁻¹) * x 0) ((1 + γ - (‖x‖ ^ 2)⁻¹) * x 1) := by
  rw [pointLensShearMap, thinLensImageToSource, (sheared_potential_gradient γ hx).gradient]
  ext i
  fin_cases i
  · change x 0 - ((‖x‖ ^ 2)⁻¹ * x 0 + γ * shearLinear x 0) = _
    rw [shear_linear_zero]
    change _ = (1 - γ - (‖x‖ ^ 2)⁻¹) * x 0
    ring
  · change x 1 - ((‖x‖ ^ 2)⁻¹ * x 1 + γ * shearLinear x 1) = _
    rw [shear_linear_one]
    change _ = (1 + γ - (‖x‖ ^ 2)⁻¹) * x 1
    ring

/-- The stationary points of the actual fixed-source Fermat potential are exactly the images.
Math Workspace anchor: h-055ab05647d0f089 -/
theorem point_lens_shear_stationary_iff (γ : ℝ) {x : ThinLensScreen} (hx : x ≠ 0)
    (y : ThinLensScreen) :
    fderiv ℝ (thinLensAngularFermat (pointLensShearedPotential γ) y) x = 0 ↔
      pointLensShearMap γ x = y :=
  (thin_lens_stationary_iff (sheared_potential_gradient γ hx).differentiableAt y).trans eq_comm

private noncomputable def shear_gradient_derivative (γ : ℝ) (x : ThinLensScreen) :
    ThinLensScreen →L[ℝ] ThinLensScreen :=
  let s := (‖x‖ ^ 2)⁻¹
  s • ContinuousLinearMap.id ℝ ThinLensScreen - (2 * s ^ 2) • (innerSL ℝ x).smulRight x +
    γ • shearLinear

private theorem has_deriv_shear_gradient (γ : ℝ) {x : ThinLensScreen} (hx : x ≠ 0) :
    HasFDerivAt (∇ (pointLensShearedPotential γ)) (shear_gradient_derivative γ x) x := by
  have hnorm : ‖x‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr hx)
  have hInv := (hasDerivAt_inv hnorm).comp_hasFDerivAt x (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  have hi := hInv.smul (hasFDerivAt_id x)
  have h := hi.add ((γ • shearLinear).hasFDerivAt (x := x))
  have h' := h.congr_of_eventuallyEq (by
    filter_upwards [eventually_ne_nhds hx] with v hv
    exact (sheared_potential_gradient γ hv).gradient)
  convert h' using 1
  ext v i
  simp [shear_gradient_derivative]
  ring

/-- The matrix of the actual Fréchet derivative in the canonical orthonormal axes.
Math Workspace anchor: h-055ab05647d0f089 -/
noncomputable def pointLensShearJacobian (γ : ℝ) (x : ThinLensScreen) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j => (fderiv ℝ (pointLensShearMap γ) x (EuclideanSpace.single j 1)) i

private theorem shear_axis_component (i j : Fin 2) :
    shearLinear (EuclideanSpace.single j (1 : ℝ)) i =
      if i = j then (if i = 0 then 1 else -1) else 0 := by
  fin_cases i <;> fin_cases j <;>
    simp [shear_linear_zero, shear_linear_one]

/-- The matrix is a diagonal stretch minus `s I` plus the radial rank-one term.
It also gives the Hessian of the true fixed-source Fermat functional.
Math Workspace anchor: h-055ab05647d0f089 -/
theorem point_lens_shear_jacobian_entries (γ : ℝ) {x : ThinLensScreen} (hx : x ≠ 0)
    (i j : Fin 2) :
    pointLensShearJacobian γ x i j =
      (if i = j then (if i = 0 then 1 - γ else 1 + γ) - (‖x‖ ^ 2)⁻¹ else 0) +
        2 * (‖x‖ ^ 2)⁻¹ * (((‖x‖)⁻¹ • x) i) * (((‖x‖)⁻¹ • x) j) := by
  have hnear := (eventually_ne_nhds hx).mono fun p hp => (sheared_potential_gradient γ hp).differentiableAt
  have hderiv := (thin_lens_jacobian_fermat_hessian hnear (has_deriv_shear_gradient γ hx) 0).1
  unfold pointLensShearJacobian pointLensShearMap
  rw [hderiv]
  have hSingle : ⟪x, (EuclideanSpace.single j 1 : ThinLensScreen)⟫_ℝ = x j := by
    simpa only [RCLike.conj_to_real, one_mul] using EuclideanSpace.inner_single_right j (1 : ℝ) x
  simp only [Matrix.of_apply, shear_gradient_derivative, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, hSingle,
    PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply,
    smul_eq_mul, PiLp.single_apply, shear_axis_component, ← inv_pow]
  by_cases h : i = j
  · subst i
    by_cases h0 : j = 0 <;> simp [h0] <;> ring
  · simp only [h, if_false]
    ring

/-- Along the punctured screen the derivative of the Fermat gradient equals the map derivative.
Math Workspace anchor: h-055ab05647d0f089 -/
theorem point_lens_shear_fermat_hessian (γ : ℝ) {x : ThinLensScreen} (hx : x ≠ 0)
    (y : ThinLensScreen) :
    fderiv ℝ (∇ (thinLensAngularFermat (pointLensShearedPotential γ) y)) x =
      fderiv ℝ (pointLensShearMap γ) x := by
  have hnear := (eventually_ne_nhds hx).mono fun p hp => (sheared_potential_gradient γ hp).differentiableAt
  obtain ⟨hMap, hFermat⟩ := thin_lens_jacobian_fermat_hessian hnear (has_deriv_shear_gradient γ hx) y
  exact hFermat.trans hMap.symm

/-- The determinant formula in terms of the true unit radial direction.
Math Workspace anchor: h-055ab05647d0f089 -/
theorem point_lens_shear_det (γ : ℝ) {x : ThinLensScreen} (hx : x ≠ 0) :
    let s := (‖x‖ ^ 2)⁻¹
    let e := (‖x‖)⁻¹ • x
    (pointLensShearJacobian γ x).det = (1 - γ) * (1 + γ) - s ^ 2 +
      2 * γ * s * (e 0 ^ 2 - e 1 ^ 2) := by
  let e : ThinLensScreen := (‖x‖)⁻¹ • x
  let s := (‖x‖ ^ 2)⁻¹
  have he : ‖e‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg x)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
  have heSq : e 0 ^ 2 + e 1 ^ 2 = 1 := by
    rw [← point_lens_plane_norm_sq, he, one_pow]
  change (pointLensShearJacobian γ x).det = _ - s ^ 2 + 2 * γ * s * (e 0 ^ 2 - e 1 ^ 2)
  have j00 : pointLensShearJacobian γ x 0 0 = 1 - γ - s + 2 * s * e 0 * e 0 := by
    simpa [e, s] using point_lens_shear_jacobian_entries γ hx 0 0
  have j01 : pointLensShearJacobian γ x 0 1 = 2 * s * e 0 * e 1 := by
    simpa [e, s] using point_lens_shear_jacobian_entries γ hx 0 1
  have j10 : pointLensShearJacobian γ x 1 0 = 2 * s * e 1 * e 0 := by
    simpa [e, s] using point_lens_shear_jacobian_entries γ hx 1 0
  have j11 : pointLensShearJacobian γ x 1 1 = 1 + γ - s + 2 * s * e 1 * e 1 := by
    simpa [e, s] using point_lens_shear_jacobian_entries γ hx 1 1
  rw [Matrix.det_fin_two, j00, j01, j10, j11]
  linear_combination (2 * s * (1 - s)) * heSq

/-- The Euclidean radial unit direction from the image-plane angle.
Math Workspace anchor: h-055ab05647d0f089 -/
noncomputable def pointLensDirection (φ : ℝ) : ThinLensScreen :=
  pointLensPlane (Real.cos φ) (Real.sin φ)

/-- The trigonometric radial direction is on the unit circle of the actual screen.
Math Workspace anchor: h-055ab05647d0f089 -/
theorem point_lens_direction_norm (φ : ℝ) : ‖pointLensDirection φ‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [point_lens_plane_norm_sq, pointLensDirection, (point_lens_plane_coordinates _ _).1,
    (point_lens_plane_coordinates _ _).2, one_pow, add_comm, Real.sin_sq_add_cos_sq]

/-- In polar coordinates the true determinant contains the double-angle term of the book.
Math Workspace anchor: h-055ab05647d0f089 -/
theorem point_lens_shear_det_polar (γ r φ : ℝ) (hr : 0 < r) :
    let s := (r ^ 2)⁻¹
    (pointLensShearJacobian γ (r • pointLensDirection φ)).det =
      (1 - γ) * (1 + γ) - s ^ 2 + 2 * γ * s * Real.cos (2 * φ) := by
  have hn : ‖r • pointLensDirection φ‖ = r := by
    rw [norm_smul, point_lens_direction_norm, mul_one, Real.norm_of_nonneg hr.le]
  have hx : (r • pointLensDirection φ) ≠ 0 := by
    exact norm_ne_zero_iff.mp (hn.trans_ne hr.ne')
  rw [point_lens_shear_det γ hx, hn, ← mul_smul, inv_mul_cancel₀ hr.ne', one_smul,
    pointLensDirection, (point_lens_plane_coordinates _ _).1, (point_lens_plane_coordinates _ _).2,
    show 2 * φ = φ + φ by ring, Real.cos_add]
  ring

end MathLibrary.MathematicalRelativity
