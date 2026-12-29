import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp

/-! # The outward shape operator of the Euclidean two-sphere -/

noncomputable section

namespace MathLibrary.GeometricMeasureTheory

abbrev SphereTubeSpace := EuclideanSpace ℝ (Fin 3)

/-- The genuine radial unit normal, extended off the sphere away from the origin. -/
def sphereTubeOutwardNormal (y : SphereTubeSpace) : SphereTubeSpace := ‖y‖⁻¹ • y

/-- The orthogonal complement of the radius in the true Euclidean ambient space. -/
def sphereTubeTangentPlane (x : SphereTubeSpace) : Submodule ℝ SphereTubeSpace := (ℝ ∙ x)ᗮ

theorem sphere_tube_mem_tangent_plane {x v : SphereTubeSpace} :
    v ∈ sphereTubeTangentPlane x ↔ inner ℝ x v = 0 :=
  Submodule.mem_orthogonal_singleton_iff_inner_right

private theorem sphere_tube_hasFDerivAt_norm {x : SphereTubeSpace} (hx : x ≠ 0) :
    HasFDerivAt (fun y : SphereTubeSpace => ‖y‖) (‖x‖⁻¹ • innerSL ℝ x) x := by
  have hNorm : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hSqrt := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.sqrt (pow_ne_zero 2 hNorm)
  have h : HasFDerivAt (fun y : SphereTubeSpace => ‖y‖)
      ((1 / (2 * ‖x‖) : ℝ) • (2 • innerSL ℝ x)) x := by
    simpa only [Real.sqrt_sq, norm_nonneg] using hSqrt
  convert h using 1
  ext v
  simp only [ContinuousLinearMap.smul_apply, smul_eq_mul, two_smul, ContinuousLinearMap.add_apply]
  field_simp
  ring

/-- The plane is the kernel of the actual derivative of the sphere's radius function. -/
theorem sphere_tube_tangent_eq_radius_kernel {x : SphereTubeSpace} (hx : x ≠ 0) :
    sphereTubeTangentPlane x = LinearMap.ker (fderiv ℝ (fun y : SphereTubeSpace => ‖y‖) x).toLinearMap := by
  ext v
  rw [sphere_tube_mem_tangent_plane, LinearMap.mem_ker]
  change inner ℝ x v = 0 ↔ fderiv ℝ (fun y : SphereTubeSpace => ‖y‖) x v = 0
  rw [(sphere_tube_hasFDerivAt_norm hx).fderiv, ContinuousLinearMap.smul_apply, smul_eq_mul,
    innerSL_apply_apply, mul_eq_zero, inv_eq_zero]
  simp [norm_ne_zero_iff.mpr hx]

private def sphereTubeInverseNormDerivative (x : SphereTubeSpace) : SphereTubeSpace →L[ℝ] ℝ :=
  (ContinuousLinearMap.toSpanSingleton ℝ (-(‖x‖ ^ 2)⁻¹)).comp (‖x‖⁻¹ • innerSL ℝ x)

private theorem sphere_tube_outward_normal_hasFDerivAt {x : SphereTubeSpace} (hx : x ≠ 0) :
    HasFDerivAt sphereTubeOutwardNormal
      (‖x‖⁻¹ • ContinuousLinearMap.id ℝ SphereTubeSpace + (sphereTubeInverseNormDerivative x).smulRight x) x := by
  have hInv : HasFDerivAt (fun y : SphereTubeSpace => ‖y‖⁻¹) (sphereTubeInverseNormDerivative x) x :=
    (hasFDerivAt_inv (norm_ne_zero_iff.mpr hx)).comp x (sphere_tube_hasFDerivAt_norm hx)
  exact hInv.smul (hasFDerivAt_id x)

/-- The ambient Fréchet derivative acts by positive reciprocal radius on every tangent vector. -/
theorem sphere_tube_outward_normal_fderiv_tangent {R : ℝ} {x v : SphereTubeSpace}
    (hR : 0 < R) (hx : ‖x‖ = R) (hv : v ∈ sphereTubeTangentPlane x) :
    fderiv ℝ sphereTubeOutwardNormal x v = (1 / R : ℝ) • v := by
  have hx0 := norm_ne_zero_iff.mp (hx.trans_ne hR.ne')
  have hInner := sphere_tube_mem_tangent_plane.mp hv
  rw [(sphere_tube_outward_normal_hasFDerivAt hx0).fderiv, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply,
    sphereTubeInverseNormDerivative, ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply,
    innerSL_apply_apply, hInner, smul_zero, map_zero, zero_smul, add_zero, hx, one_div]

/-- The ambient derivative restricted to the actual tangent plane, with the book's positive sign. -/
def sphereTubeShapeOperator {R : ℝ} {x : SphereTubeSpace} (hR : 0 < R) (hx : ‖x‖ = R) :
    sphereTubeTangentPlane x →ₗ[ℝ] sphereTubeTangentPlane x :=
  LinearMap.codRestrict (sphereTubeTangentPlane x)
    ((fderiv ℝ sphereTubeOutwardNormal x).toLinearMap.comp (sphereTubeTangentPlane x).subtype)
    (fun v => by
      change fderiv ℝ sphereTubeOutwardNormal x (v : SphereTubeSpace) ∈ sphereTubeTangentPlane x
      rw [sphere_tube_outward_normal_fderiv_tangent hR hx v.property]
      exact (sphereTubeTangentPlane x).smul_mem _ v.property)

/-- The true restricted shape operator is the scalar identity, with no choice of coordinates. -/
theorem sphere_tube_shape_operator_eq {R : ℝ} {x : SphereTubeSpace} (hR : 0 < R) (hx : ‖x‖ = R) :
    sphereTubeShapeOperator hR hx = (1 / R : ℝ) • LinearMap.id := by
  apply LinearMap.ext
  intro v
  apply Subtype.ext
  change fderiv ℝ sphereTubeOutwardNormal x (v : SphereTubeSpace) = (1 / R : ℝ) • (v : SphereTubeSpace)
  exact sphere_tube_outward_normal_fderiv_tangent hR hx v.property

/-- The true tangent space has dimension two, so the scalar identity gives both principal curvatures. -/
theorem sphere_tube_tangent_finrank {R : ℝ} {x : SphereTubeSpace} (hR : 0 < R) (hx : ‖x‖ = R) :
    Module.finrank ℝ (sphereTubeTangentPlane x) = 2 := by
  have hx0 := norm_ne_zero_iff.mp (hx.trans_ne hR.ne')
  unfold sphereTubeTangentPlane
  apply Submodule.finrank_add_finrank_orthogonal'
  rw [finrank_span_singleton hx0, finrank_euclideanSpace_fin]

end MathLibrary.GeometricMeasureTheory
