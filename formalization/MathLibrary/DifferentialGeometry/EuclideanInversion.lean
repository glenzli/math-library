import Mathlib.Geometry.Euclidean.Inversion.Calculus
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

namespace MathLibrary.DifferentialGeometry.EuclideanInversion
open EuclideanGeometry Submodule Module InnerProductSpace
open scoped RealInnerProductSpace

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Math Workspace anchor: h-b0d15ef725641302
Unit inversion on the punctured Euclidean space, using Mathlib's actual inversion. -/
def inversionAtOrigin : E → E :=
  EuclideanGeometry.inversion (0 : E) 1

theorem inversion_formula (x : E) :
    inversionAtOrigin x = (‖x‖ ^ 2)⁻¹ • x := by
  simp [inversionAtOrigin, EuclideanGeometry.inversion, dist_eq_norm]

/-- Mathlib's exact norm-distance formula is proved by expanding the real inner
product and taking the nonnegative square root. It includes coincident points. -/
theorem inversion_distance {x y : E} (hx : x ≠ 0) (hy : y ≠ 0) :
    ‖inversionAtOrigin x - inversionAtOrigin y‖ = ‖x-y‖ / (‖x‖ * ‖y‖) := by
  have h := EuclideanGeometry.dist_inversion_inversion hx hy (1 : ℝ)
  simpa [inversionAtOrigin, dist_eq_norm, div_eq_mul_inv, mul_comm] using h

theorem inversion_preserves_puncture {x : E} (hx : x ≠ 0) :
    inversionAtOrigin x ≠ 0 := by
  intro h
  exact hx ((EuclideanGeometry.inversion_eq_center (by norm_num : (1:ℝ) ≠ 0)).mp h)

theorem inversion_squared_inner {x y : E} (hx : x ≠ 0) (hy : y ≠ 0) :
    ‖inversionAtOrigin x - inversionAtOrigin y‖ ^ 2 =
      1 / ‖x‖ ^ 2 + 1 / ‖y‖ ^ 2 -
      2 * ⟪x, y⟫_ℝ / (‖x‖ ^ 2 * ‖y‖ ^ 2) := by
  have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hm : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy
  rw [inversion_distance hx hy]
  rw [div_pow, mul_pow]
  simp only [pow_two, norm_sub_mul_self_real]
  field_simp
  ring

/-- The orthogonal factor is precisely the reflection across the
perpendicular hyperplane to the radial direction. -/
def radialReflection (x : E) : E ≃ₗᵢ[ℝ] E :=
  (ℝ ∙ x)ᗮ.reflection

def inversionDifferential (x : E) : E →L[ℝ] E :=
  (‖x‖ ^ 2)⁻¹ • (radialReflection x : E →L[ℝ] E)

theorem reflection_explicit (x v : E) :
    radialReflection x v = v - 2 • (⟪x,v⟫_ℝ / ‖x‖ ^ 2) • x := by
  rw [radialReflection, reflection_orthogonal_apply, reflection_singleton_apply, neg_sub]
  rfl

theorem normalized_radial {x : E} (hx : x ≠ 0) :
    ‖‖x‖⁻¹ • x‖ = 1 := by
  rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]

theorem reflection_unit_formula {x : E} (hx : x ≠ 0) (v : E) :
    radialReflection x v =
      v - 2 • ⟪‖x‖⁻¹ • x,v⟫_ℝ • (‖x‖⁻¹ • x) := by
  rw [reflection_explicit, real_inner_smul_left]
  congr 1
  simp only [smul_comm (2 : ℕ), smul_smul]
  congr 1
  field_simp [norm_ne_zero_iff.mpr hx]

theorem inversion_hasFDerivAt {x : E} (hx : x ≠ 0) :
    HasFDerivAt inversionAtOrigin (inversionDifferential x) x := by
  simpa [inversionAtOrigin, inversionDifferential, radialReflection, dist_eq_norm]
    using (EuclideanGeometry.hasFDerivAt_inversion (c := (0 : E)) (R := 1) hx)

theorem inversion_fderiv {x : E} (hx : x ≠ 0) :
    fderiv ℝ inversionAtOrigin x = inversionDifferential x :=
  (inversion_hasFDerivAt hx).fderiv

theorem inversion_unit_differential_formula {x : E} (hx : x ≠ 0) (v : E) :
    fderiv ℝ inversionAtOrigin x v =
      (‖x‖ ^ 2)⁻¹ • (v - 2 • ⟪‖x‖⁻¹ • x,v⟫_ℝ • (‖x‖⁻¹ • x)) := by
  rw [inversion_fderiv hx]
  change (‖x‖ ^ 2)⁻¹ • radialReflection x v = _
  rw [reflection_unit_formula hx]

theorem reflection_radial (x : E) : radialReflection x x = -x := by
  exact reflection_orthogonalComplement_singleton_eq_neg x

theorem reflection_perpendicular {x v : E} (hv : ⟪x,v⟫_ℝ = 0) :
    radialReflection x v = v := by
  apply reflection_mem_subspace_eq_self
  exact mem_orthogonal_singleton_iff_inner_right.mpr hv

theorem differential_radial {x : E} (hx : x ≠ 0) :
    fderiv ℝ inversionAtOrigin x x = -((‖x‖ ^ 2)⁻¹ • x) := by
  rw [inversion_fderiv hx]
  simp [inversionDifferential, reflection_radial]

theorem differential_perpendicular {x v : E} (hx : x ≠ 0)
    (hv : ⟪x,v⟫_ℝ = 0) :
    fderiv ℝ inversionAtOrigin x v = (‖x‖ ^ 2)⁻¹ • v := by
  rw [inversion_fderiv hx]
  simp [inversionDifferential, reflection_perpendicular hv]

theorem inversion_length_multiplier {x : E} (hx : x ≠ 0) (v : E) :
    ‖fderiv ℝ inversionAtOrigin x v‖ = (‖x‖ ^ 2)⁻¹ * ‖v‖ := by
  rw [inversion_fderiv hx]
  change ‖(‖x‖ ^ 2)⁻¹ • radialReflection x v‖ = _
  rw [norm_smul, Real.norm_of_nonneg (by positivity), LinearIsometryEquiv.norm_map]

variable [FiniteDimensional ℝ E]

theorem reflection_determinant {x : E} (hx : x ≠ 0) :
    LinearMap.det (radialReflection x).toLinearEquiv.toLinearMap = -1 := by
  change LinearMap.det (ℝ ∙ x)ᗮ.reflection.toLinearMap = _
  rw [det_reflection, orthogonal_orthogonal, finrank_span_singleton hx, pow_one]

theorem inversion_determinant {x : E} (hx : x ≠ 0) :
    LinearMap.det (fderiv ℝ inversionAtOrigin x).toLinearMap =
      -((‖x‖ ^ 2)⁻¹ ^ finrank ℝ E) := by
  rw [inversion_fderiv hx]
  change LinearMap.det ((‖x‖ ^ 2)⁻¹ • (radialReflection x).toLinearEquiv.toLinearMap) = _
  rw [LinearMap.det_smul, reflection_determinant hx, mul_neg_one]

theorem inversion_orientation_reversing {x : E} (hx : x ≠ 0) :
    LinearMap.det (fderiv ℝ inversionAtOrigin x).toLinearMap < 0 := by
  rw [inversion_determinant hx]
  exact neg_neg_of_pos (pow_pos (inv_pos.mpr (sq_pos_of_pos (norm_pos_iff.mpr hx))) _)

end

end MathLibrary.DifferentialGeometry.EuclideanInversion
