import MathLibrary.GeometricMeasureTheory.SphericalNormalTube.SphereTubeVolume
import MathLibrary.GeometricMeasureTheory.SphericalNormalTube.SphereTubeSurfaceArea
import MathLibrary.GeometricMeasureTheory.SphericalNormalTube.SphereTubeShape
import Mathlib.LinearAlgebra.Determinant

/-! # Comparing the geometric and volume-difference coefficients of a spherical tube -/

open MeasureTheory Metric Set
open scoped ENNReal

noncomputable section

namespace MathLibrary.GeometricMeasureTheory

local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "S" R => sphere (0 : E) R

/-- The surface measure is normalized two-dimensional Hausdorff measure pulled back to the sphere. -/
def sphereTubeAreaMeasure (R : ℝ) : Measure (S R) :=
  (normalizedHausdorffMeasure 2 : Measure E).comap Subtype.val

theorem sphere_tube_area_measure_univ {R : ℝ} (hR : 0 < R) :
    sphereTubeAreaMeasure R univ = ENNReal.ofReal (4 * Real.pi * R ^ 2) := by
  have hEmbedding : MeasurableEmbedding (Subtype.val : (S R) → E) :=
    MeasurableEmbedding.subtype_coe (isClosed_sphere : IsClosed (S R)).measurableSet
  rw [sphereTubeAreaMeasure, hEmbedding.comap_apply, image_univ, Subtype.range_coe_subtype]
  exact sphere_tube_surface_area hR

theorem sphere_tube_area_measure_real {R : ℝ} (hR : 0 < R) :
    (sphereTubeAreaMeasure R).real univ = 4 * Real.pi * R ^ 2 := by
  rw [Measure.real, sphere_tube_area_measure_univ hR, ENNReal.toReal_ofReal (by positivity)]

/-- The product of the outward principal curvatures is the determinant of the shape operator. -/
def sphereTubeGaussianCurvature {R : ℝ} (hR : 0 < R) (x : S R) : ℝ :=
  LinearMap.det (sphereTubeShapeOperator hR (by simpa only [mem_sphere, dist_zero_right] using x.property))

theorem sphere_tube_gaussian_curvature_eq {R : ℝ} (hR : 0 < R) (x : S R) :
    sphereTubeGaussianCurvature hR x = (1 / R) ^ 2 := by
  have hx : ‖(x : E)‖ = R := by simpa only [mem_sphere, dist_zero_right] using x.property
  change LinearMap.det (sphereTubeShapeOperator hR hx) = _
  rw [sphere_tube_shape_operator_eq, LinearMap.det_smul, LinearMap.det_id,
    sphere_tube_tangent_finrank hR hx, mul_one]

/-- The integral of the actual product of principal curvatures is 4π. -/
theorem sphere_tube_gaussian_curvature_integral {R : ℝ} (hR : 0 < R) :
    (∫ x, sphereTubeGaussianCurvature hR x ∂sphereTubeAreaMeasure R) = 4 * Real.pi := by
  simp_rw [sphere_tube_gaussian_curvature_eq hR]
  rw [integral_const, smul_eq_mul, sphere_tube_area_measure_real hR]
  field_simp [hR.ne']

/-- Subtracting the two ball volumes gives the same first and third order
terms as the surface area and the integral of the Gaussian curvature.

Math Workspace anchor: h-31cc889ba9f8fe44
-/
theorem sphere_normal_tube_volume_matches_curvature_coefficients {R ε : ℝ}
    (hε : 0 < ε) (hεR : ε < R) :
    (volume : Measure E).real {y | infDist y (sphere 0 R) < ε} =
      2 * ε * (sphereTubeAreaMeasure R).real univ +
        (2 * ε ^ 3 / 3) * (∫ x, sphereTubeGaussianCurvature (hε.trans hεR) x ∂sphereTubeAreaMeasure R) := by
  rw [sphere_normal_tube_volume_real_eq_polynomial hε hεR,
    sphere_tube_area_measure_real (hε.trans hεR), sphere_tube_gaussian_curvature_integral]
  ring

end MathLibrary.GeometricMeasureTheory
