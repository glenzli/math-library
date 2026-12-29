import MathLibrary.GeometricMeasureTheory.NormalizedPlanarQuadrupole.NormalizedPlanarQuadrupoleGeometry
import MathLibrary.GeometricMeasureTheory.NormalizedPlanarQuadrupole.PlanarQuadrupoleBVUpper
import MathLibrary.GeometricMeasureTheory.NormalizedPlanarQuadrupole.PlanarQuadrupoleBVOutwardTest

/-! # The actual distributional perimeter of the normalized planar quadrupole -/

open Asymptotics MeasureTheory Metric Set
open scoped Asymptotics ENNReal InnerProductSpace Interval symmDiff Topology

noncomputable section

namespace MathLibrary.GeometricMeasureTheory

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "domain" t => radial_graph_domain (normalizedPlanarQuadrupoleRadius t)

/-- A smooth compactly supported unit test attains the angular flux, so the
true divergence supremum equals the integral of boundary speed.

Math Workspace anchor: h-3d6ab3ac29f33622
-/
theorem normalized_planar_quadrupole_bv_perimeter_eq_angular_speed {t : ℝ} (ht : |t| < 1) :
    bvEuclideanPerimeter (domain t) =
      ENNReal.ofReal (∫ θ in (0 : ℝ)..2 * Real.pi, planarQuadrupoleAngularSpeed t θ) := by
  refine le_antisymm (normalized_planar_quadrupole_bv_perimeter_le ht) ?_
  obtain ⟨F, hAdmissible, _, hOn⟩ := exists_planar_quadrupole_bv_outward_test ht
  have hFlux (θ : ℝ) :
      planarRadialFluxVector (MathLibrary.Analysis.unit_circle_parametrization θ)
        (planarQuadrupoleAngleRadius (planarQuadrupoleNormalization t) t θ)
        (planarQuadrupoleAngleRadiusDeriv (planarQuadrupoleNormalization t) t θ) =
        planarQuadrupoleBoundaryFluxVector t θ := by
    unfold planarQuadrupoleAngleRadius planarQuadrupoleAngleRadiusDeriv planarQuadrupoleBoundaryFluxVector
    congr 1
    ring
  have hTest : (∫ x in domain t, bvEuclideanDivergence F x) =
       ∫ θ in (0 : ℝ)..2 * Real.pi, planarQuadrupoleAngularSpeed t θ := by
    rw [normalized_planar_quadrupole_integral_divergence ht hAdmissible.1]
    exact intervalIntegral.integral_congr (fun θ _ => by rw [hFlux]; exact (hOn θ).2)
  rw [← hTest]
  exact le_iSup (fun φ : {φ : Plane → Plane // BVVectorTestAdmissible φ} =>
    ENNReal.ofReal (∫ x in domain t, bvEuclideanDivergence φ.val x)) ⟨F, hAdmissible⟩

/-- The real distributional perimeter and the actual Hausdorff boundary length agree. -/
theorem normalized_planar_quadrupole_bv_perimeter_real_eq_hausdorff {t : ℝ} (ht : |t| < 1) :
    (bvEuclideanPerimeter (domain t)).toReal =
      (Measure.hausdorffMeasure 1).real (frontier (domain t)) := by
  have hIntegral : 0 ≤ ∫ θ in (0 : ℝ)..2 * Real.pi, planarQuadrupoleAngularSpeed t θ := by
    apply intervalIntegral.integral_nonneg (by positivity)
    intro θ _
    rw [← norm_deriv_planar_quadrupole_boundary_curve]
    exact norm_nonneg _
  rw [normalized_planar_quadrupole_bv_perimeter_eq_angular_speed ht, ENNReal.toReal_ofReal hIntegral,
    hausdorff_real_planar_quadrupole_boundary_eq_angular_speed ht]

theorem normalized_planar_quadrupole_bv_perimeter_error {t : ℝ} (ht : |t| < 1 / 2) :
    abs ((bvEuclideanPerimeter (domain t)).toReal -
      (2 * Real.pi + (3 * Real.pi / 2) * t ^ 2)) ≤ 20 * Real.pi * |t| ^ 3 := by
  rw [normalized_planar_quadrupole_bv_perimeter_real_eq_hausdorff (ht.trans (by norm_num))]
  exact hausdorff_real_planar_quadrupole_boundary_error ht

theorem normalized_planar_quadrupole_bv_perimeter_sub_quadratic_isBigO :
    (fun t : ℝ => (bvEuclideanPerimeter (domain t)).toReal -
      (2 * Real.pi + (3 * Real.pi / 2) * t ^ 2)) =O[𝓝 0] (fun t : ℝ => |t| ^ 3) := by
  apply IsBigO.of_bound (20 * Real.pi)
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (by norm_num : 0 < (1 / 2 : ℝ))] with t ht
  have hSmall : |t| < 1 / 2 := by simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using ht
  simpa only [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (abs_nonneg t) _)] using
    normalized_planar_quadrupole_bv_perimeter_error hSmall

/-- The normalized region has the prescribed area, zero centroid, and the
stated genuine BV perimeter and symmetric-difference expansions.

Math Workspace anchor: h-882c6be1d90b21bc
-/
theorem normalized_planar_quadrupole_geometry {t : ℝ} (ht : |t| < 1 / 2) :
    (volume : Measure Plane).real (domain t) = Real.pi ∧
    ((volume : Measure Plane).real (domain t))⁻¹ •
      (∫ x in domain t, x ∂(volume : Measure Plane)) = 0 ∧
    abs ((bvEuclideanPerimeter (domain t)).toReal -
      (2 * Real.pi + (3 * Real.pi / 2) * t ^ 2)) ≤ 20 * Real.pi * |t| ^ 3 ∧
    abs ((volume : Measure Plane).real ((domain t) ∆ ball 0 1) - 4 * |t|) ≤
      2 * Real.pi * t ^ 2 := by
  have hWide : |t| < 1 := ht.trans (by norm_num)
  exact ⟨volume_real_normalized_planar_quadrupole hWide,
    normalized_planar_quadrupole_barycenter_eq_zero hWide,
    normalized_planar_quadrupole_bv_perimeter_error ht,
    normalized_planar_quadrupole_symmetric_difference_error hWide⟩

end MathLibrary.GeometricMeasureTheory
