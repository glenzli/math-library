import MathLibrary.GeometricMeasureTheory.RadialGraphGeometry.RadialGraphFrontier
import MathLibrary.GeometricMeasureTheory.NormalizedPlanarQuadrupole.InjectiveHalfOpenCurveLength
import MathLibrary.GeometricMeasureTheory.NormalizedPlanarQuadrupole.PlanarQuadrupoleBoundarySpeed

/-! # Actual boundary length of the normalized planar quadrupole -/

open MathLibrary.Analysis MeasureTheory Metric Set
open scoped Interval

noncomputable section

namespace MathLibrary.GeometricMeasureTheory

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Circle" => sphere (0 : Plane) 1
local notation "Turn" => Ico (0 : ℝ) (2 * Real.pi)
local notation "γ" => unit_circle_parametrization

private def circleAngle (x : ℝ) : Circle :=
  ⟨γ x, mem_sphere_zero_iff_norm.mpr (norm_planeUnitDirection x)⟩

private theorem quadrupole_boundary_at_angle (t x : ℝ) :
    planarQuadrupoleBoundaryCurve t x = normalizedPlanarQuadrupoleRadius t (circleAngle x) • γ x := by
  exact (congrArg (fun a : ℝ => a • γ x) (normalized_planar_quadrupole_radius_at_angle t x)).symm

/-- The one-turn image is the actual topological boundary of the Euclidean region. -/
theorem planar_quadrupole_boundary_curve_image {t : ℝ} (ht : |t| < 1) :
    planarQuadrupoleBoundaryCurve t '' Turn =
      frontier (radial_graph_domain (normalizedPlanarQuadrupoleRadius t)) := by
  rw [frontier_radial_graph_domain (r := normalizedPlanarQuadrupoleRadius t)
    (continuous_planar_quadrupole_radius _ _)
    (normalized_planar_quadrupole_radius_pos ht)]
  have hCircle : γ '' Turn = Circle := by
    have hClosed : γ '' Icc (0 : ℝ) (2 * Real.pi) = Circle := by
      rw [unit_circle_one_turn_image]
      ext z
      simp
    rw [← hClosed]
    refine subset_antisymm (image_mono Ico_subset_Icc_self) ?_
    rintro _ ⟨x, hx, rfl⟩
    rcases lt_or_eq_of_le hx.2 with hlt | rfl
    · exact ⟨x, ⟨hx.1, hlt⟩, rfl⟩
    · exact ⟨0, ⟨le_rfl, by positivity⟩, by simpa only [zero_add] using (unitCircle_add_two_pi 0).symm⟩
  apply subset_antisymm
  · rintro _ ⟨x, _, rfl⟩
    exact ⟨circleAngle x, (quadrupole_boundary_at_angle t x).symm⟩
  · rintro _ ⟨θ, rfl⟩
    obtain ⟨x, hx, heq⟩ := (hCircle.symm ▸ θ.property : θ.val ∈ γ '' Turn)
    have hAngle : circleAngle x = θ := Subtype.ext heq
    exact ⟨x, hx, by rw [quadrupole_boundary_at_angle, hAngle, heq]⟩

theorem injOn_planar_quadrupole_boundary_curve {t : ℝ} (ht : |t| < 1) :
    InjOn (planarQuadrupoleBoundaryCurve t) Turn := by
  intro x hx y hy hEq
  have hPx := normalized_planar_quadrupole_radius_pos ht (circleAngle x)
  have hPy := normalized_planar_quadrupole_radius_pos ht (circleAngle y)
  rw [quadrupole_boundary_at_angle t x, quadrupole_boundary_at_angle t y] at hEq
  have hRadii := congrArg norm hEq
  simp only [norm_smul, Real.norm_eq_abs, abs_of_pos hPx, abs_of_pos hPy,
    show ‖γ x‖ = 1 from norm_planeUnitDirection x, show ‖γ y‖ = 1 from norm_planeUnitDirection y,
    mul_one] at hRadii
  rw [← hRadii] at hEq
  apply unit_circle_one_turn_injOn hx hy
  have hUnits := congrArg (fun v : Plane => (normalizedPlanarQuadrupoleRadius t (circleAngle x))⁻¹ • v) hEq
  simpa only [smul_smul, inv_mul_cancel₀ hPx.ne', one_smul] using hUnits

/-- The Hausdorff length of the actual normalized region's boundary equals the
integral of the verified speed of its single-turn parametrization. -/
theorem hausdorff_real_planar_quadrupole_boundary_eq_angular_speed {t : ℝ} (ht : |t| < 1) :
    (Measure.hausdorffMeasure 1).real
      (frontier (radial_graph_domain (normalizedPlanarQuadrupoleRadius t))) =
        ∫ θ in (0 : ℝ)..2 * Real.pi, planarQuadrupoleAngularSpeed t θ := by
  have hImage := planar_quadrupole_boundary_curve_image ht
  have hMeas : MeasurableSet (planarQuadrupoleBoundaryCurve t '' Turn) :=
    hImage.symm ▸ isClosed_frontier.measurableSet
  have h := hausdorff_real_image_Ico_eq_integral_norm_deriv (by positivity : (0 : ℝ) < 2 * Real.pi)
    (fun x _ => differentiable_planar_quadrupole_boundary_curve t x)
    (continuous_deriv_planar_quadrupole_boundary_curve t).continuousOn
    (injOn_planar_quadrupole_boundary_curve ht) hMeas
  simpa only [hImage, norm_deriv_planar_quadrupole_boundary_curve] using h

end MathLibrary.GeometricMeasureTheory
