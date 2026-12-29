import MathLibrary.GeometricMeasureTheory.NormalizedPlanarQuadrupole.PlanarQuadrupoleMoments
import MathLibrary.GeometricMeasureTheory.RadialGraphVolume.RadialGraphStrictVolume
import MathLibrary.GeometricMeasureTheory.RadialGraphPositionIntegral.RadialGraphPositionIntegral

/-! # Exact area normalization and vanishing barycenter of the planar quadrupole -/

open MeasureTheory Metric

noncomputable section

namespace MathLibrary.GeometricMeasureTheory

private abbrev Plane := EuclideanSpace ℝ (Fin 2)
private abbrev UnitCircle := sphere (0 : Plane) 1

private theorem integral_planar_quadrupole_radius_sq (a t : ℝ) :
    (∫ θ, planarQuadrupoleRadius a t θ ^ 2 ∂radialSphereArea 1) =
      2 * Real.pi * a ^ 2 * (1 + t ^ 2 / 2) := by
  have hMode : Integrable planarQuadrupoleMode (radialSphereArea 1) :=
    continuous_planar_quadrupole_mode.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hModeSq : Integrable (fun θ => planarQuadrupoleMode θ ^ 2) (radialSphereArea 1) :=
    (continuous_planar_quadrupole_mode.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hLinear : Integrable (fun θ => (2 * t) * planarQuadrupoleMode θ) (radialSphereArea 1) :=
    hMode.const_mul _
  have hQuadratic : Integrable (fun θ => t ^ 2 * planarQuadrupoleMode θ ^ 2) (radialSphereArea 1) :=
    hModeSq.const_mul _
  have hExpand :
      (fun θ => planarQuadrupoleRadius a t θ ^ 2) =
        fun θ : UnitCircle => a ^ 2 * ((1 + (2 * t) * planarQuadrupoleMode θ) +
          t ^ 2 * planarQuadrupoleMode θ ^ 2) := by
    funext θ
    unfold planarQuadrupoleRadius
    ring
  have hSum := integral_add ((integrable_const (1 : ℝ)).add hLinear) hQuadratic
  simp only [Pi.add_apply] at hSum
  rw [hExpand, integral_const_mul, hSum, integral_add (integrable_const (1 : ℝ)) hLinear, integral_const_mul, integral_const_mul,
    integral_planar_quadrupole_mode, integral_planar_quadrupole_mode_sq]
  simp [integral_const, radial_circle_real_area]
  ring

/-- The exact Lebesgue area of the actual radial region for a positive radius. -/
theorem volume_real_planar_quadrupole_radius {a t : ℝ} (ha : 0 < a) (ht : |t| < 1) :
    (volume : Measure Plane).real (radial_graph_domain (planarQuadrupoleRadius a t)) =
      Real.pi * a ^ 2 * (1 + t ^ 2 / 2) := by
  rw [volume_real_radial_graph_hausdorff (m := 1) (continuous_planar_quadrupole_radius a t)
    (planar_quadrupole_radius_pos ha ht)]
  change (1 / 2 : ℝ) * (∫ θ, planarQuadrupoleRadius a t θ ^ 2 ∂radialSphereArea 1) = _
  rw [integral_planar_quadrupole_radius_sq]
  ring

/-- The explicit factor is precisely the inverse square root used in the source. -/
theorem planar_quadrupole_normalization_eq_rpow (t : ℝ) :
    planarQuadrupoleNormalization t = (1 + t ^ 2 / 2) ^ (-(1 / 2) : ℝ) := by
  rw [planarQuadrupoleNormalization, Real.sqrt_eq_rpow, Real.rpow_neg (by positivity)]

private theorem planar_quadrupole_normalization_sq_mul (t : ℝ) :
    planarQuadrupoleNormalization t ^ 2 * (1 + t ^ 2 / 2) = 1 := by
  have hPos : 0 < 1 + t ^ 2 / 2 := by positivity
  rw [planarQuadrupoleNormalization, inv_pow, Real.sq_sqrt hPos.le, inv_mul_cancel₀ hPos.ne']

/-- Among positive factors the actual area condition determines the factor uniquely. -/
theorem planar_quadrupole_radius_area_eq_pi_iff {a t : ℝ} (ha : 0 < a) (ht : |t| < 1) :
    (volume : Measure Plane).real (radial_graph_domain (planarQuadrupoleRadius a t)) = Real.pi ↔
      a = planarQuadrupoleNormalization t := by
  let D := 1 + t ^ 2 / 2
  have hD : 0 < D := by dsimp [D]; positivity
  have hNorm : planarQuadrupoleNormalization t ^ 2 * D = 1 := planar_quadrupole_normalization_sq_mul t
  rw [volume_real_planar_quadrupole_radius ha ht]
  constructor
  · intro hArea
    have hScaled : Real.pi * (a ^ 2 * D) =
        Real.pi * (planarQuadrupoleNormalization t ^ 2 * D) := by
      rw [hNorm, mul_one, ← mul_assoc]
      exact hArea
    have hSq : a ^ 2 = planarQuadrupoleNormalization t ^ 2 :=
      mul_left_injective₀ hD.ne' (mul_right_injective₀ Real.pi_ne_zero hScaled)
    exact (sq_eq_sq₀ ha.le (planar_quadrupole_normalization_pos t).le).mp hSq
  · intro haEq
    subst a
    change Real.pi * planarQuadrupoleNormalization t ^ 2 * D = Real.pi
    rw [mul_assoc, hNorm, mul_one]

theorem volume_real_normalized_planar_quadrupole {t : ℝ} (ht : |t| < 1) :
    (volume : Measure Plane).real (radial_graph_domain (normalizedPlanarQuadrupoleRadius t)) = Real.pi :=
  (planar_quadrupole_radius_area_eq_pi_iff (planar_quadrupole_normalization_pos t) ht).mpr rfl

/-- Antipodal invariance of the radius gives symmetry of the actual radial set. -/
theorem neg_mem_planar_quadrupole_region_iff (a t : ℝ) (x : Plane) :
    -x ∈ radial_graph_domain (planarQuadrupoleRadius a t) ↔
      x ∈ radial_graph_domain (planarQuadrupoleRadius a t) := by
  have hNeg : ∀ y : Plane, y ∈ radial_graph_domain (planarQuadrupoleRadius a t) →
      -y ∈ radial_graph_domain (planarQuadrupoleRadius a t) := by
    intro y
    rintro ⟨θ, r, hr, hlt, hEq⟩
    refine ⟨radialSphereAntipodal θ, r, hr, ?_, ?_⟩
    · rwa [planar_quadrupole_radius_antipodal]
    · change r • (-θ.val) = -y
      rw [smul_neg, hEq]
  exact ⟨fun h => by simpa only [neg_neg] using hNeg (-x) h, hNeg x⟩

/-- The actual position-vector integral vanishes by the antipodal symmetry of the cubic moment. -/
theorem integral_planar_quadrupole_position_eq_zero {a t : ℝ} (ha : 0 < a) (ht : |t| < 1) :
    (∫ x in radial_graph_domain (planarQuadrupoleRadius a t), x ∂(volume : Measure Plane)) = 0 := by
  rw [integral_radial_graph_position (m := 1) (continuous_planar_quadrupole_radius a t)
    (planar_quadrupole_radius_pos ha ht)]
  rw [radial_sphere_position_integral_even_weight
    (fun θ => planarQuadrupoleRadius a t θ ^ (1 + 2 : ℕ))
    (fun θ => by
      change planarQuadrupoleRadius a t (radialSphereAntipodal θ) ^ (1 + 2 : ℕ) = _
      rw [planar_quadrupole_radius_antipodal]), smul_zero]

/-- The barycenter of the normalized positive-area region, defined by its Lebesgue moment
divided by its area, is the origin. -/
theorem normalized_planar_quadrupole_barycenter_eq_zero {t : ℝ} (ht : |t| < 1) :
    ((volume : Measure Plane).real (radial_graph_domain (normalizedPlanarQuadrupoleRadius t)))⁻¹ •
      (∫ x in radial_graph_domain (normalizedPlanarQuadrupoleRadius t), x ∂(volume : Measure Plane)) = 0 := by
  rw [volume_real_normalized_planar_quadrupole ht, normalizedPlanarQuadrupoleRadius,
    integral_planar_quadrupole_position_eq_zero (planar_quadrupole_normalization_pos t) ht, smul_zero]

end MathLibrary.GeometricMeasureTheory
