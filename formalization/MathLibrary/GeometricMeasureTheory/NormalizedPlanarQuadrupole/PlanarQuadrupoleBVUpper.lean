import MathLibrary.GeometricMeasureTheory.NormalizedPlanarQuadrupole.PlanarRadialGraphDivergence
import MathLibrary.GeometricMeasureTheory.NormalizedPlanarQuadrupole.PlanarQuadrupoleBoundarySpeed

noncomputable section

open MathLibrary.Analysis MeasureTheory Metric Set
open scoped ENNReal InnerProductSpace

namespace MathLibrary.GeometricMeasureTheory

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Circle" => sphere (0 : Plane) 1
local notation "γ" => unit_circle_parametrization

/-- The actual angular radius of the quadrupole profile of scale `a`. -/
def planarQuadrupoleAngleRadius (a t θ : ℝ) : ℝ := a * (1 + t * Real.cos (2 * θ))

/-- The derivative of the preceding radius in the angular variable. -/
def planarQuadrupoleAngleRadiusDeriv (a t θ : ℝ) : ℝ := -2 * a * t * Real.sin (2 * θ)

theorem hasDerivAt_planar_quadrupole_angle_radius (a t θ : ℝ) :
    HasDerivAt (planarQuadrupoleAngleRadius a t) (planarQuadrupoleAngleRadiusDeriv a t θ) θ := by
  have hDouble : HasDerivAt (fun x : ℝ => (2 : ℝ) * x) 2 θ := by
    simpa using (hasDerivAt_id θ).const_mul (2 : ℝ)
  convert (((hasDerivAt_const θ (1 : ℝ)).add (hDouble.cos.const_mul t)).const_mul a) using 1
  dsimp [planarQuadrupoleAngleRadiusDeriv]
  ring

/-- The actual divergence integral on the quadrupole equals the angular flux,
with the derivative of its true radial graph contributing to the normal. -/
theorem planar_quadrupole_integral_divergence {a t : ℝ} (ha : 0 < a) (ht : |t| < 1)
    {F : Plane → Plane} (hF : ContDiff ℝ 1 F) :
    (∫ x in radial_graph_domain (planarQuadrupoleRadius a t), bvEuclideanDivergence F x) =
      ∫ θ in 0..(2 * Real.pi),
        ⟪F (planarQuadrupoleAngleRadius a t θ • γ θ),
          planarRadialFluxVector (γ θ) (planarQuadrupoleAngleRadius a t θ)
            (planarQuadrupoleAngleRadiusDeriv a t θ)⟫_ℝ := by
  let ρ (x : Plane) := a * (1 + t * (x 0 ^ 2 - x 1 ^ 2))
  have hp (θ : Circle) : 0 < ρ θ.val := planar_quadrupole_radius_pos ha ht θ
  have hBound (θ : Circle) : ρ θ.val ≤ a * (1 + |t|) := by
    change a * (1 + t * planarQuadrupoleMode θ) ≤ _
    have hm : t * planarQuadrupoleMode θ ≤ |t| := by
      calc
        _ ≤ |t * planarQuadrupoleMode θ| := le_abs_self _
        _ = |t| * |planarQuadrupoleMode θ| := abs_mul _ _
        _ ≤ |t| * 1 := mul_le_mul_of_nonneg_left (abs_planar_quadrupole_mode_le_one θ) (abs_nonneg t)
        _ = _ := mul_one _
    exact mul_le_mul_of_nonneg_left (add_le_add_right hm 1) ha.le
  have hAngle (θ : ℝ) : planarQuadrupoleAngleRadius a t θ = ρ (γ θ) := by
    change a * (1 + t * Real.cos (2 * θ)) = a * (1 + t * (Real.cos θ ^ 2 - Real.sin θ ^ 2))
    rw [Real.cos_two_mul']
  have hDerivCont : Continuous (planarQuadrupoleAngleRadiusDeriv a t) := by
    unfold planarQuadrupoleAngleRadiusDeriv
    fun_prop
  have hRadiusEnd : planarQuadrupoleAngleRadius a t (2 * Real.pi) = planarQuadrupoleAngleRadius a t 0 := by
    have hcos : Real.cos (2 * (2 * Real.pi)) = 1 := by
      rw [show (2 : ℝ) * (2 * Real.pi) = (2 : ℕ) * (2 * Real.pi) by norm_num]
      simpa only [zero_add, Real.cos_zero] using Real.cos_add_nat_mul_two_pi 0 2
    simp [planarQuadrupoleAngleRadius, hcos]
  exact planar_radial_graph_integral_divergence
    (contDiff_planar_quadrupole_radius_extension a t).continuous hp hBound hAngle
    (hasDerivAt_planar_quadrupole_angle_radius a t) hDerivCont hRadiusEnd hF

/-- The outward flux vector and angular speed of the normalized profile have
exactly the same norm. -/
theorem norm_normalized_planar_quadrupole_flux_vector (t θ : ℝ) :
    ‖planarRadialFluxVector (γ θ) (planarQuadrupoleAngleRadius (planarQuadrupoleNormalization t) t θ)
      (planarQuadrupoleAngleRadiusDeriv (planarQuadrupoleNormalization t) t θ)‖ =
      planarQuadrupoleAngularSpeed t θ := by
  have hUnit : ‖γ θ‖ = 1 := norm_planeUnitDirection θ
  rw [planar_radial_flux_vector_norm hUnit, planarQuadrupoleAngularSpeed]
  have hRad : planarQuadrupoleAngleRadius (planarQuadrupoleNormalization t) t θ ^ 2 +
      planarQuadrupoleAngleRadiusDeriv (planarQuadrupoleNormalization t) t θ ^ 2 =
      planarQuadrupoleNormalization t ^ 2 *
        ((1 + t * Real.cos (2 * θ)) ^ 2 + 4 * t ^ 2 * (Real.sin (2 * θ)) ^ 2) := by
    unfold planarQuadrupoleAngleRadius planarQuadrupoleAngleRadiusDeriv
    ring
  rw [hRad, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (planar_quadrupole_normalization_pos t).le]

/-- The boundary flux formula in the existing normalized curve notation. -/
theorem normalized_planar_quadrupole_integral_divergence {t : ℝ} (ht : |t| < 1)
    {F : Plane → Plane} (hF : ContDiff ℝ 1 F) :
    (∫ x in radial_graph_domain (normalizedPlanarQuadrupoleRadius t), bvEuclideanDivergence F x) =
      ∫ θ in 0..(2 * Real.pi),
        ⟪F (planarQuadrupoleBoundaryCurve t θ),
          planarRadialFluxVector (γ θ) (planarQuadrupoleAngleRadius (planarQuadrupoleNormalization t) t θ)
            (planarQuadrupoleAngleRadiusDeriv (planarQuadrupoleNormalization t) t θ)⟫_ℝ :=
  planar_quadrupole_integral_divergence (planar_quadrupole_normalization_pos t) ht hF

/-- Every true admissible divergence test is bounded by the true angular speed. -/
theorem normalized_planar_quadrupole_test_flux_le {t : ℝ} (ht : |t| < 1)
    {F : Plane → Plane} (hF : BVVectorTestAdmissible F) :
    (∫ x in radial_graph_domain (normalizedPlanarQuadrupoleRadius t), bvEuclideanDivergence F x) ≤
      ∫ θ in 0..(2 * Real.pi), planarQuadrupoleAngularSpeed t θ := by
  rw [normalized_planar_quadrupole_integral_divergence ht hF.1]
  let N (θ : ℝ) := planarRadialFluxVector (γ θ)
    (planarQuadrupoleAngleRadius (planarQuadrupoleNormalization t) t θ)
    (planarQuadrupoleAngleRadiusDeriv (planarQuadrupoleNormalization t) t θ)
  have hγ : Continuous γ := continuous_iff_continuousAt.mpr fun u => (planar_polar_gamma_deriv u).continuousAt
  have hR : Continuous (planarQuadrupoleAngleRadius (planarQuadrupoleNormalization t) t) :=
    continuous_iff_continuousAt.mpr fun u => (hasDerivAt_planar_quadrupole_angle_radius _ _ u).continuousAt
  have hD : Continuous (planarQuadrupoleAngleRadiusDeriv (planarQuadrupoleNormalization t) t) := by
    unfold planarQuadrupoleAngleRadiusDeriv
    fun_prop
  have hN : Continuous N := (hR.smul hγ).sub
    (hD.smul (planar_quarter_turn_contDiff.continuous.comp hγ))
  have hCurve : Continuous (planarQuadrupoleBoundaryCurve t) := hR.smul hγ
  have hC : Continuous (fun θ => ⟪F (planarQuadrupoleBoundaryCurve t θ), N θ⟫_ℝ) :=
    (hF.1.continuous.comp hCurve).inner hN
  have hSpeed : Continuous (planarQuadrupoleAngularSpeed t) := by
    simpa only [N, norm_normalized_planar_quadrupole_flux_vector] using hN.norm
  apply intervalIntegral.integral_mono_on (by positivity) (hC.intervalIntegrable _ _) (hSpeed.intervalIntegrable _ _)
  intro θ _
  calc
    _ ≤ ‖F (planarQuadrupoleBoundaryCurve t θ)‖ * ‖N θ‖ := real_inner_le_norm _ _
    _ ≤ 1 * ‖N θ‖ := mul_le_mul_of_nonneg_right (hF.2.2 _) (norm_nonneg _)
    _ = _ := by rw [one_mul, show ‖N θ‖ = _ from norm_normalized_planar_quadrupole_flux_vector t θ]

/-- The actual distributional perimeter is bounded above by the angular speed
integral. Every compactly supported unit-bounded test appears in this supremum. -/
theorem normalized_planar_quadrupole_bv_perimeter_le {t : ℝ} (ht : |t| < 1) :
    bvEuclideanPerimeter (radial_graph_domain (normalizedPlanarQuadrupoleRadius t)) ≤
      ENNReal.ofReal (∫ θ in 0..(2 * Real.pi), planarQuadrupoleAngularSpeed t θ) := by
  apply iSup_le
  intro F
  exact ENNReal.ofReal_le_ofReal (normalized_planar_quadrupole_test_flux_le ht F.property)

end MathLibrary.GeometricMeasureTheory
