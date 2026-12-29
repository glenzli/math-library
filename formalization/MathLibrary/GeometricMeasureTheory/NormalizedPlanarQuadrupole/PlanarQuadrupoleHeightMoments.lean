import MathLibrary.GeometricMeasureTheory.NormalizedPlanarQuadrupole.PlanarQuadrupoleMoments
import MathLibrary.GeometricMeasureTheory.NormalizedPlanarQuadrupole.PlanarQuadrupolePerimeterExpansion

/-! # Height and derivative of the normalized planar quadrupole -/

open MeasureTheory Metric
open scoped Interval

noncomputable section

namespace MathLibrary.GeometricMeasureTheory

local notation "Circle" => sphere (0 : EuclideanSpace ℝ (Fin 2)) 1

/-- The real height of the radial graph, as read in the unit-speed circle parameter. -/
def normalizedPlanarQuadrupoleAngularHeight (t θ : ℝ) : ℝ :=
  planarQuadrupoleNormalization t * (1 + t * Real.cos (2 * θ)) - 1

theorem hasDerivAt_normalized_planar_quadrupole_angular_height (t θ : ℝ) :
    HasDerivAt (normalizedPlanarQuadrupoleAngularHeight t)
      (-2 * planarQuadrupoleNormalization t * t * Real.sin (2 * θ)) θ := by
  have hDouble : HasDerivAt (fun x : ℝ => (2 : ℝ) * x) 2 θ := by
    simpa only [mul_one] using (hasDerivAt_id θ).const_mul (2 : ℝ)
  have h := (((hasDerivAt_const θ (1 : ℝ)).add
    (hDouble.cos.const_mul t)).const_mul (planarQuadrupoleNormalization t)).sub_const 1
  convert h using 1
  ring

/-- The square of the actual radial height has an exact surface integral. -/
theorem integral_normalized_planar_quadrupole_height_sq (t : ℝ) :
    let A := planarQuadrupoleNormalization t
    (∫ θ : Circle, (normalizedPlanarQuadrupoleRadius t θ - 1) ^ 2 ∂radialSphereArea 1) =
      2 * Real.pi * (A - 1) ^ 2 + Real.pi * (A * t) ^ 2 := by
  dsimp only
  let A := planarQuadrupoleNormalization t
  let C := (A - 1) ^ 2
  let d := 2 * (A - 1) * A * t
  let e := (A * t) ^ 2
  let μ := radialSphereArea 1
  have hM : Integrable planarQuadrupoleMode μ :=
    continuous_planar_quadrupole_mode.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hQ : Integrable (fun θ => planarQuadrupoleMode θ ^ 2) μ :=
    (continuous_planar_quadrupole_mode.pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hLin := hM.const_mul d
  have hQuad := hQ.const_mul e
  have hF :
      (fun θ => (normalizedPlanarQuadrupoleRadius t θ - 1) ^ 2) =
        (fun θ : Circle => (C + d * planarQuadrupoleMode θ) + e * planarQuadrupoleMode θ ^ 2) := by
    funext θ
    unfold normalizedPlanarQuadrupoleRadius planarQuadrupoleRadius
    dsimp [A, C, d, e]
    ring
  have hAdd := integral_add ((integrable_const C).add hLin) hQuad
  simp only [Pi.add_apply] at hAdd
  change (∫ θ : Circle, (normalizedPlanarQuadrupoleRadius t θ - 1) ^ 2 ∂μ) = _
  rw [hF, hAdd, integral_add (integrable_const C) hLin, integral_const_mul,
    integral_const_mul, integral_planar_quadrupole_mode, integral_planar_quadrupole_mode_sq]
  simp [integral_const, smul_eq_mul, μ, radial_circle_real_area, C, e, A]
  ring

private theorem integral_sin_double_angle_sq :
    (∫ θ in (0 : ℝ)..2 * Real.pi, Real.sin (2 * θ) ^ 2) = Real.pi := by
  have hSin : Continuous (fun θ : ℝ => Real.sin (2 * θ) ^ 2) := by fun_prop
  have hCos : Continuous (fun θ : ℝ => Real.cos (2 * θ) ^ 2) := by fun_prop
  have hAdd := intervalIntegral.integral_add (hSin.intervalIntegrable (μ := volume) 0 (2 * Real.pi))
    (hCos.intervalIntegrable (μ := volume) 0 (2 * Real.pi))
  rw [show (fun θ : ℝ => Real.sin (2 * θ) ^ 2 + Real.cos (2 * θ) ^ 2) = (fun _ => 1)
    from funext fun θ => Real.sin_sq_add_cos_sq (2 * θ), integral_cos_double_angle_sq_full_turn] at hAdd
  simp [intervalIntegral.integral_const, smul_eq_mul] at hAdd
  linarith

/-- On the original unit-speed angle line, the exact derivative energy is a squared sine moment. -/
theorem integral_normalized_planar_quadrupole_angular_deriv_sq (t : ℝ) :
    (∫ θ in (0 : ℝ)..2 * Real.pi, deriv (normalizedPlanarQuadrupoleAngularHeight t) θ ^ 2) =
      4 * Real.pi * (planarQuadrupoleNormalization t * t) ^ 2 := by
  have hEq (θ : ℝ) :
      deriv (normalizedPlanarQuadrupoleAngularHeight t) θ ^ 2 =
        (4 * (planarQuadrupoleNormalization t * t) ^ 2) * Real.sin (2 * θ) ^ 2 := by
    rw [(hasDerivAt_normalized_planar_quadrupole_angular_height t θ).deriv]
    ring
  simp_rw [hEq, intervalIntegral.integral_const_mul, integral_sin_double_angle_sq]
  ring

end MathLibrary.GeometricMeasureTheory
