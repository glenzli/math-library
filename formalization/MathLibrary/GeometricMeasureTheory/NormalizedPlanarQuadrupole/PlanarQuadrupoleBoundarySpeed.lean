import MathLibrary.GeometricMeasureTheory.NormalizedPlanarQuadrupole.PlanarQuadrupolePerimeterExpansion
import MathLibrary.GeometricMeasureTheory.ThreeHalfCircle.ThreeHalfCircleFibers

/-! # Derivative and speed of the actual planar quadrupole boundary curve -/

open MathLibrary.Analysis

noncomputable section

namespace MathLibrary.GeometricMeasureTheory

private abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- The actual normalized polar boundary curve, using the Euclidean unit-circle parametrization. -/
def planarQuadrupoleBoundaryCurve (t θ : ℝ) : Plane :=
  (planarQuadrupoleNormalization t * (1 + t * Real.cos (2 * θ))) • unit_circle_parametrization θ

/-- Its derivative is the sum of the angular and radial velocity vectors. -/
theorem hasDerivAt_planar_quadrupole_boundary_curve (t θ : ℝ) :
    HasDerivAt (planarQuadrupoleBoundaryCurve t)
      (planarQuadrupoleNormalization t •
        ((1 + t * Real.cos (2 * θ)) • WithLp.toLp 2 ![-Real.sin θ, Real.cos θ] +
          (t * (-Real.sin (2 * θ) * 2)) • unit_circle_parametrization θ)) θ := by
  have hDouble : HasDerivAt (fun x : ℝ => (2 : ℝ) * x) 2 θ := by
    simpa only [mul_one] using (hasDerivAt_id θ).const_mul (2 : ℝ)
  have hRadius := ((hasDerivAt_const θ (1 : ℝ)).add
    (hDouble.cos.const_mul t)).const_mul (planarQuadrupoleNormalization t)
  have hProduct := hRadius.smul (threeHalfCircle_hasDerivAt θ)
  simpa only [planarQuadrupoleBoundaryCurve, Pi.smul_apply, zero_add,
    smul_add, smul_smul] using hProduct

theorem differentiable_planar_quadrupole_boundary_curve (t : ℝ) :
    Differentiable ℝ (planarQuadrupoleBoundaryCurve t) :=
  fun θ => (hasDerivAt_planar_quadrupole_boundary_curve t θ).differentiableAt

private theorem norm_unit_circle_tangent_add_radial_sq (u v θ : ℝ) :
    ‖u • (WithLp.toLp 2 ![-Real.sin θ, Real.cos θ] : Plane) +
      v • unit_circle_parametrization θ‖ ^ 2 = u ^ 2 + v ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  change (u * (-Real.sin θ) + v * Real.cos θ) ^ 2 +
    (u * Real.cos θ + v * Real.sin θ) ^ 2 = _
  calc
    _ = (u ^ 2 + v ^ 2) * (Real.sin θ ^ 2 + Real.cos θ ^ 2) := by ring
    _ = _ := by rw [Real.sin_sq_add_cos_sq, mul_one]

/-- The Euclidean norm of the genuine tangent vector is the analytic angular speed. -/
theorem norm_deriv_planar_quadrupole_boundary_curve (t θ : ℝ) :
    ‖deriv (planarQuadrupoleBoundaryCurve t) θ‖ = planarQuadrupoleAngularSpeed t θ := by
  rw [(hasDerivAt_planar_quadrupole_boundary_curve t θ).deriv, norm_smul, Real.norm_eq_abs,
    abs_of_pos (planar_quadrupole_normalization_pos t), planarQuadrupoleAngularSpeed]
  congr 1
  rw [← Real.sqrt_sq (norm_nonneg _), norm_unit_circle_tangent_add_radial_sq]
  congr 1
  ring

/-- The actual boundary velocity is continuous on the whole real angle line. -/
theorem continuous_deriv_planar_quadrupole_boundary_curve (t : ℝ) :
    Continuous (deriv (planarQuadrupoleBoundaryCurve t)) := by
  have hCircle : Continuous unit_circle_parametrization :=
    continuous_iff_continuousAt.mpr fun θ => (threeHalfCircle_hasDerivAt θ).continuousAt
  have hTangent : Continuous (fun θ : ℝ =>
      (WithLp.toLp 2 ![-Real.sin θ, Real.cos θ] : Plane)) := by
    apply (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp
    apply continuous_pi
    intro i
    fin_cases i
    · exact Real.continuous_sin.neg
    · exact Real.continuous_cos
  have hDeriv :
      deriv (planarQuadrupoleBoundaryCurve t) = fun θ =>
        planarQuadrupoleNormalization t •
          ((1 + t * Real.cos (2 * θ)) • WithLp.toLp 2 ![-Real.sin θ, Real.cos θ] +
            (t * (-Real.sin (2 * θ) * 2)) • unit_circle_parametrization θ) :=
    funext fun θ => (hasDerivAt_planar_quadrupole_boundary_curve t θ).deriv
  rw [hDeriv]
  fun_prop

end MathLibrary.GeometricMeasureTheory
