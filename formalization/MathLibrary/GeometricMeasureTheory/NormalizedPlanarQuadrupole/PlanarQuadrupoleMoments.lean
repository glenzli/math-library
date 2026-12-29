import MathLibrary.GeometricMeasureTheory.NormalizedPlanarQuadrupole.PlanarQuadrupoleRadius
import MathLibrary.GeometricMeasureTheory.NormalizedPlanarQuadrupole.PlanarQuadrupoleAngularIntegral
import MathLibrary.GeometricMeasureTheory.RadialFirstHarmonic.RadialSphereCovariance
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # Quadrupole moments on the physical Euclidean unit circle -/

open MathLibrary.Analysis Metric MeasureTheory
open scoped Interval

noncomputable section

namespace MathLibrary.GeometricMeasureTheory

private abbrev Plane := EuclideanSpace ℝ (Fin 2)
private abbrev UnitCircle := sphere (0 : Plane) 1

/-- The two diagonal second moments cancel in the quadrupole average. -/
theorem integral_planar_quadrupole_mode : (∫ θ, planarQuadrupoleMode θ ∂radialSphereArea 1) = 0 := by
  have hCoord (i : Fin 2) : Continuous (fun θ : UnitCircle => θ.val i) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) i).comp continuous_subtype_val
  have hInt (i : Fin 2) : Integrable (fun θ : UnitCircle => θ.val i ^ 2) (radialSphereArea 1) :=
    ((hCoord i).pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  unfold planarQuadrupoleMode
  rw [integral_sub (hInt 0) (hInt 1)]
  simp only [pow_two, integral_radialSphereArea_coord_mul_coord, sub_self]

/-- The exact squared cosine moment over one full planar turn. -/
theorem integral_cos_double_angle_sq_full_turn :
    (∫ t in (0 : ℝ)..2 * Real.pi, (Real.cos (2 * t)) ^ 2) = Real.pi := by
  have hSin : Real.sin (4 * Real.pi) = 0 := by simpa using Real.sin_nat_mul_pi 4
  rw [intervalIntegral.integral_comp_mul_left (f := fun x : ℝ => (Real.cos x) ^ 2)
    (by norm_num : (2 : ℝ) ≠ 0), mul_zero,
    show (2 : ℝ) * (2 * Real.pi) = 4 * Real.pi by ring, integral_cos_sq, hSin, Real.sin_zero]
  simp only [smul_eq_mul, mul_zero, sub_zero, zero_add]
  ring

/-- The squared polynomial mode has the exact angle-integral value on the true unit circle. -/
theorem integral_planar_quadrupole_mode_sq :
    (∫ θ, planarQuadrupoleMode θ ^ 2 ∂radialSphereArea 1) = Real.pi := by
  have hCoord (i : Fin 2) : Continuous (fun x : Plane => x i) :=
    PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) i
  have hPolar := radial_circle_integral_param_nonneg
    (f := fun x : Plane => (x 0 ^ 2 - x 1 ^ 2) ^ 2)
    ((((hCoord 0).pow 2).sub ((hCoord 1).pow 2)).pow 2) (fun _ => sq_nonneg _)
  calc
    _ = ∫ t in (0 : ℝ)..2 * Real.pi, (Real.cos t ^ 2 - Real.sin t ^ 2) ^ 2 := hPolar
    _ = Real.pi := by simp_rw [← Real.cos_two_mul', integral_cos_double_angle_sq_full_turn]

end MathLibrary.GeometricMeasureTheory
