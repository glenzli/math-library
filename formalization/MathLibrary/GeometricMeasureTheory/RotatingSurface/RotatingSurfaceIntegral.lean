import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

namespace MathLibrary.GeometricMeasureTheory

open MeasureTheory

private noncomputable def ribbonPrimitive (u : ℝ) : ℝ :=
  (u * Real.sqrt (1 + u ^ 2) + Real.arsinh u) / 2

private theorem ribbonPrimitive_hasDerivAt (u : ℝ) :
    HasDerivAt ribbonPrimitive (Real.sqrt (1 + u ^ 2)) u := by
  have positive : 0 < 1 + u ^ 2 := by positivity
  have hSq : HasDerivAt (fun t : ℝ => 1 + t ^ 2) (2 * u) u := by
    simpa using ((hasDerivAt_id u).pow 2).const_add 1
  have hSqrt := hSq.sqrt (ne_of_gt positive)
  have h := (((hasDerivAt_id u).mul hSqrt).add (Real.hasDerivAt_arsinh u)).div_const 2
  convert h using 1
  dsimp
  have hNonzero := (Real.sqrt_pos.2 positive).ne'
  have hSquare := Real.sq_sqrt positive.le
  field_simp
  nlinarith only [hSquare]

/-- The exact one-dimensional integral in the rotating-ribbon area
calculation, evaluated by the elementary inverse-hyperbolic-sine primitive.

Math Workspace anchor: h-a971626f198e99a6
-/
theorem rotatingSurface_intervalIntegral :
    (∫ t in (-1 : ℝ)..1, Real.sqrt (1 + t ^ 2)) =
      Real.sqrt 2 + Real.log (1 + Real.sqrt 2) := by
  have hContinuity : Continuous (fun t : ℝ => Real.sqrt (1 + t ^ 2)) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u _ => ribbonPrimitive_hasDerivAt u) (hContinuity.intervalIntegrable _ _)]
  unfold ribbonPrimitive
  rw [Real.arsinh_neg]
  norm_num [Real.arsinh]
  ring

end MathLibrary.GeometricMeasureTheory
