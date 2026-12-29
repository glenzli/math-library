import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace MathLibrary.GeometricMeasureTheory

/-- The Hausdorff exponent at which doubling the number of ternary cylinders
balances dividing each size by three.

Math Workspace anchor: h-4a3246c105ccae36
-/
noncomputable def cantorCriticalExponent : ℝ := Real.log 2 / Real.log 3

theorem cantor_critical_exponent_pos : 0 < cantorCriticalExponent :=
  div_pos (Real.log_pos (by norm_num)) (Real.log_pos (by norm_num))

/-- At the critical exponent, the power of three is exactly two.

Math Workspace anchor: h-4a3246c105ccae36
-/
theorem three_rpow_cantor_critical_exponent :
    (3 : ℝ) ^ cantorCriticalExponent = 2 := by
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3), cantorCriticalExponent]
  have hlog : Real.log 3 ≠ 0 := (Real.log_pos (by norm_num : (1 : ℝ) < 3)).ne'
  rw [show Real.log 3 * (Real.log 2 / Real.log 3) = Real.log 2 by field_simp]
  exact Real.exp_log (by norm_num)

end MathLibrary.GeometricMeasureTheory
