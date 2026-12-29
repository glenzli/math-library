import MathLibrary.GeometricMeasureTheory.ShortIntervalCumulativeFlatNorm.ShortIntervalCumulativeFlatNorm
import MathLibrary.GeometricMeasureTheory.ShortIntervalCumulativeExample.ShortIntervalCumulativeExampleIntegrals
import MathLibrary.GeometricMeasureTheory.ShortIntervalCumulativeExample.ShortIntervalCumulativeExampleCurrent
import MathLibrary.GeometricMeasureTheory.ShortIntervalCumulativeExample.ShortCumulativeExampleTestPairings

/-! # Two atomic examples of the cumulative integral and the flat norm -/

open MeasureTheory Set
open scoped ENNReal

namespace MathLibrary.GeometricMeasureTheory

/-- The symmetric three-atom example attains the short-interval threshold. -/
theorem short_cumulative_example_flat_norm_eq_one :
    realScaledFlatNorm 1 (realSignedMeasureCurrent shortCumulativeExampleSource) = 1 := by
  rw [real_short_interval_cumulative_flat_norm short_cumulative_example_carrier
      short_cumulative_example_zero_total (by norm_num : (0 : ℝ) < 1) (by norm_num),
    ← real_signed_cumulative_abs_integral_eq_setIntegral short_cumulative_example_carrier
      short_cumulative_example_zero_total, short_cumulative_example_abs_integral]
  norm_num

theorem short_cumulative_example_lipschitz_test_attains :
    ENNReal.ofReal (bvSignedTestIntegral shortCumulativeExampleSource shortCumulativeExampleTest) =
      realScaledFlatNorm 1 (realSignedMeasureCurrent shortCumulativeExampleSource) := by
  rw [short_cumulative_example_lipschitz_action, short_cumulative_example_flat_norm_eq_one, ENNReal.ofReal_one]

/-- Two opposite unit atoms at distance ten have the cost of leaving both atoms. -/
theorem long_cumulative_example_flat_norm_eq_two :
    realScaledFlatNorm 1 (realSignedMeasureCurrent longCumulativeExampleSource) = 2 := by
  refine le_antisymm long_cumulative_example_flat_norm_le_two ?_
  obtain ⟨φ, hUnit, hSlope, _, _, hRead⟩ := exists_long_cumulative_example_signed_test
  have hLower := ofReal_abs_real_current_apply_le_scaled_flat_norm (by norm_num : (0 : ℝ) < 1)
    (realSignedMeasureCurrent longCumulativeExampleSource) φ hUnit hSlope
  rw [real_signed_measure_current_apply, hRead] at hLower
  norm_num at hLower
  exact hLower

/-- On the carrier of length ten the flat norm is strictly smaller than the cumulative area.

Math Workspace anchor: h-870d3b372a82f1e0
-/
theorem long_cumulative_example_flat_norm_lt_cumulative :
    realScaledFlatNorm 1 (realSignedMeasureCurrent longCumulativeExampleSource) <
      ENNReal.ofReal (∫ t, |realSignedCumulative longCumulativeExampleSource t|) := by
  rw [long_cumulative_example_flat_norm_eq_two, long_cumulative_example_abs_integral]
  norm_num

end MathLibrary.GeometricMeasureTheory
