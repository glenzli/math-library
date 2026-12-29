import MathLibrary.GeometricMeasureTheory.LongIntervalAtomicFlatNorm.LongIntervalAtomicCurrent
import MathLibrary.GeometricMeasureTheory.LongIntervalAtomicFlatNorm.LongIntervalAtomicPairing
import MathLibrary.GeometricMeasureTheory.LongIntervalAtomicFlatNorm.LongIntervalAtomicSmoothTest

/-! # The actual flat norm of the long-interval example -/

open MeasureTheory Set
open scoped ENNReal

namespace MathLibrary.GeometricMeasureTheory

/-- The short-edge filling and bounded smooth tests give the actual flat norm.

Math Workspace anchor: h-afe55cdec2fd398f
-/
theorem long_interval_atomic_flat_norm_eq_five_halves :
    realScaledFlatNorm 1 (realSignedMeasureCurrent longIntervalAtomicSource) = ENNReal.ofReal (5 / 2) := by
  refine le_antisymm long_interval_atomic_flat_norm_le_five_halves ?_
  apply ofReal_le_real_scaled_flat_norm_of_approximating_tests (by norm_num : (0 : ℝ) < 1)
  intro ε hε
  obtain ⟨f, hSmooth, hCompact, hUnit, hSlope, _, _, hNear⟩ :=
    exists_smooth_real_flat_test_for_long_atomic_interval hε
  let φ : RealLineCurrentTest := ⟨f, hSmooth, hCompact, subset_univ _⟩
  refine ⟨φ, hUnit, hSlope, ?_⟩
  rw [long_interval_atomic_source_current_apply]
  change 5 / 2 - ε ≤ f 0 + f 9 - f (19 / 2) - f 20
  exact hNear

theorem long_interval_atomic_flat_norm_lt_cumulative_area :
    realScaledFlatNorm 1 (realSignedMeasureCurrent longIntervalAtomicSource) <
      ENNReal.ofReal (∫ t : ℝ, |longIntervalAtomicCumulative t|) := by
  rw [long_interval_atomic_flat_norm_eq_five_halves, long_interval_atomic_cumulative_integral]
  exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0 : ℝ) < 41 / 2)).2 (by norm_num)

/-- Math Workspace anchor: h-a730d2466bd00b17
-/
theorem long_interval_atomic_flat_norm_lt_clipped_sorted_cost :
    realScaledFlatNorm 1 (realSignedMeasureCurrent longIntervalAtomicSource) <
      ENNReal.ofReal longIntervalSortedClippedCost := by
  rw [long_interval_atomic_flat_norm_eq_five_halves, long_interval_sorted_clipped_cost]
  exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0 : ℝ) < 4)).2 (by norm_num)

end MathLibrary.GeometricMeasureTheory
