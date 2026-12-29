import MathLibrary.GeometricMeasureTheory.AtomicFlatGreedyCounterexample.AtomicFlatGreedyDecomposition
import MathLibrary.GeometricMeasureTheory.AtomicFlatGreedyCounterexample.AtomicFlatGreedyPairing
import MathLibrary.GeometricMeasureTheory.AtomicFlatGreedyCounterexample.GreedySmoothFlatTest

/-! # Exact flat norm and the failure of closest-first pairing -/

open Set
open scoped ENNReal

namespace MathLibrary.GeometricMeasureTheory

/-- The flat norm minimizes over all compact normal real-line fillings.

Math Workspace anchor: h-33523c660b264122
-/
theorem atomic_greedy_flat_norm_eq_seven_tenths :
    realScaledFlatNorm 1 (realSignedMeasureCurrent atomicGreedySource) = ENNReal.ofReal (7 / 10) := by
  refine le_antisymm atomic_greedy_flat_norm_le_seven_tenths ?_
  apply ofReal_le_real_scaled_flat_norm_of_approximating_tests (by norm_num : (0 : ℝ) < 1)
  intro ε hε
  obtain ⟨f, hSmooth, hCompact, hUnit, hSlope, _, hNear⟩ :=
    exists_smooth_real_flat_test_for_greedy_example hε
  let φ : RealLineCurrentTest := ⟨f, hSmooth, hCompact, subset_univ _⟩
  refine ⟨φ, hUnit, hSlope, ?_⟩
  rw [real_signed_measure_current_apply, atomic_greedy_source_test_integral]
  change 7 / 10 - ε ≤ f 0 + f (3 / 5) - (f (2 / 5) + f (9 / 10))
  linarith

/-- The original bounded Lipschitz test certifies the same sharp value. -/
theorem atomic_greedy_test_attains_flat_norm :
    ENNReal.ofReal (bvSignedTestIntegral atomicGreedySource atomicGreedyTest) =
      realScaledFlatNorm 1 (realSignedMeasureCurrent atomicGreedySource) := by
  rw [atomic_greedy_certificate, atomic_greedy_flat_norm_eq_seven_tenths]

end MathLibrary.GeometricMeasureTheory
