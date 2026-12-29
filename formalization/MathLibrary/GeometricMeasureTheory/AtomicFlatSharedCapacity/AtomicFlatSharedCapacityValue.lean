import MathLibrary.GeometricMeasureTheory.AtomicFlatSharedCapacity.AtomicFlatSharedCapacityDecomposition
import MathLibrary.GeometricMeasureTheory.AtomicFlatSharedCapacity.SharedCapacitySmoothFlatTest

/-! # The sharp value when the two edges share a unit of supply -/

open Set
open scoped ENNReal

namespace MathLibrary.GeometricMeasureTheory

/-- The actual current flat norm agrees with the sharp three-point pairing cost. -/
theorem atomic_shared_capacity_flat_norm_eq_seven_fifths :
    realScaledFlatNorm 1 (realSignedMeasureCurrent atomicSharedCapacitySource) = ENNReal.ofReal (7 / 5) := by
  refine le_antisymm atomic_shared_capacity_flat_norm_le_seven_fifths ?_
  apply ofReal_le_real_scaled_flat_norm_of_approximating_tests (by norm_num : (0 : ℝ) < 1)
  intro ε hε
  obtain ⟨f, hSmooth, hCompact, hUnit, hSlope, _, hNear⟩ :=
    exists_smooth_real_flat_test_for_shared_capacity hε
  let φ : RealLineCurrentTest := ⟨f, hSmooth, hCompact, subset_univ _⟩
  refine ⟨φ, hUnit, hSlope, ?_⟩
  rw [real_signed_measure_current_apply, atomic_shared_capacity_source_test_integral]
  exact hNear

end MathLibrary.GeometricMeasureTheory
