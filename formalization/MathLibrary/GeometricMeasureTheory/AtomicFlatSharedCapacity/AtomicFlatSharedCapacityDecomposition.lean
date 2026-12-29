import MathLibrary.GeometricMeasureTheory.AtomicFlatSharedCapacity.AtomicFlatSharedCapacity
import MathLibrary.GeometricMeasureTheory.AtomicFlatGreedyCounterexample.RealOrientedSegmentCurrent
import MathLibrary.GeometricMeasureTheory.AtomicFlatUnitSegment.RealScaledFlatNorm

/-! # The flat decomposition that saturates the shared supply -/

open Set
open scoped ENNReal

namespace MathLibrary.GeometricMeasureTheory

private theorem atomic_shared_capacity_remaining_mass :
    realLineCurrentMass (-realLinePointCurrent (3 / 5)) = 1 := by
  calc
    _ = realLineCurrentMass (realLinePointCurrent (3 / 5)) := by
      simp only [realLineCurrentMass, ContinuousLinearMap.neg_apply, abs_neg]
    _ = 1 := real_line_point_current_mass (3 / 5)

private theorem atomic_shared_capacity_remaining_finite :
    IsCompactFiniteRealLineCurrent (-realLinePointCurrent (3 / 5)) := by
  refine ⟨⟨{3 / 5}, isCompact_singleton, ?_⟩, ?_⟩
  · intro φ hφ
    rw [ContinuousLinearMap.neg_apply, real_line_point_current_apply,
      real_test_eq_zero_of_support_disjoint hφ (mem_singleton _), neg_zero]
  · rw [atomic_shared_capacity_remaining_mass]
    exact ENNReal.one_ne_top

/-- The closer demand uses the entire positive unit and the farther demand remains in the residual. -/
noncomputable def atomicSharedCapacityDecomposition :
    RealLineFlatDecomposition (realSignedMeasureCurrent atomicSharedCapacitySource) where
  residual := -realLinePointCurrent (3 / 5)
  filling := realSegmentCurrent 0 (2 / 5) 1
  residual_finite := atomic_shared_capacity_remaining_finite
  filling_normal := real_segment_current_isCompactNormal 0 (2 / 5) 1
  eq_decomposition := by
    apply ContinuousLinearMap.ext
    intro φ
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.neg_apply,
      real_line_point_current_apply, real_segment_current_boundary_apply, one_mul,
      real_signed_measure_current_apply, atomic_shared_capacity_source_test_integral]
    ring

theorem atomic_shared_capacity_flat_norm_le_seven_fifths :
    realScaledFlatNorm 1 (realSignedMeasureCurrent atomicSharedCapacitySource) ≤ ENNReal.ofReal (7 / 5) := by
  refine (real_scaled_flat_norm_le_of_decomposition atomicSharedCapacityDecomposition).trans ?_
  change realLineCurrentMass (-realLinePointCurrent (3 / 5)) +
    ENNReal.ofReal 1 * realLineCurrentMass (realSegmentCurrent 0 (2 / 5) 1) ≤ _
  have hDistance : dist (0 : ℝ) (2 / 5) = 2 / 5 := by norm_num [Real.dist_eq]
  rw [atomic_shared_capacity_remaining_mass, real_segment_current_mass, hDistance, abs_one,
    ENNReal.ofReal_one, one_mul, one_mul]
  have hCost : (1 : ℝ≥0∞) + ENNReal.ofReal (2 / 5) = ENNReal.ofReal (7 / 5) := by
    rw [show (7 / 5 : ℝ) = 1 + 2 / 5 by norm_num,
      ENNReal.ofReal_add (by norm_num) (by norm_num), ENNReal.ofReal_one]
  exact hCost.le

end MathLibrary.GeometricMeasureTheory
