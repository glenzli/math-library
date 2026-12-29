import MathLibrary.GeometricMeasureTheory.AtomicFlatGreedyCounterexample.AtomicFlatGreedyCertificate
import MathLibrary.GeometricMeasureTheory.AtomicFlatGreedyCounterexample.RealOrientedSegmentCurrent
import MathLibrary.GeometricMeasureTheory.AtomicFlatUnitSegment.RealScaledFlatNorm

/-! # The two oriented intervals giving the optimal flat decomposition -/

open Set
open scoped ENNReal

namespace MathLibrary.GeometricMeasureTheory

private theorem zero_real_current_mass : realLineCurrentMass (0 : RealLineCurrent) = 0 := by
  simp [realLineCurrentMass]

private theorem zero_isCompactFinite_real_current : IsCompactFiniteRealLineCurrent 0 := by
  refine ⟨⟨∅, isCompact_empty, ?_⟩, ?_⟩
  · intro φ _
    simp
  · simp [zero_real_current_mass]

/-- The optimal matching uses the intervals from 2/5 to 0 and from 9/10 to 3/5. -/
noncomputable def atomicGreedyOptimalFilling : RealLineCurrent :=
  realSegmentCurrent 0 (2 / 5) 1 + realSegmentCurrent (3 / 5) (9 / 10) 1

noncomputable def atomicGreedyOptimalDecomposition :
    RealLineFlatDecomposition (realSignedMeasureCurrent atomicGreedySource) where
  residual := 0
  filling := atomicGreedyOptimalFilling
  residual_finite := zero_isCompactFinite_real_current
  filling_normal := real_line_current_add_isCompactNormal
    (real_segment_current_isCompactNormal 0 (2 / 5) 1)
    (real_segment_current_isCompactNormal (3 / 5) (9 / 10) 1)
  eq_decomposition := by
    apply ContinuousLinearMap.ext
    intro φ
    simp only [zero_add, atomicGreedyOptimalFilling, real_line_current_boundary_add,
      ContinuousLinearMap.add_apply, real_segment_current_boundary_apply, one_mul,
      real_signed_measure_current_apply, atomic_greedy_source_test_integral]
    ring

theorem atomic_greedy_optimal_filling_mass_le :
    realLineCurrentMass atomicGreedyOptimalFilling ≤ ENNReal.ofReal (7 / 10) := by
  unfold atomicGreedyOptimalFilling
  refine (real_line_current_mass_add_le _ _).trans ?_
  have hFirst : dist (0 : ℝ) (2 / 5) = 2 / 5 := by norm_num [Real.dist_eq]
  have hSecond : dist (3 / 5 : ℝ) (9 / 10) = 3 / 10 := by norm_num [Real.dist_eq]
  rw [real_segment_current_mass, real_segment_current_mass, abs_one, one_mul, one_mul,
    hFirst, hSecond, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

theorem atomic_greedy_flat_norm_le_seven_tenths :
    realScaledFlatNorm 1 (realSignedMeasureCurrent atomicGreedySource) ≤ ENNReal.ofReal (7 / 10) := by
  refine (real_scaled_flat_norm_le_of_decomposition atomicGreedyOptimalDecomposition).trans ?_
  change realLineCurrentMass (0 : RealLineCurrent) +
    ENNReal.ofReal 1 * realLineCurrentMass atomicGreedyOptimalFilling ≤ _
  rw [zero_real_current_mass, ENNReal.ofReal_one, one_mul, zero_add]
  exact atomic_greedy_optimal_filling_mass_le

end MathLibrary.GeometricMeasureTheory
