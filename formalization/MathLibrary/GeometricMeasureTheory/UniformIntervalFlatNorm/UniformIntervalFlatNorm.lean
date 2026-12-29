import MathLibrary.GeometricMeasureTheory.UniformIntervalFlatNorm.UniformIntervalCurrentSource
import MathLibrary.GeometricMeasureTheory.UniformIntervalFlatNorm.UniformIntervalFilling
import MathLibrary.GeometricMeasureTheory.UniformIntervalFlatNorm.UniformIntervalSmoothFlatTest
import MathLibrary.GeometricMeasureTheory.AtomicFlatUnitSegment.RealScaledFlatNorm

/-! # The scale-one flat norm of uniform interval mass minus its initial atom -/

open MeasureTheory Set
open scoped ENNReal

namespace MathLibrary.GeometricMeasureTheory

/-- The average of the segments from zero to points of the interval fills the source. -/
noncomputable def uniformUnitIntervalFlatDecomposition :
    RealLineFlatDecomposition (realSignedMeasureCurrent uniformUnitIntervalSource) where
  residual := 0
  filling := uniformIntervalFilling
  residual_finite := by
    have hZero := real_segment_current_isCompactNormal 0 0 1
    rw [real_segment_current_self] at hZero
    exact hZero.1
  filling_normal := uniform_interval_filling_isCompactNormal
  eq_decomposition := by
    apply ContinuousLinearMap.ext
    intro φ
    simp only [zero_add, uniform_interval_filling_boundary_apply, uniform_unit_interval_source_current_apply]

theorem uniform_unit_interval_flat_decomposition_cost :
    realLineCurrentMass uniformUnitIntervalFlatDecomposition.residual +
        ENNReal.ofReal 1 * realLineCurrentMass uniformUnitIntervalFlatDecomposition.filling =
      ENNReal.ofReal (1 / 2) := by
  change realLineCurrentMass (0 : RealLineCurrent) +
    ENNReal.ofReal 1 * realLineCurrentMass uniformIntervalFilling = _
  rw [uniform_interval_filling_mass, ENNReal.ofReal_one, one_mul,
    show realLineCurrentMass (0 : RealLineCurrent) = 0 by simp [realLineCurrentMass], zero_add]

theorem uniform_unit_interval_flat_norm_eq_half :
    realScaledFlatNorm 1 (realSignedMeasureCurrent uniformUnitIntervalSource) = ENNReal.ofReal (1 / 2) := by
  refine le_antisymm ?_ ?_
  · rw [← uniform_unit_interval_flat_decomposition_cost]
    exact real_scaled_flat_norm_le_of_decomposition uniformUnitIntervalFlatDecomposition
  · apply ofReal_le_real_scaled_flat_norm_of_approximating_tests (by norm_num : (0 : ℝ) < 1)
    intro ε hε
    obtain ⟨f, hSmooth, hCompact, hUnit, hSlope, hNear⟩ :=
      exists_smooth_real_flat_test_for_uniform_interval hε
    let φ : RealLineCurrentTest := ⟨f, hSmooth, hCompact, subset_univ _⟩
    refine ⟨φ, hUnit, hSlope, ?_⟩
    rw [uniform_unit_interval_source_current_apply]
    exact hNear

/-- For this signed measure the cumulative difference gives the value of the flat norm.

Math Workspace anchor: h-b31c94736972ddc9
-/
theorem uniform_unit_interval_flat_norm_eq_cumulative :
    realScaledFlatNorm 1 (realSignedMeasureCurrent uniformUnitIntervalSource) =
      ENNReal.ofReal (∫ t in Icc (0 : ℝ) 1, |uniformUnitIntervalCumulative t|) := by
  rw [uniform_unit_interval_cumulative_integral, uniform_unit_interval_flat_norm_eq_half]

end MathLibrary.GeometricMeasureTheory
