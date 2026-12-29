import MathLibrary.GeometricMeasureTheory.ShortIntervalCumulativeExample.ShortIntervalCumulativeExampleMeasures
import MathLibrary.GeometricMeasureTheory.AtomicFlatUnitSegment.RealScaledFlatNorm
import MathLibrary.GeometricMeasureTheory.AtomicFlatGreedyCounterexample.RealOrientedSegmentCurrent

/-! # The real currents of the cumulative-formula example -/

noncomputable section

namespace MathLibrary.GeometricMeasureTheory

open MeasureTheory Set
open scoped ENNReal

theorem short_cumulative_example_source_current_apply (φ : RealLineCurrentTest) :
    realSignedMeasureCurrent shortCumulativeExampleSource φ = (1 / 2 : ℝ) * φ 0 + (1 / 2) * φ 2 - φ 1 := by
  rw [real_signed_measure_current_apply, short_cumulative_example_test_integral]

theorem long_cumulative_example_source_current_apply (φ : RealLineCurrentTest) :
    realSignedMeasureCurrent longCumulativeExampleSource φ = φ 0 - φ 10 := by
  rw [real_signed_measure_current_apply, long_cumulative_example_test_integral]

theorem long_cumulative_example_source_current_mass :
    realLineCurrentMass (realSignedMeasureCurrent longCumulativeExampleSource) = 2 := by
  rw [real_signed_measure_current_mass, long_cumulative_example_mass]

theorem long_cumulative_example_source_current_supportedIn :
    RealLineCurrentSupportedIn (realSignedMeasureCurrent longCumulativeExampleSource) (Icc 0 10) :=
  real_signed_measure_current_supportedIn long_cumulative_example_carrier

theorem long_cumulative_example_source_current_isCompactFinite :
    IsCompactFiniteRealLineCurrent (realSignedMeasureCurrent longCumulativeExampleSource) :=
  real_signed_measure_current_isCompactFinite isCompact_Icc long_cumulative_example_carrier

/-- Leaving the separated endpoint atoms as residual gives the actual zero filling. -/
def longCumulativeExampleZeroFilling :
    RealLineFlatDecomposition (realSignedMeasureCurrent longCumulativeExampleSource) where
  residual := realSignedMeasureCurrent longCumulativeExampleSource
  filling := 0
  residual_finite := long_cumulative_example_source_current_isCompactFinite
  filling_normal := by
    simpa only [real_segment_current_self] using real_segment_current_isCompactNormal 0 0 1
  eq_decomposition := by simp [realLineCurrentBoundary]

theorem long_cumulative_example_zero_filling_cost (scale : ℝ) :
    realLineCurrentMass longCumulativeExampleZeroFilling.residual +
      ENNReal.ofReal scale * realLineCurrentMass longCumulativeExampleZeroFilling.filling = 2 := by
  change realLineCurrentMass (realSignedMeasureCurrent longCumulativeExampleSource) +
    ENNReal.ofReal scale * realLineCurrentMass (0 : RealLineCurrent) = 2
  have hZero : realLineCurrentMass (0 : RealLineCurrent) = 0 := by simp [realLineCurrentMass]
  rw [long_cumulative_example_source_current_mass, hZero, mul_zero, add_zero]

theorem long_cumulative_example_flat_norm_le_two :
    realScaledFlatNorm 1 (realSignedMeasureCurrent longCumulativeExampleSource) ≤ 2 :=
  (real_scaled_flat_norm_le_of_decomposition longCumulativeExampleZeroFilling).trans_eq
    (long_cumulative_example_zero_filling_cost 1)

end MathLibrary.GeometricMeasureTheory
