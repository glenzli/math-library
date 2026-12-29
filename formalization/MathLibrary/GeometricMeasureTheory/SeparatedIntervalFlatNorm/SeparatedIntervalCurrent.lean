import MathLibrary.GeometricMeasureTheory.SeparatedIntervalFlatNorm.SeparatedIntervalCoupling
import MathLibrary.GeometricMeasureTheory.AtomicFlatUnitSegment.RealScaledFlatNorm
import MathLibrary.GeometricMeasureTheory.AtomicFlatGreedyCounterexample.RealOrientedSegmentCurrent

/-! # The compact real-line current and the zero filling of the separated intervals -/

noncomputable section

namespace MathLibrary.GeometricMeasureTheory

open MeasureTheory Set
open scoped ENNReal

/-- The two densities act on an actual smooth compactly supported test. -/
theorem separated_interval_source_current_apply {a : ℝ} (ha : 1 < a) (φ : RealLineCurrentTest) :
    realSignedMeasureCurrent (separatedIntervalSource a) φ =
      2 * (∫ x in Icc (0 : ℝ) 1, φ x) - ∫ x in Icc a (a + 1), φ x := by
  rw [real_signed_measure_current_apply, separated_interval_source_test_integral ha]

theorem separated_interval_source_current_mass {a : ℝ} (ha : 1 < a) :
    realLineCurrentMass (realSignedMeasureCurrent (separatedIntervalSource a)) = 3 := by
  rw [real_signed_measure_current_mass, separated_interval_source_mass ha]

theorem separated_interval_source_current_supportedIn {a : ℝ} (ha : 1 < a) :
    RealLineCurrentSupportedIn (realSignedMeasureCurrent (separatedIntervalSource a))
      (Icc 0 1 ∪ Icc a (a + 1)) :=
  real_signed_measure_current_supportedIn (separated_interval_source_compact_carrier ha).2

theorem separated_interval_source_current_isCompactFinite {a : ℝ} (ha : 1 < a) :
    IsCompactFiniteRealLineCurrent (realSignedMeasureCurrent (separatedIntervalSource a)) := by
  obtain ⟨hCompact, hNull⟩ := separated_interval_source_compact_carrier ha
  exact real_signed_measure_current_isCompactFinite hCompact hNull

/-- Leaving the entire signed source as the residual gives a genuine flat decomposition. -/
def separatedIntervalZeroFilling {a : ℝ} (ha : 1 < a) :
    RealLineFlatDecomposition (realSignedMeasureCurrent (separatedIntervalSource a)) where
  residual := realSignedMeasureCurrent (separatedIntervalSource a)
  filling := 0
  residual_finite := separated_interval_source_current_isCompactFinite ha
  filling_normal := by
    simpa only [real_segment_current_self] using real_segment_current_isCompactNormal 0 0 1
  eq_decomposition := by simp [realLineCurrentBoundary]

theorem separated_interval_zero_filling_cost {a : ℝ} (ha : 1 < a) (scale : ℝ) :
    realLineCurrentMass (separatedIntervalZeroFilling ha).residual +
      ENNReal.ofReal scale * realLineCurrentMass (separatedIntervalZeroFilling ha).filling = 3 := by
  change realLineCurrentMass (realSignedMeasureCurrent (separatedIntervalSource a)) +
    ENNReal.ofReal scale * realLineCurrentMass (0 : RealLineCurrent) = 3
  have hZero : realLineCurrentMass (0 : RealLineCurrent) = 0 := by simp [realLineCurrentMass]
  rw [separated_interval_source_current_mass ha, hZero, mul_zero, add_zero]

theorem separated_interval_flat_norm_le_three {a scale : ℝ} (ha : 1 < a) :
    realScaledFlatNorm scale (realSignedMeasureCurrent (separatedIntervalSource a)) ≤ 3 :=
  (real_scaled_flat_norm_le_of_decomposition (separatedIntervalZeroFilling ha)).trans_eq
    (separated_interval_zero_filling_cost ha scale)

end MathLibrary.GeometricMeasureTheory
