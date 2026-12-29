import MathLibrary.GeometricMeasureTheory.LongIntervalAtomicFlatNorm.LongIntervalAtomicSource
import MathLibrary.GeometricMeasureTheory.AtomicFlatUnitSegment.RealScaledFlatNorm
import MathLibrary.GeometricMeasureTheory.AtomicFlatGreedyCounterexample.RealOrientedSegmentCurrent

/-! # The actual short filling and two-atom residual of the long-interval example -/

noncomputable section

namespace MathLibrary.GeometricMeasureTheory

open MeasureTheory Set
open scoped ENNReal

private theorem long_interval_signed_current_add (s t : SignedMeasure ℝ) :
    realSignedMeasureCurrent (s + t) = realSignedMeasureCurrent s + realSignedMeasureCurrent t := by
  have hNeg : realSignedMeasureCurrent (-t) = -realSignedMeasureCurrent t := by
    rw [← neg_one_smul ℝ t, real_signed_measure_current_smul, neg_one_smul]
  rw [← sub_neg_eq_add s t, real_signed_measure_current_sub, hNeg, sub_neg_eq_add]

/-- The genuine current acts by the four signed point values in the exercise. -/
theorem long_interval_atomic_source_current_apply (φ : RealLineCurrentTest) :
    realSignedMeasureCurrent longIntervalAtomicSource φ = φ 0 + φ 9 - φ (19 / 2) - φ 20 := by
  rw [longIntervalAtomicSource, real_signed_measure_current_sub, long_interval_signed_current_add,
    long_interval_signed_current_add, ContinuousLinearMap.sub_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.add_apply]
  change realLinePointCurrent 0 φ + realLinePointCurrent 9 φ -
    (realLinePointCurrent (19 / 2) φ + realLinePointCurrent 20 φ) = _
  simp only [real_line_point_current_apply]
  ring

/-- The unmatched atoms at zero and twenty as an actual signed-measure current. -/
def longIntervalAtomicResidual : RealLineCurrent :=
  realSignedMeasureCurrent (realLineDiracSignedMeasure 0 - realLineDiracSignedMeasure 20)

theorem long_interval_atomic_residual_apply (φ : RealLineCurrentTest) :
    longIntervalAtomicResidual φ = φ 0 - φ 20 := by
  rw [longIntervalAtomicResidual, real_signed_measure_current_sub, ContinuousLinearMap.sub_apply]
  change realLinePointCurrent 0 φ - realLinePointCurrent 20 φ = _
  rw [real_line_point_current_apply, real_line_point_current_apply]

theorem long_interval_atomic_residual_supportedIn :
    RealLineCurrentSupportedIn longIntervalAtomicResidual ({0, 20} : Set ℝ) := by
  intro φ hφ
  rw [long_interval_atomic_residual_apply, real_test_eq_zero_of_support_disjoint hφ (by simp),
    real_test_eq_zero_of_support_disjoint hφ (by simp), sub_self]

theorem long_interval_atomic_residual_mass_le :
    realLineCurrentMass longIntervalAtomicResidual ≤ ENNReal.ofReal 2 := by
  refine iSup_le fun φ => ENNReal.ofReal_le_ofReal ?_
  rw [long_interval_atomic_residual_apply]
  have hTriangle := abs_add_le (φ.val 0) (-φ.val 20)
  rw [← sub_eq_add_neg, abs_neg] at hTriangle
  exact hTriangle.trans (by linarith [φ.property 0, φ.property 20])

theorem long_interval_atomic_residual_isCompactFinite : IsCompactFiniteRealLineCurrent longIntervalAtomicResidual := by
  refine ⟨⟨({0, 20} : Set ℝ), isCompact_singleton.insert 0, long_interval_atomic_residual_supportedIn⟩, ?_⟩
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top long_interval_atomic_residual_mass_le

/-- Match `19/2` to `9` and leave the two far atoms as the actual residual. -/
def longIntervalAtomicFlatDecomposition :
    RealLineFlatDecomposition (realSignedMeasureCurrent longIntervalAtomicSource) where
  residual := longIntervalAtomicResidual
  filling := realSegmentCurrent 9 (19 / 2) 1
  residual_finite := long_interval_atomic_residual_isCompactFinite
  filling_normal := real_segment_current_isCompactNormal 9 (19 / 2) 1
  eq_decomposition := by
    apply ContinuousLinearMap.ext
    intro φ
    rw [ContinuousLinearMap.add_apply, long_interval_atomic_source_current_apply,
      long_interval_atomic_residual_apply, real_segment_current_boundary_apply, one_mul]
    ring

theorem long_interval_atomic_decomposition_cost_le :
    realLineCurrentMass longIntervalAtomicFlatDecomposition.residual +
      ENNReal.ofReal 1 * realLineCurrentMass longIntervalAtomicFlatDecomposition.filling ≤
    ENNReal.ofReal (5 / 2) := by
  change realLineCurrentMass longIntervalAtomicResidual +
    ENNReal.ofReal 1 * realLineCurrentMass (realSegmentCurrent 9 (19 / 2) 1) ≤ _
  have hDist : dist (9 : ℝ) (19 / 2) = 1 / 2 := by norm_num [Real.dist_eq]
  rw [real_segment_current_mass, ENNReal.ofReal_one, one_mul, abs_one, one_mul, hDist]
  calc
    _ ≤ ENNReal.ofReal 2 + ENNReal.ofReal (1 / 2) :=
      add_le_add long_interval_atomic_residual_mass_le le_rfl
    _ = _ := by
      rw [← ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      congr 1
      norm_num

theorem long_interval_atomic_flat_norm_le_five_halves :
    realScaledFlatNorm 1 (realSignedMeasureCurrent longIntervalAtomicSource) ≤ ENNReal.ofReal (5 / 2) :=
  (real_scaled_flat_norm_le_of_decomposition longIntervalAtomicFlatDecomposition).trans
    long_interval_atomic_decomposition_cost_le

end MathLibrary.GeometricMeasureTheory
