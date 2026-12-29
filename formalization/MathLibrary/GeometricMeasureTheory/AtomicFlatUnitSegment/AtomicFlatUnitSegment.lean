import MathLibrary.GeometricMeasureTheory.AtomicFlatUnitSegment.AtomicFlatResidualMeasure
import MathLibrary.GeometricMeasureTheory.AtomicFlatUnitSegment.RealCurrentFlatTest
import MathLibrary.GeometricMeasureTheory.AtomicFlatUnitSegment.RealLineSegmentCurrent
import MathLibrary.GeometricMeasureTheory.AtomicFlatUnitSegment.RealScaledFlatNorm

/-! # The two-atom flat norm and its transport threshold -/

open Set
open scoped ENNReal

namespace MathLibrary.GeometricMeasureTheory

/-- Moving `z` units from 1 to 0 yields a genuine decomposition of `3[0] - 2[1]`. -/
noncomputable def atomicFlatDecomposition (z : ℝ) (hz : z ∈ Icc (0 : ℝ) 2) :
    RealLineFlatDecomposition (realSignedMeasureCurrent atomicFlatSource) where
  residual := realSignedMeasureCurrent (atomicFlatResidual z)
  filling := realUnitSegmentCurrent z
  residual_finite := real_signed_measure_current_isCompactFinite
    (atomic_flat_residual_finite_compact hz).2.1 (atomic_flat_residual_finite_compact hz).2.2
  filling_normal := real_unit_segment_current_isCompactNormal z
  eq_decomposition := by
    apply ContinuousLinearMap.ext
    intro φ
    simp only [ContinuousLinearMap.add_apply, real_signed_measure_current_apply,
      atomic_flat_source_test_integral, atomic_flat_residual_test_integral hz,
      real_unit_segment_boundary_apply]
    ring

theorem atomic_flat_decomposition_cost {scale z : ℝ} (hScale : 0 ≤ scale) (hz : z ∈ Icc (0 : ℝ) 2) :
    realLineCurrentMass (atomicFlatDecomposition z hz).residual +
        ENNReal.ofReal scale * realLineCurrentMass (atomicFlatDecomposition z hz).filling =
      ENNReal.ofReal (5 + (scale - 2) * z) := by
  change realLineCurrentMass (realSignedMeasureCurrent (atomicFlatResidual z)) +
    ENNReal.ofReal scale * realLineCurrentMass (realUnitSegmentCurrent z) = _
  rw [real_signed_measure_current_mass, atomic_flat_residual_mass hz,
    real_unit_segment_current_mass, abs_of_nonneg hz.1]
  have hResidual : 0 ≤ 5 - 2 * z := by linarith [hz.2]
  calc
    _ = ENNReal.ofReal (5 - 2 * z + scale * z) := by
      rw [ENNReal.ofReal_add hResidual (mul_nonneg hScale hz.1), ENNReal.ofReal_mul hScale]
    _ = _ := congrArg ENNReal.ofReal (by ring)

/-- The exact value of the infimum over all compact normal real-line fillings. -/
theorem real_scaled_flat_norm_three_zero_two_one_eq_min {scale : ℝ} (hscale : 0 < scale) :
    realScaledFlatNorm scale (realSignedMeasureCurrent atomicFlatSource) =
      ENNReal.ofReal (1 + 2 * min scale 2) := by
  refine le_antisymm ?_ ?_
  · by_cases h : scale < 2
    · have hz : (2 : ℝ) ∈ Icc 0 2 := by norm_num
      have hUpper := real_scaled_flat_norm_le_of_decomposition (scale := scale) (atomicFlatDecomposition 2 hz)
      rw [atomic_flat_decomposition_cost hscale.le hz,
        show 5 + (scale - 2) * (2 : ℝ) = 1 + 2 * scale by ring] at hUpper
      simpa only [min_eq_left h.le] using hUpper
    · have hz : (0 : ℝ) ∈ Icc 0 2 := by norm_num
      have hUpper := real_scaled_flat_norm_le_of_decomposition (scale := scale) (atomicFlatDecomposition 0 hz)
      rw [atomic_flat_decomposition_cost hscale.le hz] at hUpper
      rw [min_eq_right (le_of_not_gt h)]
      norm_num at hUpper ⊢
      exact hUpper
  · apply ofReal_le_real_scaled_flat_norm_of_approximating_tests hscale
    intro ε hε
    obtain ⟨f, hSmooth, hCompact, hUnit, hSlope, hNear⟩ :=
      exists_smooth_real_flat_test_for_three_zero_two_one hscale hε
    let φ : RealLineCurrentTest := ⟨f, hSmooth, hCompact, subset_univ _⟩
    refine ⟨φ, hUnit, hSlope, ?_⟩
    rw [real_signed_measure_current_apply, atomic_flat_source_test_integral]
    exact hNear

/-- The value in the textbook's two-piece form. Equality of the two values
at the threshold permits placing the threshold in the second piece.

Math Workspace anchor: h-6360f6c3c29f76a3
-/
theorem real_scaled_flat_norm_three_zero_two_one {scale : ℝ} (hscale : 0 < scale) :
    realScaledFlatNorm scale (realSignedMeasureCurrent atomicFlatSource) =
      ENNReal.ofReal (if scale < 2 then 1 + 2 * scale else 5) := by
  rw [real_scaled_flat_norm_three_zero_two_one_eq_min hscale]
  by_cases h : scale < 2
  · simp only [h, if_true, min_eq_left h.le]
  · rw [if_neg h, min_eq_right (le_of_not_gt h)]
    norm_num

/-- At the threshold, every feasible transport amount attains the infimum
with its actual residual and oriented interval current. -/
theorem atomic_flat_two_every_feasible_decomposition_optimal {z : ℝ} (hz : z ∈ Icc (0 : ℝ) 2) :
    realLineCurrentMass (atomicFlatDecomposition z hz).residual +
        ENNReal.ofReal 2 * realLineCurrentMass (atomicFlatDecomposition z hz).filling =
      realScaledFlatNorm 2 (realSignedMeasureCurrent atomicFlatSource) := by
  rw [atomic_flat_decomposition_cost (by norm_num : (0 : ℝ) ≤ 2) hz,
    real_scaled_flat_norm_three_zero_two_one (by norm_num : (0 : ℝ) < 2)]
  norm_num

end MathLibrary.GeometricMeasureTheory
