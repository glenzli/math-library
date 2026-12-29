import MathLibrary.GeometricMeasureTheory.AtomicFlatFourPoint.AtomicFlatFourPointCertificate
import MathLibrary.GeometricMeasureTheory.AtomicFlatUnitSegment.RealLineSegmentCurrent
import MathLibrary.GeometricMeasureTheory.AtomicFlatUnitSegment.RealScaledFlatNorm

/-! # The current attaining the four-point upper bound -/

open Set
open scoped ENNReal

namespace MathLibrary.GeometricMeasureTheory

/-- The two remaining points, after the unit current moves from 1 to 0. -/
noncomputable def atomicFourPointRemainingCurrent : RealLineCurrent :=
  realLinePointCurrent 4 - realLinePointCurrent 10

theorem atomic_four_point_remaining_supported :
    RealLineCurrentSupportedIn atomicFourPointRemainingCurrent ({4, 10} : Set ℝ) := by
  intro φ hφ
  simp only [atomicFourPointRemainingCurrent, ContinuousLinearMap.sub_apply,
    real_line_point_current_apply]
  have hFour : (4 : ℝ) ∈ ({4, 10} : Set ℝ) := by simp
  have hTen : (10 : ℝ) ∈ ({4, 10} : Set ℝ) := by simp
  rw [real_test_eq_zero_of_support_disjoint hφ hFour,
    real_test_eq_zero_of_support_disjoint hφ hTen, sub_self]

theorem atomic_four_point_remaining_mass_le :
    realLineCurrentMass atomicFourPointRemainingCurrent ≤ ENNReal.ofReal 2 := by
  unfold realLineCurrentMass
  refine iSup_le fun φ => ENNReal.ofReal_le_ofReal ?_
  rw [atomicFourPointRemainingCurrent, ContinuousLinearMap.sub_apply,
    real_line_point_current_apply, real_line_point_current_apply, sub_eq_add_neg]
  calc
    _ ≤ |φ.val 4| + |φ.val 10| := by simpa only [abs_neg] using abs_add_le (φ.val 4) (-φ.val 10)
    _ ≤ 2 := by linarith [φ.property 4, φ.property 10]

/-- The matching edge from 1 to 0, with its actual residual zero current. -/
noncomputable def atomicFourPointDecomposition :
    RealLineFlatDecomposition (realSignedMeasureCurrent atomicFourPointSource) where
  residual := atomicFourPointRemainingCurrent
  filling := realUnitSegmentCurrent 1
  residual_finite := ⟨⟨{4, 10}, ((Set.finite_singleton (10 : ℝ)).insert 4).isCompact,
    atomic_four_point_remaining_supported⟩, ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    atomic_four_point_remaining_mass_le⟩
  filling_normal := real_unit_segment_current_isCompactNormal 1
  eq_decomposition := by
    apply ContinuousLinearMap.ext
    intro φ
    simp only [ContinuousLinearMap.add_apply, real_signed_measure_current_apply,
      atomic_four_point_source_test_integral, atomicFourPointRemainingCurrent,
      ContinuousLinearMap.sub_apply, real_line_point_current_apply,
      real_unit_segment_boundary_apply, one_mul]
    ring

theorem atomic_four_point_flat_norm_le_three :
    realScaledFlatNorm 1 (realSignedMeasureCurrent atomicFourPointSource) ≤ 3 := by
  refine (real_scaled_flat_norm_le_of_decomposition atomicFourPointDecomposition).trans ?_
  change realLineCurrentMass atomicFourPointRemainingCurrent +
    ENNReal.ofReal 1 * realLineCurrentMass (realUnitSegmentCurrent 1) ≤ _
  rw [real_unit_segment_current_mass, abs_one, ENNReal.ofReal_one, one_mul]
  have h := add_le_add atomic_four_point_remaining_mass_le (le_refl (1 : ℝ≥0∞))
  norm_num at h
  exact h

end MathLibrary.GeometricMeasureTheory
