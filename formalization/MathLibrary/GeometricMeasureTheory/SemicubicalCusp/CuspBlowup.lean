import MathLibrary.GeometricMeasureTheory.SemicubicalCusp.CuspDensity
import MathLibrary.GeometricMeasureTheory.SemicubicalCusp.CuspParameterTestLimit

namespace MathLibrary.GeometricMeasureTheory

open Filter Function MeasureTheory Metric Set
open scoped ENNReal Topology

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "H₁" => Measure.hausdorffMeasure 1

/-- The blowup of the original cusp is twice the genuine Hausdorff length
of the right half-axis, as witnessed by every continuous compactly supported test.

Math Workspace anchor: h-d2b4c517e8086ac4
-/
theorem cusp_origin_test_blowup {φ : Plane → ℝ} (hφ : Continuous φ) (hCompact : HasCompactSupport φ) :
    Tendsto (fun r : ℝ => (∫ y in cuspImage, φ (r⁻¹ • y) ∂(H₁ : Measure Plane)) / r) (𝓝[>] 0)
      (𝓝 (2 * ∫ y in cuspRightAxis, φ y ∂(H₁ : Measure Plane))) := by
  let positiveLength := (H₁ : Measure Plane).restrict (cuspBranch 1 '' Icc 0 1)
  let negativeLength := (H₁ : Measure Plane).restrict (cuspBranch (-1) '' Icc 0 1)
  letI : IsFiniteMeasure positiveLength := cuspBranch_length_finite (by norm_num : |(1 : ℝ)| = 1)
  letI : IsFiniteMeasure negativeLength := cuspBranch_length_finite (by norm_num : |(-1 : ℝ)| = 1)
  obtain ⟨M, hBound⟩ := hφ.bounded_above_of_compact_support hCompact
  have hIntegrable (r : ℝ) (μ : Measure Plane) [IsFiniteMeasure μ] :
      Integrable (fun y => φ (r⁻¹ • y)) μ := by
    have hContinuous : Continuous (fun y : Plane => φ (r⁻¹ • y)) :=
      hφ.comp (continuous_const.smul continuous_id)
    exact (integrable_const M).mono' hContinuous.aestronglyMeasurable (ae_of_all _ fun _ => hBound _)
  have hBranch (σ : ℝ) (hσ : |σ| = 1) :
      Tendsto (fun r : ℝ => (∫ y in cuspBranch σ '' Icc 0 1, φ (r⁻¹ • y) ∂(H₁ : Measure Plane)) / r)
        (𝓝[>] 0) (𝓝 (∫ y in cuspRightAxis, φ y ∂(H₁ : Measure Plane))) := by
    rw [← integral_cuspRightAxis φ hφ]
    refine (tendsto_cusp_branch_parameter_test σ hφ hCompact).congr' ?_
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with r hr
    exact (cuspBranch_scaled_test_formula hσ hr hφ).symm
  have hSum := (hBranch 1 (by norm_num)).add (hBranch (-1) (by norm_num))
  rw [two_mul]
  refine hSum.congr' (Eventually.of_forall fun r => ?_)
  change (∫ y, φ (r⁻¹ • y) ∂positiveLength) / r + (∫ y, φ (r⁻¹ • y) ∂negativeLength) / r =
    (∫ y, φ (r⁻¹ • y) ∂((H₁ : Measure Plane).restrict cuspImage)) / r
  rw [cusp_length_add_branches, integral_add_measure (hIntegrable r positiveLength) (hIntegrable r negativeLength), add_div]

/-- Twice the right ray's physical Hausdorff measure differs from the
horizontal line's uniform Hausdorff measure, as seen on a negative unit interval.

Math Workspace anchor: h-7c188dabda5838e5
-/
theorem cusp_right_double_ne_uniform_horizontal :
    (2 : ℝ≥0∞) • (H₁ : Measure Plane).restrict cuspRightAxis ≠
      (H₁ : Measure Plane).restrict (cuspHorizontalLine : Set Plane) := by
  let B : Set Plane := cuspAxisParam '' Icc (-2) (-1)
  have hB : MeasurableSet B :=
    cuspAxisParam_isometry.isClosedEmbedding.measurableEmbedding.measurableSet_image.mpr measurableSet_Icc
  have hBLength : (H₁ : Measure Plane) B = 1 := by
    change (H₁ : Measure Plane) (cuspAxisParam '' Icc (-2) (-1)) = 1
    rw [cuspAxisParam_isometry.hausdorffMeasure_image (Or.inl zero_le_one), hausdorffMeasure_real, Real.volume_Icc]
    norm_num
  have hDisjoint : Disjoint B cuspRightAxis := by
    rw [disjoint_left]
    rintro _ ⟨s, hs, rfl⟩ ⟨t, ht, hEq⟩
    have h := cuspAxisParam_isometry.injective hEq
    have hs' : s ≤ -1 := hs.2
    have ht' : 0 ≤ t := ht
    linarith
  have hSub : B ⊆ (cuspHorizontalLine : Set Plane) := by
    rw [cuspHorizontalLine_eq_range]
    rintro _ ⟨s, _, rfl⟩
    refine ⟨s, ?_⟩
    apply PiLp.ext
    intro i
    fin_cases i <;> simp [cuspAxisParam]
  intro hMeasures
  have h := congrArg (fun μ : Measure Plane => μ B) hMeasures
  change ((2 : ℝ≥0∞) • (H₁ : Measure Plane).restrict cuspRightAxis) B =
    ((H₁ : Measure Plane).restrict (cuspHorizontalLine : Set Plane)) B at h
  rw [Measure.smul_apply, Measure.restrict_apply hB, hDisjoint.inter_eq, measure_empty, smul_zero,
    Measure.restrict_apply hB, inter_eq_left.mpr hSub, hBLength] at h
  exact zero_ne_one h

end MathLibrary.GeometricMeasureTheory
