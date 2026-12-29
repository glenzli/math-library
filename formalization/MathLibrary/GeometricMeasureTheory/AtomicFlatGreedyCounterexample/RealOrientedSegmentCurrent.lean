import MathLibrary.GeometricMeasureTheory.AtomicFlatUnitSegment.RealLineSegmentCurrent

noncomputable section

namespace MathLibrary.GeometricMeasureTheory

open Filter MeasureTheory Set
open scoped ContDiff ENNReal

/-- The oriented coefficient on the interval between the two endpoints. -/
def realSegmentDensity (a b z : ℝ) : ℝ → ℝ :=
  (Ioo (min a b) (max a b)).indicator (fun _ => if b ≤ a then z else -z)

/-- The signed coefficient measure of the oriented segment from `b` to `a`. -/
def realSegmentMeasure (a b z : ℝ) : SignedMeasure ℝ :=
  volume.withDensityᵥ (realSegmentDensity a b z)

/-- The actual real current of a straight segment from `b` to `a`, with coefficient `z`. -/
def realSegmentCurrent (a b z : ℝ) : RealLineCurrent :=
  realSignedMeasureCurrent (realSegmentMeasure a b z)

private theorem real_segment_density_integrable (a b z : ℝ) :
    Integrable (realSegmentDensity a b z) volume := by
  have hFinite : (volume : Measure ℝ) (Ioo (min a b) (max a b)) ≠ ⊤ := by
    rw [Real.volume_Ioo]
    exact ENNReal.ofReal_ne_top
  exact (integrableOn_const hFinite).integrable_indicator measurableSet_Ioo

theorem real_segment_current_apply (a b z : ℝ) (φ : RealLineCurrentTest) :
    realSegmentCurrent a b z φ =
      ∫ x in Ioo (min a b) (max a b), (if b ≤ a then z else -z) * φ x := by
  rw [realSegmentCurrent, realSegmentMeasure,
    real_signed_density_current_apply (real_segment_density_integrable a b z),
    ← integral_indicator measurableSet_Ioo]
  apply integral_congr_ae
  refine Eventually.of_forall fun x => ?_
  by_cases hx : x ∈ Ioo (min a b) (max a b) <;> simp [realSegmentDensity, hx, mul_comm]

/-- Degenerate segments vanish as actual continuous linear functionals. -/
theorem real_segment_current_self (a z : ℝ) : realSegmentCurrent a a z = 0 := by
  ext φ
  simp [real_segment_current_apply]

/-- The test mass of the segment is its Euclidean length times the absolute coefficient. -/
theorem real_segment_current_mass (a b z : ℝ) :
    realLineCurrentMass (realSegmentCurrent a b z) = ENNReal.ofReal (|z| * dist a b) := by
  rw [realSegmentCurrent, real_signed_measure_current_mass, realSegmentMeasure,
    bv_signed_totalVariation_withDensity_univ (real_segment_density_integrable a b z)]
  congr 1
  have hAbs (x : ℝ) : |realSegmentDensity a b z x| =
      (Ioo (min a b) (max a b)).indicator (fun _ => |z|) x := by
    by_cases hx : x ∈ Ioo (min a b) (max a b)
    · simp only [realSegmentDensity, indicator_of_mem hx]
      split <;> simp
    · simp only [realSegmentDensity, indicator_of_notMem hx, abs_zero]
  have hLen : max a b - min a b = dist a b := by
    rw [Real.dist_eq]
    by_cases h : b ≤ a
    · rw [max_eq_left h, min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
    · have hab : a ≤ b := (lt_of_not_ge h).le
      rw [max_eq_right hab, min_eq_left hab, abs_sub_comm a b, abs_of_nonneg (sub_nonneg.mpr hab)]
  simp_rw [hAbs]
  rw [integral_indicator_const _ measurableSet_Ioo, smul_eq_mul, measureReal_def,
    Real.volume_Ioo, hLen, ENNReal.toReal_ofReal dist_nonneg, mul_comm]

/-- Its genuine boundary evaluates a test at the endpoint minus the starting point. -/
theorem real_segment_current_boundary_apply (a b z : ℝ) (φ : RealLineCurrentTest) :
    realLineCurrentBoundary (realSegmentCurrent a b z) φ = z * (φ a - φ b) := by
  change realSegmentCurrent a b z (realLineTestDeriv φ) = _
  rw [real_segment_current_apply]
  simp_rw [realLineTestDeriv_apply]
  rw [integral_const_mul, integral_Ioo_deriv_eq_endpoints
    ((min_le_left a b).trans (le_max_left a b)) (φ.contDiff.of_le (by simp))]
  by_cases h : b ≤ a
  · rw [if_pos h, max_eq_left h, min_eq_right h]
  · have hab : a ≤ b := (lt_of_not_ge h).le
    rw [if_neg h, max_eq_right hab, min_eq_left hab]
    ring

theorem real_segment_current_boundary_signed_measure (a b z : ℝ) :
    realLineCurrentBoundary (realSegmentCurrent a b z) =
      realSignedMeasureCurrent (z • realLineDiracSignedMeasure a - z • realLineDiracSignedMeasure b) := by
  ext φ
  rw [real_segment_current_boundary_apply, real_signed_measure_current_sub,
    real_signed_measure_current_smul, real_signed_measure_current_smul, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.smul_apply, smul_eq_mul, smul_eq_mul]
  change z * (φ a - φ b) = z * realLinePointCurrent a φ - z * realLinePointCurrent b φ
  rw [real_line_point_current_apply, real_line_point_current_apply, mul_sub]

theorem real_segment_current_supportedIn (a b z : ℝ) :
    RealLineCurrentSupportedIn (realSegmentCurrent a b z) (Icc (min a b) (max a b)) := by
  intro φ hφ
  rw [real_segment_current_apply, ← integral_indicator measurableSet_Ioo]
  have hZero (x : ℝ) :
      (Ioo (min a b) (max a b)).indicator (fun x => (if b ≤ a then z else -z) * φ x) x = 0 := by
    by_cases hx : x ∈ Ioo (min a b) (max a b)
    · rw [indicator_of_mem hx, real_test_eq_zero_of_support_disjoint hφ ⟨hx.1.le, hx.2.le⟩, mul_zero]
    · exact indicator_of_notMem hx _
  simp only [hZero, integral_zero]

theorem real_segment_current_isCompactNormal (a b z : ℝ) :
    IsCompactNormalRealLineCurrent (realSegmentCurrent a b z) := by
  refine ⟨⟨⟨Icc (min a b) (max a b), isCompact_Icc, real_segment_current_supportedIn a b z⟩, ?_⟩, ?_⟩
  · rw [real_segment_current_mass]
    exact ENNReal.ofReal_ne_top
  · rw [real_segment_current_boundary_signed_measure, real_signed_measure_current_mass]
    exact (real_signed_totalVariation_isFinite _).measure_univ_lt_top.ne

/-- Addition commutes with the boundary on the actual test space. -/
theorem real_line_current_boundary_add (S T : RealLineCurrent) :
    realLineCurrentBoundary (S + T) = realLineCurrentBoundary S + realLineCurrentBoundary T := by
  ext φ
  rfl

theorem real_line_current_mass_add_le (S T : RealLineCurrent) :
    realLineCurrentMass (S + T) ≤ realLineCurrentMass S + realLineCurrentMass T := by
  refine iSup_le fun φ => ?_
  rw [ContinuousLinearMap.add_apply]
  calc
    ENNReal.ofReal |S φ.val + T φ.val| ≤ ENNReal.ofReal (|S φ.val| + |T φ.val|) :=
      ENNReal.ofReal_le_ofReal (abs_add_le _ _)
    _ = ENNReal.ofReal |S φ.val| + ENNReal.ofReal |T φ.val| :=
      ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)
    _ ≤ _ := add_le_add (realLineCurrent_test_le_mass S φ.val φ.property)
      (realLineCurrent_test_le_mass T φ.val φ.property)

/-- The sum of two genuine compact normal line currents remains compact and normal. -/
theorem real_line_current_add_isCompactNormal {S T : RealLineCurrent}
    (hS : IsCompactNormalRealLineCurrent S) (hT : IsCompactNormalRealLineCurrent T) :
    IsCompactNormalRealLineCurrent (S + T) := by
  obtain ⟨K, hK, hSk⟩ := hS.1.1
  obtain ⟨L, hL, hTl⟩ := hT.1.1
  refine ⟨⟨⟨K ∪ L, hK.union hL, ?_⟩, ?_⟩, ?_⟩
  · intro φ hφ
    rw [ContinuousLinearMap.add_apply, hSk φ (hφ.mono_right subset_union_left),
      hTl φ (hφ.mono_right subset_union_right), add_zero]
  · exact (lt_of_le_of_lt (real_line_current_mass_add_le S T)
      (ENNReal.add_lt_top.mpr ⟨hS.1.2.lt_top, hT.1.2.lt_top⟩)).ne
  · rw [real_line_current_boundary_add]
    exact (lt_of_le_of_lt (real_line_current_mass_add_le _ _)
      (ENNReal.add_lt_top.mpr ⟨hS.2.lt_top, hT.2.lt_top⟩)).ne

end MathLibrary.GeometricMeasureTheory
