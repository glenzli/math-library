import MathLibrary.GeometricMeasureTheory.AtomicFlatUnitSegment.RealNormalCurrentMeasures

noncomputable section

namespace MathLibrary.GeometricMeasureTheory

open Filter Function MeasureTheory Set
open scoped ContDiff ENNReal

/-- The actual unit Dirac mass considered as a signed measure. -/
def realLineDiracSignedMeasure (x : ℝ) : SignedMeasure ℝ :=
  (Measure.dirac x).toSignedMeasure

/-- The zero-current at a real point. -/
def realLinePointCurrent (x : ℝ) : RealLineCurrent :=
  realSignedMeasureCurrent (realLineDiracSignedMeasure x)

private theorem real_line_dirac_signed_eq_density (x : ℝ) :
    (Measure.dirac x).withDensityᵥ (fun _ => (1 : ℝ)) = realLineDiracSignedMeasure x := by
  refine VectorMeasure.ext fun A hA => ?_
  rw [realLineDiracSignedMeasure, withDensityᵥ_apply (integrable_const _) hA, integral_const,
    measureReal_restrict_apply_univ, Measure.toSignedMeasure_apply_measurable hA, smul_eq_mul, mul_one]

theorem real_line_point_current_apply (x : ℝ) (φ : RealLineCurrentTest) :
    realLinePointCurrent x φ = φ x := by
  rw [realLinePointCurrent, ← real_line_dirac_signed_eq_density,
    real_signed_density_current_apply (integrable_const _)]
  simp

theorem real_line_point_current_mass (x : ℝ) : realLineCurrentMass (realLinePointCurrent x) = 1 := by
  rw [realLinePointCurrent, real_signed_measure_current_mass, ← real_line_dirac_signed_eq_density,
    bv_signed_totalVariation_withDensity_univ (integrable_const _)]
  simp

/-- The coefficient density for the segment oriented from one to zero. -/
def realUnitSegmentDensity (z : ℝ) : ℝ → ℝ :=
  (Ioo (0 : ℝ) 1).indicator (fun _ => -z)

def realUnitSegmentMeasure (z : ℝ) : SignedMeasure ℝ :=
  volume.withDensityᵥ (realUnitSegmentDensity z)

/-- The genuine current of a real multiple of the oriented unit segment. -/
def realUnitSegmentCurrent (z : ℝ) : RealLineCurrent :=
  realSignedMeasureCurrent (realUnitSegmentMeasure z)

private theorem real_unit_segment_density_integrable (z : ℝ) :
    Integrable (realUnitSegmentDensity z) volume := by
  have hFinite : (volume : Measure ℝ) (Ioo (0 : ℝ) 1) ≠ ⊤ := by
    rw [Real.volume_Ioo]
    exact ENNReal.ofReal_ne_top
  exact (integrableOn_const hFinite).integrable_indicator measurableSet_Ioo

theorem real_unit_segment_current_mass (z : ℝ) :
    realLineCurrentMass (realUnitSegmentCurrent z) = ENNReal.ofReal |z| := by
  rw [realUnitSegmentCurrent, real_signed_measure_current_mass, realUnitSegmentMeasure,
    bv_signed_totalVariation_withDensity_univ (real_unit_segment_density_integrable z)]
  congr 1
  have hAbs (x : ℝ) : |realUnitSegmentDensity z x| = (Ioo (0 : ℝ) 1).indicator (fun _ => |z|) x := by
    by_cases hx : x ∈ Ioo (0 : ℝ) 1 <;> simp [realUnitSegmentDensity, hx]
  simp_rw [hAbs]
  rw [integral_indicator_const _ measurableSet_Ioo, smul_eq_mul,
    measureReal_def, Real.volume_Ioo, sub_zero, ENNReal.ofReal_one, ENNReal.toReal_one, one_mul]

/-- The boundary is computed on the actual derivative of the test function. -/
theorem real_unit_segment_boundary_apply (z : ℝ) (φ : RealLineCurrentTest) :
    realLineCurrentBoundary (realUnitSegmentCurrent z) φ = z * φ 0 - z * φ 1 := by
  change realSignedMeasureCurrent (volume.withDensityᵥ (realUnitSegmentDensity z)) (realLineTestDeriv φ) = _
  rw [real_signed_density_current_apply (real_unit_segment_density_integrable z)]
  have hIntegrand (x : ℝ) :
      (realLineTestDeriv φ x) * realUnitSegmentDensity z x =
        (Ioo (0 : ℝ) 1).indicator (fun x => (-z) * deriv (φ : ℝ → ℝ) x) x := by
    rw [realLineTestDeriv_apply]
    by_cases hx : x ∈ Ioo (0 : ℝ) 1 <;> simp [realUnitSegmentDensity, hx, mul_comm]
  calc
    _ = ∫ x in Ioo (0 : ℝ) 1, (-z) * deriv (φ : ℝ → ℝ) x := by
      rw [← integral_indicator measurableSet_Ioo]
      exact integral_congr_ae (Eventually.of_forall hIntegrand)
    _ = _ := by
      rw [integral_const_mul, integral_Ioo_deriv_eq_endpoints (by norm_num : (0 : ℝ) ≤ 1)
        (φ.contDiff.of_le (by simp))]
      ring

/-- The orientation from one to zero gives positive mass at zero and negative mass at one. -/
theorem real_unit_segment_boundary_signed_measure (z : ℝ) :
    realLineCurrentBoundary (realUnitSegmentCurrent z) =
      realSignedMeasureCurrent (z • realLineDiracSignedMeasure 0 - z • realLineDiracSignedMeasure 1) := by
  ext φ
  rw [real_unit_segment_boundary_apply, real_signed_measure_current_sub,
    real_signed_measure_current_smul, real_signed_measure_current_smul, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.smul_apply, smul_eq_mul, smul_eq_mul]
  change z * φ 0 - z * φ 1 = z * realLinePointCurrent 0 φ - z * realLinePointCurrent 1 φ
  rw [real_line_point_current_apply, real_line_point_current_apply]

theorem real_unit_segment_current_supportedIn (z : ℝ) :
    RealLineCurrentSupportedIn (realUnitSegmentCurrent z) (Icc 0 1) := by
  intro φ hφ
  rw [realUnitSegmentCurrent, realUnitSegmentMeasure,
    real_signed_density_current_apply (real_unit_segment_density_integrable z)]
  have hZero (x : ℝ) : φ x * realUnitSegmentDensity z x = 0 := by
    by_cases hx : x ∈ Ioo (0 : ℝ) 1
    · rw [real_test_eq_zero_of_support_disjoint hφ ⟨hx.1.le, hx.2.le⟩, zero_mul]
    · simp [realUnitSegmentDensity, hx]
  simp [hZero]

/-- The actual segment current is compactly supported and normal. -/
theorem real_unit_segment_current_isCompactNormal (z : ℝ) :
    IsCompactNormalRealLineCurrent (realUnitSegmentCurrent z) := by
  refine ⟨⟨⟨Icc 0 1, isCompact_Icc, real_unit_segment_current_supportedIn z⟩, ?_⟩, ?_⟩
  · rw [real_unit_segment_current_mass]
    exact ENNReal.ofReal_ne_top
  · rw [real_unit_segment_boundary_signed_measure, real_signed_measure_current_mass]
    exact (real_signed_totalVariation_isFinite _).measure_univ_lt_top.ne

end MathLibrary.GeometricMeasureTheory
