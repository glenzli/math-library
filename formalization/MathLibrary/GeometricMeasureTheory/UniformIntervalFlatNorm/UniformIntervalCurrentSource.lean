import MathLibrary.GeometricMeasureTheory.AtomicFlatUnitSegment.RealLineSegmentCurrent
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # The signed measure and cumulative difference of the uniform interval example -/

open MeasureTheory Set
open scoped ENNReal

namespace MathLibrary.GeometricMeasureTheory

/-- Lebesgue measure restricted to the closed unit interval. -/
noncomputable def uniformUnitIntervalMeasure : Measure ℝ :=
  volume.restrict (Icc 0 1)

private instance : IsFiniteMeasure uniformUnitIntervalMeasure := by
  constructor
  rw [uniformUnitIntervalMeasure, Measure.restrict_apply_univ, Real.volume_Icc]
  exact ENNReal.ofReal_lt_top

/-- The signed measure for uniform mass on the unit interval and a negative atom at zero. -/
noncomputable def uniformUnitIntervalSource : SignedMeasure ℝ :=
  uniformUnitIntervalMeasure.toSignedMeasure - realLineDiracSignedMeasure 0

theorem uniform_unit_interval_positive_mass : uniformUnitIntervalMeasure.real univ = 1 := by
  rw [uniformUnitIntervalMeasure, Measure.real, Measure.restrict_apply_univ,
    Real.volume_Icc, sub_zero, ENNReal.ofReal_one, ENNReal.toReal_one]

theorem uniform_unit_interval_source_total_mass : uniformUnitIntervalSource univ = 0 := by
  rw [uniformUnitIntervalSource, VectorMeasure.sub_apply,
    Measure.toSignedMeasure_apply_measurable MeasurableSet.univ, uniform_unit_interval_positive_mass,
    realLineDiracSignedMeasure, Measure.toSignedMeasure_apply_measurable MeasurableSet.univ]
  simp [Measure.real]

theorem uniform_unit_interval_source_current_apply (φ : RealLineCurrentTest) :
    realSignedMeasureCurrent uniformUnitIntervalSource φ = (∫ x in Icc (0 : ℝ) 1, φ x) - φ 0 := by
  have hDensity :
      uniformUnitIntervalMeasure.withDensityᵥ (fun _ => (1 : ℝ)) =
        uniformUnitIntervalMeasure.toSignedMeasure := by
    refine VectorMeasure.ext fun A hA => ?_
    rw [withDensityᵥ_apply (integrable_const _) hA, integral_const,
      measureReal_restrict_apply_univ, Measure.toSignedMeasure_apply_measurable hA, smul_eq_mul, mul_one]
  rw [uniformUnitIntervalSource, real_signed_measure_current_sub, ContinuousLinearMap.sub_apply,
    ← hDensity, real_signed_density_current_apply (integrable_const _)]
  change (∫ x, φ x * 1 ∂uniformUnitIntervalMeasure) - realLinePointCurrent 0 φ = _
  simp only [mul_one, uniformUnitIntervalMeasure, real_line_point_current_apply]

/-- The cumulative function uses the signed-measure value of the left closed ray. -/
noncomputable def uniformUnitIntervalCumulative (t : ℝ) : ℝ :=
  uniformUnitIntervalSource (Iic t)

theorem uniform_unit_interval_cumulative_on_interval {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    uniformUnitIntervalCumulative t = t - 1 := by
  have hCut : Iic t ∩ Icc (0 : ℝ) 1 = Icc 0 t := by
    ext x
    exact ⟨fun hx => ⟨hx.2.1, hx.1⟩, fun hx => ⟨hx.2, hx.1, hx.2.trans ht.2⟩⟩
  have hMeasure : uniformUnitIntervalMeasure.real (Iic t) = t := by
    rw [uniformUnitIntervalMeasure, Measure.real, Measure.restrict_apply measurableSet_Iic, hCut]
    simpa only [sub_zero] using Real.volume_real_Icc_of_le ht.1
  have hDirac : (Measure.dirac (0 : ℝ)).real (Iic t) = 1 := by
    simp [Measure.real, ht.1]
  rw [uniformUnitIntervalCumulative, uniformUnitIntervalSource, VectorMeasure.sub_apply,
    Measure.toSignedMeasure_apply_measurable measurableSet_Iic, hMeasure,
    realLineDiracSignedMeasure, Measure.toSignedMeasure_apply_measurable measurableSet_Iic, hDirac]

/-- The absolute cumulative difference has area one half on the unit interval. -/
theorem uniform_unit_interval_cumulative_integral :
    (∫ t in Icc (0 : ℝ) 1, |uniformUnitIntervalCumulative t|) = 1 / 2 := by
  calc
    _ = ∫ t in Icc (0 : ℝ) 1, 1 - t := by
      apply setIntegral_congr_fun measurableSet_Icc
      intro t ht
      change |uniformUnitIntervalCumulative t| = 1 - t
      rw [uniform_unit_interval_cumulative_on_interval ht, abs_of_nonpos (sub_nonpos.mpr ht.2)]
      ring
    _ = ∫ t in (0 : ℝ)..1, 1 - t := by
      rw [intervalIntegral.integral_of_le zero_le_one, integral_Icc_eq_integral_Ioc]
    _ = _ := by
      have hOne : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume 0 1 :=
        continuous_const.intervalIntegrable _ _
      have hId : IntervalIntegrable (fun t : ℝ => t) volume 0 1 :=
        continuous_id.intervalIntegrable _ _
      rw [intervalIntegral.integral_sub hOne hId, intervalIntegral.integral_const, integral_id]
      norm_num

end MathLibrary.GeometricMeasureTheory
