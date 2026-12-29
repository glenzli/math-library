import MathLibrary.GeometricMeasureTheory.AtomicFlatGreedyCounterexample.RealOrientedSegmentCurrent
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

noncomputable section

namespace MathLibrary.GeometricMeasureTheory

open Filter MeasureTheory Set
open scoped ContDiff ENNReal

/-- The density obtained by superposing the positively oriented segments from zero. -/
def uniformIntervalFillingDensity : ℝ → ℝ :=
  (Ioo (0 : ℝ) 1).indicator (fun t => 1 - t)

/-- The compactly supported signed measure representing the coefficient of the one-current. -/
def uniformIntervalFillingMeasure : SignedMeasure ℝ :=
  volume.withDensityᵥ uniformIntervalFillingDensity

def uniformIntervalFilling : RealLineCurrent := realSignedMeasureCurrent uniformIntervalFillingMeasure

private theorem uniform_interval_filling_density_integrable :
    Integrable uniformIntervalFillingDensity volume := by
  have hContinuous : Continuous (fun t : ℝ => 1 - t) := continuous_const.sub continuous_id
  have hIntegrable : IntegrableOn (fun t : ℝ => 1 - t) (Icc (0 : ℝ) 1) volume :=
    hContinuous.continuousOn.integrableOn_Icc
  exact (hIntegrable.mono_set Ioo_subset_Icc_self).integrable_indicator measurableSet_Ioo

theorem uniform_interval_filling_apply (φ : RealLineCurrentTest) :
    uniformIntervalFilling φ = ∫ x in Ioo (0 : ℝ) 1, (1 - x) * φ x := by
  rw [uniformIntervalFilling, uniformIntervalFillingMeasure,
    real_signed_density_current_apply uniform_interval_filling_density_integrable,
    ← integral_indicator measurableSet_Ioo]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ Ioo (0 : ℝ) 1 <;> simp [uniformIntervalFillingDensity, hx, mul_comm]

private theorem uniform_interval_weighted_derivative {f g : ℝ → ℝ}
    (hDeriv : ∀ x, HasDerivAt f (g x) x) (hContinuous : Continuous g) :
    (∫ x in Ioo (0 : ℝ) 1, (1 - x) * g x) = (∫ x in Icc (0 : ℝ) 1, f x) - f 0 := by
  have hWeight (x : ℝ) : HasDerivAt (fun t : ℝ => 1 - t) (-1 : ℝ) x := by
    simpa only [zero_sub] using (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)
  have hParts := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (u := fun x : ℝ => 1 - x) (v := f) (u' := fun _ => (-1 : ℝ)) (v' := g)
    (a := 0) (b := 1) (fun x _ => hWeight x) (fun x _ => hDeriv x)
    (continuous_const.intervalIntegrable _ _) (hContinuous.intervalIntegrable _ _)
  rw [restrict_Ioo_eq_restrict_Ioc, ← intervalIntegral.integral_of_le zero_le_one, hParts]
  simp only [sub_self, zero_mul, sub_zero, one_mul, zero_sub, neg_one_mul,
    intervalIntegral.integral_neg, sub_neg_eq_add]
  rw [intervalIntegral.integral_of_le zero_le_one, restrict_Ioc_eq_restrict_Icc]
  abel

/-- The exact mass of the positively oriented averaged segments. -/
theorem uniform_interval_filling_mass :
    realLineCurrentMass uniformIntervalFilling = ENNReal.ofReal (1 / 2) := by
  rw [uniformIntervalFilling, real_signed_measure_current_mass, uniformIntervalFillingMeasure,
    bv_signed_totalVariation_withDensity_univ uniform_interval_filling_density_integrable]
  have hAbs (x : ℝ) : |uniformIntervalFillingDensity x| = uniformIntervalFillingDensity x := by
    apply abs_of_nonneg
    by_cases hx : x ∈ Ioo (0 : ℝ) 1
    · rw [uniformIntervalFillingDensity, indicator_of_mem hx]
      exact sub_nonneg.mpr hx.2.le
    · rw [uniformIntervalFillingDensity, indicator_of_notMem hx]
  simp_rw [hAbs]
  rw [uniformIntervalFillingDensity, integral_indicator measurableSet_Ioo]
  have hId : (∫ x in Ioo (0 : ℝ) 1, 1 - x) = ∫ x in Icc (0 : ℝ) 1, x := by
    simpa only [mul_one, sub_zero] using uniform_interval_weighted_derivative
      (f := fun x : ℝ => x) (g := fun _ => 1) hasDerivAt_id continuous_const
  rw [hId, ← restrict_Ioc_eq_restrict_Icc, ← intervalIntegral.integral_of_le zero_le_one, integral_id]
  norm_num

/-- The actual boundary is the uniform measure on the unit interval less the point at zero. -/
theorem uniform_interval_filling_boundary_apply (φ : RealLineCurrentTest) :
    realLineCurrentBoundary uniformIntervalFilling φ = (∫ x in Icc (0 : ℝ) 1, φ x) - φ 0 := by
  change uniformIntervalFilling (realLineTestDeriv φ) = _
  rw [uniform_interval_filling_apply]
  simp_rw [realLineTestDeriv_apply]
  exact uniform_interval_weighted_derivative
    (fun _ => (φ.contDiff.differentiable (by simp)).differentiableAt.hasDerivAt)
    (φ.contDiff.continuous_deriv (by simp))

theorem uniform_interval_filling_supportedIn :
    RealLineCurrentSupportedIn uniformIntervalFilling (Icc 0 1) := by
  intro φ hφ
  rw [uniform_interval_filling_apply, ← integral_indicator measurableSet_Ioo]
  have hZero (x : ℝ) : (Ioo (0 : ℝ) 1).indicator (fun t => (1 - t) * φ t) x = 0 := by
    by_cases hx : x ∈ Ioo (0 : ℝ) 1
    · rw [indicator_of_mem hx, real_test_eq_zero_of_support_disjoint hφ ⟨hx.1.le, hx.2.le⟩, mul_zero]
    · exact indicator_of_notMem hx _
  simp only [hZero, integral_zero]

private theorem uniform_interval_filling_boundary_mass_le :
    realLineCurrentMass (realLineCurrentBoundary uniformIntervalFilling) ≤ ENNReal.ofReal 2 := by
  refine iSup_le fun φ => ENNReal.ofReal_le_ofReal ?_
  rw [uniform_interval_filling_boundary_apply]
  have hVol : (volume : Measure ℝ) (Icc (0 : ℝ) 1) = 1 := by rw [Real.volume_Icc]; norm_num
  have hConst : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Icc (0 : ℝ) 1) volume :=
    integrableOn_const (hVol.trans_ne ENNReal.one_ne_top)
  have hInt : IntegrableOn (φ.val : ℝ → ℝ) (Icc (0 : ℝ) 1) volume :=
    φ.val.contDiff.continuous.continuousOn.integrableOn_Icc
  have hOne : (∫ _ in Icc (0 : ℝ) 1, (1 : ℝ)) = 1 := by
    rw [integral_const, measureReal_restrict_apply_univ, measureReal_def, hVol, ENNReal.toReal_one, one_smul]
  have hAvg : |∫ x in Icc (0 : ℝ) 1, φ.val x| ≤ 1 :=
    (abs_integral_le_integral_abs.trans (integral_mono hInt.abs hConst φ.property)).trans_eq hOne
  have hPair := abs_add_le (∫ x in Icc (0 : ℝ) 1, φ.val x) (-φ.val 0)
  rw [← sub_eq_add_neg, abs_neg] at hPair
  exact hPair.trans (by linarith [φ.property 0])

theorem uniform_interval_filling_isCompactNormal : IsCompactNormalRealLineCurrent uniformIntervalFilling := by
  refine ⟨⟨⟨Icc 0 1, isCompact_Icc, uniform_interval_filling_supportedIn⟩, ?_⟩, ?_⟩
  · rw [uniform_interval_filling_mass]
    exact ENNReal.ofReal_ne_top
  · exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top uniform_interval_filling_boundary_mass_le

/-- Averaging the actual segments from `0` to `x` gives the same current action.

Math Workspace anchor: h-7834b90dcdb1f036
-/
theorem uniform_interval_filling_average (φ : RealLineCurrentTest) :
    uniformIntervalFilling φ = ∫ x in Icc (0 : ℝ) 1, realSegmentCurrent x 0 1 φ := by
  let F (x : ℝ) : ℝ := ∫ t in (0 : ℝ)..x, φ t
  have hF (x : ℝ) : HasDerivAt F (φ x) x :=
    (φ.contDiff.continuous.integral_hasStrictDerivAt 0 x).hasDerivAt
  have hAtZero : F 0 = 0 := intervalIntegral.integral_same
  rw [uniform_interval_filling_apply,
    uniform_interval_weighted_derivative hF φ.contDiff.continuous, hAtZero, sub_zero]
  apply setIntegral_congr_fun measurableSet_Icc
  intro x hx
  change F x = realSegmentCurrent x 0 1 φ
  rw [real_segment_current_apply, if_pos hx.1, min_eq_right hx.1, max_eq_left hx.1]
  simp only [F, one_mul]
  rw [intervalIntegral.integral_of_le hx.1, restrict_Ioo_eq_restrict_Ioc]

/-- Reversing the actual segments negates their averaged current. -/
theorem uniform_interval_filling_reverse_average (φ : RealLineCurrentTest) :
    (∫ x in Icc (0 : ℝ) 1, realSegmentCurrent 0 x 1 φ) = -uniformIntervalFilling φ := by
  rw [uniform_interval_filling_average, ← integral_neg]
  apply setIntegral_congr_fun measurableSet_Icc
  intro x hx
  change realSegmentCurrent 0 x 1 φ = -realSegmentCurrent x 0 1 φ
  rcases hx.1.eq_or_lt with hZero | hPos
  · subst x
    simp only [real_segment_current_self, ContinuousLinearMap.zero_apply, neg_zero]
  · rw [real_segment_current_apply, real_segment_current_apply, min_eq_left hPos.le,
      max_eq_right hPos.le, min_eq_right hPos.le, max_eq_left hPos.le,
      if_neg (not_le.mpr hPos), if_pos hPos.le]
    simp only [neg_one_mul, one_mul, integral_neg]

theorem uniform_interval_filling_reverse_boundary_apply (φ : RealLineCurrentTest) :
    realLineCurrentBoundary (-uniformIntervalFilling) φ = φ 0 - (∫ x in Icc (0 : ℝ) 1, φ x) := by
  change -(realLineCurrentBoundary uniformIntervalFilling φ) = _
  rw [uniform_interval_filling_boundary_apply, neg_sub]

end MathLibrary.GeometricMeasureTheory
