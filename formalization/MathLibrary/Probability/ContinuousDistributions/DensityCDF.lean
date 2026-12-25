import Mathlib.Probability.CDF
import Mathlib.Probability.Density
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace MathLibrary.Probability.ContinuousDistributions

noncomputable section

local notation "densityLaw[" f "]" => Measure.withDensity (volume : Measure ℝ) (fun x => ENNReal.ofReal (f x))

/-- A normalized nonnegative density gives a probability law on the real line itself. -/
theorem densityLaw_isProbability (f : ℝ → ℝ) (h : (∫⁻ x, ENNReal.ofReal (f x)) = 1) :
    IsProbabilityMeasure densityLaw[f] := by
  constructor
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, h]

/-- Editing a density at just one point leaves its law unchanged. -/
theorem densityLaw_eq_of_eq_off_point (f g : ℝ → ℝ) (c : ℝ) (h : ∀ x ≠ c, f x = g x) :
    densityLaw[f] = densityLaw[g] := by
  apply withDensity_congr_ae
  filter_upwards [(volume : Measure ℝ).ae_ne c] with x hx
  rw [h x hx]

/-- All choices of open or closed endpoints give the same interval probability for a density. -/
theorem densityLaw_real_intervals {f : ℝ → ℝ} (hf : Measurable f) (hn : ∀ x, 0 ≤ f x)
    {a b : ℝ} (hab : a ≤ b) :
    densityLaw[f].real (Icc a b) = (∫ x in a..b, f x) ∧
      densityLaw[f].real (Ioc a b) = (∫ x in a..b, f x) ∧
      densityLaw[f].real (Ico a b) = (∫ x in a..b, f x) ∧
      densityLaw[f].real (Ioo a b) = (∫ x in a..b, f x) := by
  rw [intervalIntegral.integral_of_le hab,
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hn) hf.aestronglyMeasurable]
  simp only [measureReal_def, withDensity_apply _ measurableSet_Icc, withDensity_apply _ measurableSet_Ioc,
    withDensity_apply _ measurableSet_Ico, withDensity_apply _ measurableSet_Ioo,
    ← restrict_Ioc_eq_restrict_Icc, restrict_Ioo_eq_restrict_Ioc, restrict_Ico_eq_restrict_Ioc, true_and]

/-- The real mass of a half-open interval is the difference between the actual CDF values. -/
theorem cdf_real_Ioc (μ : Measure ℝ) [IsProbabilityMeasure μ] {a b : ℝ} (hab : a ≤ b) :
    μ.real (Ioc a b) = cdf μ b - cdf μ a := by
  have hm : μ (Ioc a b) = (cdf μ).measure (Ioc a b) := by rw [measure_cdf]
  rw [measureReal_def, hm, StieltjesFunction.measure_Ioc,
    ENNReal.toReal_ofReal (sub_nonneg.mpr (monotone_cdf μ hab))]

/-- The CDF's left limit is the probability of the strict lower event. -/
theorem cdf_leftLim_real (μ : Measure ℝ) [IsProbabilityMeasure μ] (t : ℝ) :
    Function.leftLim (cdf μ) t = μ.real (Iio t) := by
  have hn : 0 ≤ Function.leftLim (cdf μ) t :=
    (cdf_nonneg μ (t - 1)).trans ((monotone_cdf μ).le_leftLim (by linarith))
  have hm : μ (Iio t) = (cdf μ).measure (Iio t) := by rw [measure_cdf]
  rw [measureReal_def, hm, StieltjesFunction.measure_Iio _ (tendsto_cdf_atBot μ), sub_zero,
    ENNReal.toReal_ofReal hn]

/-- The CDF is continuous at a point exactly when the law has no atom there. -/
theorem cdf_continuousAt_iff_no_point_mass (μ : Measure ℝ) [IsProbabilityMeasure μ] (t : ℝ) :
    ContinuousAt (cdf μ) t ↔ μ {t} = 0 := by
  have hm : μ {t} = (cdf μ).measure {t} := by rw [measure_cdf]
  rw [(monotone_cdf μ).continuousAt_iff_leftLim_eq_rightLim, (cdf μ).rightLim_eq,
    hm, StieltjesFunction.measure_singleton, ENNReal.ofReal_eq_zero, sub_nonpos]
  exact ⟨fun h => h.ge, fun h => le_antisymm ((monotone_cdf μ).leftLim_le le_rfl) h⟩

/-- The CDF of a density integrates the density up to the observed endpoint. -/
theorem densityLaw_cdf_eq_lintegral (f : ℝ → ℝ) [IsProbabilityMeasure densityLaw[f]] (t : ℝ) :
    cdf densityLaw[f] t = (∫⁻ x in Iic t, ENNReal.ofReal (f x)).toReal := by
  rw [cdf_eq_real, measureReal_def, withDensity_apply _ measurableSet_Iic]

theorem densityLaw_cdf_continuous (f : ℝ → ℝ) [IsProbabilityMeasure densityLaw[f]] :
    Continuous (cdf densityLaw[f]) := by
  refine continuous_iff_continuousAt.mpr fun t => ?_
  exact (cdf_continuousAt_iff_no_point_mass _ t).mpr (measure_singleton t)

/-- At a continuity point of the density, the derivative of its CDF is the density value. -/
theorem densityLaw_cdf_hasDerivAt {f : ℝ → ℝ} (hf : Integrable f) (hm : Measurable f)
    (hn : ∀ x, 0 ≤ f x) [IsProbabilityMeasure densityLaw[f]] {t : ℝ} (ht : ContinuousAt f t) :
    HasDerivAt (cdf densityLaw[f]) (f t) t := by
  have he : (fun x => cdf densityLaw[f] x) = fun x => cdf densityLaw[f] t + (∫ y in t..x, f y) := by
    funext x
    rcases le_total t x with h | h
    · have he := (cdf_real_Ioc densityLaw[f] h).symm.trans (densityLaw_real_intervals hm hn h).2.1
      linarith
    · have he := (cdf_real_Ioc densityLaw[f] h).symm.trans (densityLaw_real_intervals hm hn h).2.1
      rw [intervalIntegral.integral_symm x t]
      linarith
  have hd : HasDerivAt (fun x => ∫ y in t..x, f y) (f t) t :=
    intervalIntegral.integral_hasDerivAt_right hf.intervalIntegrable hm.stronglyMeasurable.stronglyMeasurableAtFilter ht
  change HasDerivAt (fun x => cdf densityLaw[f] x) (f t) t
  rw [he]
  exact hd.const_add _

/-- A deterministic waiting time has a step distribution, with its jump at the waiting time. -/
theorem deterministicTime_cdf (c t : ℝ) :
    cdf (Measure.dirac c) t = if c ≤ t then 1 else 0 := by
  rw [cdf_eq_real, measureReal_def, Measure.dirac_apply' _ measurableSet_Iic]
  by_cases h : c ≤ t <;> simp [h]

/-- The unit atom of a deterministic waiting time precludes a Lebesgue density. -/
theorem deterministicTime_no_density (c : ℝ) (f : ℝ → ℝ) :
    Measure.dirac c ≠ densityLaw[f] := by
  intro h
  have hc : (Measure.dirac c) {c} = 1 := by simp
  rw [h, measure_singleton] at hc
  exact zero_ne_one hc

end

end MathLibrary.Probability.ContinuousDistributions
