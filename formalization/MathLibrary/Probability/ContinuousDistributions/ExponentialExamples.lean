import MathLibrary.Probability.EventConditioning
import MathLibrary.Probability.ContinuousDistributions.DensityCDF
import MathLibrary.Probability.ContinuousDistributions.DensityIntegrals
import Mathlib.Probability.Distributions.Exponential
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal ProbabilityTheory

namespace MathLibrary.Probability.ContinuousDistributions

noncomputable section

/-- The polynomial moment measure factors as a constant times a higher-shape Gamma density. -/
private theorem exp_weightedMoment_eq_gamma (r : ℝ) (hr : 0 < r) (n : ℕ) (x : ℝ) :
    exponentialPDFReal r x * x ^ n =
      ((n.factorial : ℝ) / r ^ n) * gammaPDFReal ((n : ℝ) + 1) r x := by
  by_cases hx : 0 ≤ x
  · have he : (n : ℝ) + 1 - 1 = (n : ℝ) := by ring
    have hFac : (n.factorial : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.factorial_pos n)).ne'
    simp only [exponentialPDFReal, gammaPDFReal, if_pos hx, sub_self, Real.rpow_zero,
      mul_one, Real.rpow_one, Real.Gamma_one, div_one, he, Real.Gamma_nat_eq_factorial,
      Real.rpow_add hr, Real.rpow_natCast]
    field_simp [hr.ne', hFac]
  · simp [exponentialPDFReal, gammaPDFReal, hx]

/-- Unlike the real-valued integral, this formula certifies finiteness of the polynomial moments. -/
theorem expMeasure_lintegral_natPow (r : ℝ) (hr : 0 < r) (n : ℕ) :
    (∫⁻ x, ENNReal.ofReal (x ^ n) ∂expMeasure r) = ENNReal.ofReal ((n.factorial : ℝ) / r ^ n) := by
  have hlaw : (expMeasure r).map id = (volume : Measure ℝ).withDensity (fun x => ENNReal.ofReal (exponentialPDFReal r x)) := by
    rw [Measure.map_id]
    rfl
  have hGoal := density_nonnegative_expectation (X := id) measurable_id (measurable_exponentialPDFReal r)
    (exponentialPDFReal_nonneg hr) hlaw (fun x => x ^ n) (measurable_id.pow_const n)
  simp only [id_eq] at hGoal
  rw [hGoal]
  simp_rw [exp_weightedMoment_eq_gamma r hr n, ENNReal.ofReal_mul (by positivity : 0 ≤ (n.factorial : ℝ) / r ^ n)]
  have ha : 0 < (n : ℝ) + 1 := by positivity
  change (∫⁻ x, ENNReal.ofReal ((n.factorial : ℝ) / r ^ n) * gammaPDF ((n : ℝ) + 1) r x) = _
  have hm : Measurable (gammaPDF ((n : ℝ) + 1) r) := (measurable_gammaPDFReal _ _).ennreal_ofReal
  rw [lintegral_const_mul _ hm, lintegral_gammaPDF_eq_one ha hr, mul_one]

/-- The original exponential law is supported on the nonnegative half-line. -/
private theorem expMeasure_nonnegative_ae (r : ℝ) : ∀ᵐ x ∂expMeasure r, 0 ≤ x := by
  rw [ae_iff]
  have hSet : {x : ℝ | ¬ 0 ≤ x} = Iio 0 := by
    ext x
    exact not_le
  rw [hSet]
  rw [show expMeasure r (Iio 0) = ∫⁻ x in Iio 0, exponentialPDF r x from
    withDensity_apply _ measurableSet_Iio]
  exact lintegral_exponentialPDF_of_nonpos le_rfl

/-- The first two real moments and variance of the pinned exponential law. -/
theorem expMeasure_mean_second_variance (r : ℝ) (hr : 0 < r) :
    Integrable id (expMeasure r) ∧ (∫ x, x ∂expMeasure r) = 1 / r ∧
      (∫ x, x ^ 2 ∂expMeasure r) = 2 / r ^ 2 ∧ Var[id; expMeasure r] = 1 / r ^ 2 := by
  letI := isProbabilityMeasure_expMeasure hr
  have h1 : (∫ x, x ∂expMeasure r) = 1 / r := by
    rw [integral_eq_lintegral_of_nonneg_ae (expMeasure_nonnegative_ae r) measurable_id.aestronglyMeasurable]
    have h := expMeasure_lintegral_natPow r hr 1
    simp only [pow_one, Nat.factorial_one, Nat.cast_one] at h
    rw [h, ENNReal.toReal_ofReal (by positivity)]
  have h2 : (∫ x, x ^ 2 ∂expMeasure r) = 2 / r ^ 2 := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (fun x => sq_nonneg x))
      (measurable_id.pow_const (2 : ℕ)).aestronglyMeasurable]
    simpa [Nat.factorial, ENNReal.toReal_ofReal (by positivity : 0 ≤ (2 : ℝ) / r ^ 2)] using
      congrArg ENNReal.toReal (expMeasure_lintegral_natPow r hr 2)
  have hm : MemLp id 2 (expMeasure r) := by
    refine (memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).mpr ?_
    refine ⟨(measurable_id.pow_const (2 : ℕ)).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (ae_of_all _ (fun x => sq_nonneg x))).mpr ?_⟩
    change (∫⁻ x, ENNReal.ofReal (x ^ 2) ∂expMeasure r) < ∞
    rw [expMeasure_lintegral_natPow r hr]
    exact ENNReal.ofReal_lt_top
  refine ⟨hm.integrable one_le_two,h1,h2,?_⟩
  rw [variance_eq_sub hm]
  change (∫ x, x ^ 2 ∂expMeasure r) - (∫ x, x ∂expMeasure r) ^ 2 = _
  rw [h2,h1]
  field_simp
  norm_num

/-- The CDF and its complementary tail can use one formula on the entire real line. -/
theorem expMeasure_tail (r : ℝ) (hr : 0 < r) (t : ℝ) :
    (expMeasure r).real (Ioi t) = Real.exp (-(r * max t 0)) := by
  letI := isProbabilityMeasure_expMeasure hr
  rw [← compl_Iic, measureReal_compl measurableSet_Iic, probReal_univ, ← cdf_eq_real,
    cdf_expMeasure_eq hr]
  by_cases ht : 0 ≤ t
  · simp [ht]
  · simp [ht, max_eq_right (le_of_not_ge ht)]

/-- The clipped exponential tail gives the exact mass of any half-open interval. -/
theorem expMeasure_interval (r : ℝ) (hr : 0 < r) {u v : ℝ} (huv : u ≤ v) :
    (expMeasure r).real (Ioc u v) =
      Real.exp (-(r * max u 0)) - Real.exp (-(r * max v 0)) := by
  letI := isProbabilityMeasure_expMeasure hr
  have ht (t : ℝ) : (expMeasure r).real (Ioi t) = 1 - cdf (expMeasure r) t := by
    rw [← compl_Iic, measureReal_compl measurableSet_Iic, probReal_univ, ← cdf_eq_real]
  rw [← expMeasure_tail r hr u, ← expMeasure_tail r hr v, ht, ht, cdf_real_Ioc _ huv]
  ring

private theorem exp_neg_rate_hasDerivAt (r x : ℝ) :
    HasDerivAt (fun y => Real.exp (-(r * y))) (-r * Real.exp (-(r * x))) x := by
  have h := (((hasDerivAt_id x).const_mul r).neg).exp
  simpa only [id_eq, mul_one, mul_comm] using h

/-- The ordinary integral cut at `T`, used in normalizing the density. -/
theorem exponential_truncated_mass (r c T : ℝ) (hr : r ≠ 0) :
    (∫ x in (0 : ℝ)..T, c * Real.exp (-(r * x))) =
      (c / r) * (1 - Real.exp (-(r * T))) := by
  have hD (x : ℝ) : HasDerivAt (fun y => -(c / r) * Real.exp (-(r * y)))
      (c * Real.exp (-(r * x))) x := by
    convert (exp_neg_rate_hasDerivAt r x).const_mul (-(c / r)) using 1
    field_simp [hr]
  have hC : Continuous (fun x : ℝ => c * Real.exp (-(r * x))) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hD x) (hC.intervalIntegrable _ _)]
  simp only [mul_zero, neg_zero, Real.exp_zero, mul_one]
  ring

/-- The first moment truncated to a bounded interval, with its exact boundary term. -/
theorem exponential_truncated_first_moment (r T : ℝ) (hr : r ≠ 0) :
    (∫ x in (0 : ℝ)..T, x * r * Real.exp (-(r * x))) =
      -T * Real.exp (-(r * T)) + (1 - Real.exp (-(r * T))) / r := by
  have hD (x : ℝ) : HasDerivAt (fun y => -(y + 1 / r) * Real.exp (-(r * y)))
      (x * r * Real.exp (-(r * x))) x := by
    have hL : HasDerivAt (fun y : ℝ => -(y + 1 / r)) (-1) x :=
      ((hasDerivAt_id x).add_const (1 / r)).neg
    convert hL.mul (exp_neg_rate_hasDerivAt r x) using 1
    field_simp [hr]
    ring
  have hC : Continuous (fun x : ℝ => x * r * Real.exp (-(r * x))) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hD x) (hC.intervalIntegrable _ _)]
  simp only [zero_add, mul_zero, neg_zero, Real.exp_zero, mul_one]
  ring

/-- Integration by parts gives the truncated second moment from the first. -/
theorem exponential_truncated_second_moment (r T : ℝ) (hr : r ≠ 0) :
    (∫ x in (0 : ℝ)..T, x ^ 2 * r * Real.exp (-(r * x))) =
      -T ^ 2 * Real.exp (-(r * T)) + (2 / r) * (∫ x in (0 : ℝ)..T, x * r * Real.exp (-(r * x))) := by
  have hV (x : ℝ) : HasDerivAt (fun y => -Real.exp (-(r * y))) (r * Real.exp (-(r * x))) x := by
    simpa only [neg_mul, neg_neg] using (exp_neg_rate_hasDerivAt r x).neg
  have hU (x : ℝ) : HasDerivAt (fun y => y ^ 2) (2 * x) x := by
    simpa using hasDerivAt_pow 2 x
  have hUC : Continuous (fun x : ℝ => x ^ 2) := by fun_prop
  have hVC : Continuous (fun x : ℝ => -Real.exp (-(r * x))) := by fun_prop
  have hUI : Continuous (fun x : ℝ => 2 * x) := by fun_prop
  have hVI : Continuous (fun x : ℝ => r * Real.exp (-(r * x))) := by fun_prop
  have hParts := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (a := (0 : ℝ)) (b := T) hUC.continuousOn hVC.continuousOn (fun x _ => hU x) (fun x _ => hV x)
    (hUI.intervalIntegrable _ _) (hVI.intervalIntegrable _ _)
  have he (x : ℝ) : (2 * x) * -Real.exp (-(r * x)) =
      -(2 / r) * (x * r * Real.exp (-(r * x))) := by
    field_simp [hr]
  simp_rw [he] at hParts
  rw [intervalIntegral.integral_const_mul] at hParts
  rw [show (fun x : ℝ => x ^ 2 * r * Real.exp (-(r * x))) =
    (fun x : ℝ => x ^ 2 * (r * Real.exp (-(r * x)))) from funext (fun _ => mul_assoc _ _ _), hParts]
  ring

/-- For a positive rate, the integral uses the exact original normalizing factor. -/
theorem exponential_normalizing_factor (r c : ℝ) (hr : 0 < r) (hc : 0 ≤ c) :
    (∫⁻ x, ENNReal.ofReal (if 0 ≤ x then c * Real.exp (-(r * x)) else 0)) =
      ENNReal.ofReal (c / r) := by
  have hEq (x : ℝ) : ENNReal.ofReal (if 0 ≤ x then c * Real.exp (-(r * x)) else 0) =
      ENNReal.ofReal (c / r) * exponentialPDF r x := by
    by_cases hx : 0 ≤ x
    · rw [if_pos hx, exponentialPDF_of_nonneg hx, ← ENNReal.ofReal_mul (div_nonneg hc hr.le)]
      congr 1
      field_simp
    · rw [if_neg hx, exponentialPDF_of_neg (lt_of_not_ge hx), mul_zero, ENNReal.ofReal_zero]
  simp_rw [hEq]
  have hm : Measurable (exponentialPDF r) := (measurable_exponentialPDFReal r).ennreal_ofReal
  rw [lintegral_const_mul _ hm, lintegral_exponentialPDF_eq_one hr, mul_one]

/-- Among nonnegative factors the normalizing one is uniquely the rate. -/
theorem exponential_normalized_iff (r c : ℝ) (hr : 0 < r) (hc : 0 ≤ c) :
    (∫⁻ x, ENNReal.ofReal (if 0 ≤ x then c * Real.exp (-(r * x)) else 0)) = 1 ↔ c = r := by
  rw [exponential_normalizing_factor r c hr hc, ENNReal.ofReal_eq_one, div_eq_iff hr.ne', one_mul]

/-- At a nonpositive rate every positive factor has divergent mass on the half-line. -/
theorem exponential_nonpositive_rate (r c : ℝ) (hr : r ≤ 0) (hc : 0 < c) :
    (∫⁻ x, ENNReal.ofReal (if 0 ≤ x then c * Real.exp (-(r * x)) else 0)) = ∞ := by
  have hl : (∫⁻ x in Ici (0 : ℝ), ENNReal.ofReal c) = ∞ := by
    rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ici]
    simp [(ENNReal.ofReal_pos.mpr hc).ne']
  apply top_unique
  rw [← hl]
  refine le_trans (lintegral_mono_ae ?_) (lintegral_mono' Measure.restrict_le_self le_rfl)
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ici] with x (hx : 0 ≤ x)
  rw [if_pos hx]
  apply ENNReal.ofReal_le_ofReal
  have hExp : 1 ≤ Real.exp (-(r * x)) := Real.one_le_exp (neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg hr hx))
  exact le_mul_of_one_le_right hc.le hExp

/-- Given survival to time s, the partial conditional ratio is defined and is again exponential. -/
theorem expMeasure_memoryless (r : ℝ) (hr : 0 < r) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    eventConditionalProbability (expMeasure r) (Ioi (s + t)) (Ioi s) = some (Real.exp (-(r * t))) := by
  have hPos : 0 < (expMeasure r).real (Ioi s) := by
    rw [expMeasure_tail r hr]
    positivity
  have hSub : Ioi (s + t) ⊆ Ioi s := fun _ hx => lt_of_le_of_lt (le_add_of_nonneg_right ht) hx
  rw [eventConditionalProbability, if_pos hPos, inter_eq_left.mpr hSub,
    expMeasure_tail r hr, expMeasure_tail r hr, max_eq_left hs, max_eq_left (add_nonneg hs ht)]
  congr 1
  rw [← Real.exp_sub]
  congr 1
  ring

/-- The observed four-unit survival ratio identifies the rate and the mean. -/
theorem expMeasure_rate_and_mean_of_quarter (r : ℝ) (hr : 0 < r)
    (h : eventConditionalProbability (expMeasure r) (Ioi 6) (Ioi 2) = some (1/4)) :
    r = Real.log 4 / 4 ∧ (∫ x, x ∂expMeasure r) = 4 / Real.log 4 := by
  have hM := expMeasure_memoryless r hr (s := 2) (t := 4) (by norm_num) (by norm_num)
  norm_num at hM
  have hExp := Option.some.inj (hM.symm.trans h)
  have hLog := congrArg Real.log hExp
  rw [Real.log_exp, Real.log_div (by norm_num : (1 : ℝ) ≠ 0) (by norm_num : (4 : ℝ) ≠ 0),
    Real.log_one] at hLog
  have hR : r = Real.log 4 / 4 := by linarith
  refine ⟨hR,?_⟩
  rw [(expMeasure_mean_second_variance r hr).2.1, hR]
  field_simp [(Real.log_pos (by norm_num : (1 : ℝ) < 4)).ne']

/-- Conditioning on exact equality to one time has a zero denominator. -/
theorem expMeasure_conditioning_on_point (r : ℝ) (hr : 0 < r) (A : Set ℝ) (s : ℝ) :
    (expMeasure r).real {s} = 0 ∧ eventConditionalProbability (expMeasure r) A {s} = none := by
  letI := isProbabilityMeasure_expMeasure hr
  have hS : (expMeasure r).real {s} = 0 := by
    rw [measureReal_def]
    change ((volume.withDensity (exponentialPDF r)) {s}).toReal = 0
    rw [measure_singleton, ENNReal.toReal_zero]
  exact ⟨hS, (eventConditionalProbability_zero_mass _ _ hS).2.1⟩

end

end MathLibrary.Probability.ContinuousDistributions
