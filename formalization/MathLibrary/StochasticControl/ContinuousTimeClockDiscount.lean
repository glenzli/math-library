import MathLibrary.StochasticControl.ContinuousTimeUniformization
import Mathlib.Probability.Distributions.Exponential

/-! Actual exponential-clock expectations for the continuous-time uniformization. -/

open scoped ENNReal
open MeasureTheory ProbabilityTheory Set

namespace MathLibrary.StochasticControl.ContinuousTime

noncomputable section

private theorem exponential_discount_density {ρ Λ : ℝ} (hΛ : 0 < Λ) :
    (fun s : ℝ => (exponentialPDF Λ s).toReal • Real.exp (-(ρ * s))) =
      (Ici (0 : ℝ)).indicator (fun s => Λ * Real.exp (-(ρ + Λ) * s)) := by
  funext s
  by_cases hs : 0 ≤ s
  · rw [exponentialPDF_of_nonneg hs, ENNReal.toReal_ofReal (mul_nonneg hΛ.le (Real.exp_pos _).le),
      indicator_of_mem (show s ∈ Ici (0 : ℝ) from hs), smul_eq_mul, mul_assoc, ← Real.exp_add]
    congr 2
    ring
  · rw [exponentialPDF_of_neg (lt_of_not_ge hs), ENNReal.toReal_zero, zero_smul,
      indicator_of_notMem (show s ∉ Ici (0 : ℝ) from hs)]

private theorem expClock_discount_integrable {ρ Λ : ℝ} (hρ : 0 < ρ) (hΛ : 0 < Λ) :
    Integrable (fun s : ℝ => Real.exp (-(ρ * s))) (expMeasure Λ) := by
  change Integrable _ (volume.withDensity (exponentialPDF Λ))
  have hf : Measurable (exponentialPDF Λ) := (measurable_exponentialPDFReal Λ).ennreal_ofReal
  have hfin : ∀ᵐ s : ℝ, exponentialPDF Λ s < ∞ :=
    Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  rw [integrable_withDensity_iff_integrable_smul' hf hfin, exponential_discount_density hΛ,
    integrable_indicator_iff measurableSet_Ici, integrableOn_Ici_iff_integrableOn_Ioi]
  exact (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (add_pos hρ hΛ)) 0).const_mul Λ

/-- Math Workspace anchor: h-aca5336ed3fc1b84

Integrates the discount factor against the actual exponential probability measure. -/
theorem expClock_expected_discount {ρ Λ : ℝ} (hρ : 0 < ρ) (hΛ : 0 < Λ) :
    (∫ s : ℝ, Real.exp (-(ρ * s)) ∂expMeasure Λ) = RateControl.uniformizedDiscount ρ Λ := by
  change (∫ s : ℝ, Real.exp (-(ρ * s)) ∂volume.withDensity (exponentialPDF Λ)) = _
  have hf : Measurable (exponentialPDF Λ) := (measurable_exponentialPDFReal Λ).ennreal_ofReal
  have hfin : ∀ᵐ s : ℝ, exponentialPDF Λ s < ∞ :=
    Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  rw [integral_withDensity_eq_integral_toReal_smul hf hfin, exponential_discount_density hΛ,
    integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi, integral_const_mul,
    integral_exp_mul_Ioi (neg_lt_zero.mpr (add_pos hρ hΛ)) 0]
  simp only [mul_zero, Real.exp_zero, neg_div, div_neg, neg_neg, RateControl.uniformizedDiscount]
  ring

private theorem expClock_cost_interval {ρ : ℝ} (hρ : 0 < ρ) (c s : ℝ) :
    (∫ t in (0 : ℝ)..s, c * Real.exp (-(ρ * t))) = c / ρ - (c / ρ) * Real.exp (-(ρ * s)) := by
  let F (t : ℝ) := (c / ρ) * (-Real.exp (-(ρ * t)))
  have hd (t : ℝ) : HasDerivAt F (c * Real.exp (-(ρ * t))) t := by
    convert (ProbabilityTheory.hasDerivAt_neg_exp_mul_exp (r := ρ) (x := t)).const_mul (c / ρ) using 1
    field_simp [hρ.ne']
  have hi : IntervalIntegrable (fun t => c * Real.exp (-(ρ * t))) volume 0 s :=
    (show Continuous (fun t => c * Real.exp (-(ρ * t))) by fun_prop).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t) hi]
  simp only [F, mul_zero, neg_zero, Real.exp_zero]
  ring

/-- Math Workspace anchor: h-aca5336ed3fc1b84

The true expected discounted cost over the exponential waiting interval has the source formula. -/
theorem expClock_expected_running_cost {ρ Λ : ℝ} (hρ : 0 < ρ) (hΛ : 0 < Λ) (c : ℝ) :
    (∫ s : ℝ, (∫ t in (0 : ℝ)..s, c * Real.exp (-(ρ * t))) ∂expMeasure Λ) = c / (ρ + Λ) := by
  letI := isProbabilityMeasure_expMeasure hΛ
  simp_rw [expClock_cost_interval hρ c]
  rw [integral_sub (integrable_const _) ((expClock_discount_integrable hρ hΛ).const_mul _),
    integral_const_mul, expClock_expected_discount hρ hΛ]
  simp only [integral_const, probReal_univ, one_smul, RateControl.uniformizedDiscount]
  field_simp [hρ.ne', (add_pos hρ hΛ).ne']
  ring

/-- Math Workspace anchor: h-aca5336ed3fc1b84

The source survival-weighted improper integral yields the same expected cost. -/
theorem expClock_running_cost_survival_integral {ρ Λ : ℝ} (hρ : 0 < ρ) (hΛ : 0 < Λ) (c : ℝ) :
    (∫ s : ℝ in Ici 0, c * Real.exp (-(ρ + Λ) * s)) = c / (ρ + Λ) := by
  rw [integral_Ici_eq_integral_Ioi, integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.mpr (add_pos hρ hΛ)) 0]
  simp only [mul_zero, Real.exp_zero, neg_div, div_neg, neg_neg]
  ring

end

end MathLibrary.StochasticControl.ContinuousTime
