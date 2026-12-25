import Mathlib.Probability.Moments.Variance
import Mathlib.Probability.Density
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory

namespace MathLibrary.Probability.ContinuousDistributions

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → ℝ} {f : ℝ → ℝ}

local notation "densityLaw[" f "]" => Measure.withDensity (volume : Measure ℝ) (fun x => ENNReal.ofReal (f x))

/-- A nonnegative measurable transformation of a random variable is integrated against its actual
pushforward density, including when either nonnegative integral is infinite. -/
theorem density_nonnegative_expectation (hX : Measurable X) (hf : Measurable f)
    (hn : ∀ x, 0 ≤ f x) (hlaw : μ.map X = densityLaw[f]) (g : ℝ → ℝ) (hg : Measurable g) :
    (∫⁻ ω, ENNReal.ofReal (g (X ω)) ∂μ) = ∫⁻ x, ENNReal.ofReal (f x * g x) := by
  rw [← lintegral_map hg.ennreal_ofReal hX, hlaw,
    lintegral_withDensity_eq_lintegral_mul _ hf.ennreal_ofReal hg.ennreal_ofReal]
  exact lintegral_congr (fun x => (ENNReal.ofReal_mul (hn x)).symm)

/-- Absolute integrability against the original probability law is exactly weighted
absolute integrability under Lebesgue measure. -/
theorem density_integrable_iff (hX : Measurable X) (hf : Measurable f)
    (hn : ∀ x, 0 ≤ f x) (hlaw : μ.map X = densityLaw[f]) (g : ℝ → ℝ) (hg : Measurable g) :
    Integrable (g ∘ X) μ ↔ (∫⁻ x, ENNReal.ofReal (|g x| * f x)) < ∞ := by
  rw [← integrable_map_measure hg.aestronglyMeasurable hX.aemeasurable, hlaw,
    integrable_withDensity_iff_integrable_smul' hf.ennreal_ofReal (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
  simp only [ENNReal.toReal_ofReal (hn _), smul_eq_mul]
  constructor
  · intro h
    have hp := (hasFiniteIntegral_iff_norm (fun x => f x * g x)).mp h.2
    simpa [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hn _), mul_comm] using hp
  · intro h
    refine ⟨(hf.mul hg).aestronglyMeasurable, (hasFiniteIntegral_iff_norm _).mpr ?_⟩
    simpa [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hn _), mul_comm] using h

/-- In the integrable case the signed expectation is the weighted real integral. -/
theorem density_signed_expectation (hX : Measurable X) (hf : Measurable f)
    (hn : ∀ x, 0 ≤ f x) (hlaw : μ.map X = densityLaw[f]) (g : ℝ → ℝ) (hg : Measurable g)
    (_h : Integrable (g ∘ X) μ) :
    (∫ ω, g (X ω) ∂μ) = ∫ x, f x * g x := by
  rw [← integral_map hX.aemeasurable hg.aestronglyMeasurable, hlaw,
    integral_withDensity_eq_integral_toReal_smul hf.ennreal_ofReal (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
  simp only [ENNReal.toReal_ofReal (hn _), smul_eq_mul]

/-- With a finite mean, the centered square is integrated with its nonnegative, extended value. -/
theorem density_extendedVariance (hX : Measurable X) (hf : Measurable f)
    (hn : ∀ x, 0 ≤ f x) (hlaw : μ.map X = densityLaw[f]) (_h : Integrable X μ) :
    eVar[X; μ] = ∫⁻ x, ENNReal.ofReal (f x * (x - ∫ ω, X ω ∂μ) ^ 2) := by
  rw [evariance_eq_lintegral_ofReal]
  exact density_nonnegative_expectation hX hf hn hlaw (fun x : ℝ => (x - ∫ ω, X ω ∂μ) ^ 2) (by fun_prop)

/-- A finite weighted second moment gives a finite first absolute moment and the usual variance
identity. -/
theorem density_variance_eq_secondMoment_sub [IsProbabilityMeasure μ]
    (hX : Measurable X) (hf : Measurable f) (hn : ∀ x, 0 ≤ f x) (hlaw : μ.map X = densityLaw[f])
    (h₂ : (∫⁻ x, ENNReal.ofReal (f x * x ^ 2)) < ∞) :
    Integrable X μ ∧ Var[X; μ] = (∫ x, f x * x ^ 2) - (∫ x, f x * x) ^ 2 := by
  have h2Int : Integrable (fun ω => X ω ^ 2) μ := by
    have hMeas : Measurable (fun ω => X ω ^ 2) := hX.pow_const _
    have hp : 0 ≤ᵐ[μ] fun ω => X ω ^ 2 := ae_of_all _ (fun ω => sq_nonneg (X ω))
    refine ⟨hMeas.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hp).mpr ?_⟩
    rw [density_nonnegative_expectation hX hf hn hlaw (fun x => x ^ 2) (by fun_prop)]
    exact h₂
  have hMem : MemLp X 2 μ := (memLp_two_iff_integrable_sq hX.aestronglyMeasurable).mpr h2Int
  have hInt : Integrable X μ := hMem.integrable one_le_two
  have hFirst := density_signed_expectation hX hf hn hlaw id measurable_id hInt
  have hSecond := density_signed_expectation hX hf hn hlaw (fun x => x ^ 2) (by fun_prop) h2Int
  refine ⟨hInt,?_⟩
  rw [variance_eq_sub hMem]
  change (∫ ω, X ω ^ 2 ∂μ) - (∫ ω, X ω ∂μ) ^ 2 = _
  simp only [id_eq] at hFirst
  rw [hSecond,hFirst]

end

end MathLibrary.Probability.ContinuousDistributions
