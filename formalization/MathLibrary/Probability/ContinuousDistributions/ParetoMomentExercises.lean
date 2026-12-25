import MathLibrary.Probability.ContinuousDistributions.DensityIntegrals
import Mathlib.Probability.Distributions.Pareto

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal ProbabilityTheory

namespace MathLibrary.Probability.ContinuousDistributions

noncomputable section

/-- The scale-one Pareto law at shape `p−1` has the exact density in the exercise. -/
theorem paretoExercise_pdf (p x : ℝ) :
    paretoPDFReal 1 (p-1) x = if 1 ≤ x then (p-1) * x ^ (-p) else 0 := by
  simp [paretoPDFReal]

/-- Integrating a positive-half-line power keeps its divergence visible in ENNReal. -/
private theorem powerIntegral_from_one (s : ℝ) :
    (∫⁻ x in Ioi (1 : ℝ), ENNReal.ofReal (x ^ s)) = if s < -1 then ENNReal.ofReal (1 / (-s-1)) else ∞ := by
  let μ := (volume : Measure ℝ).restrict (Ioi 1)
  have hMeas : Measurable (fun x : ℝ => x ^ s) := measurable_id.pow_const _
  have hNonneg : 0 ≤ᵐ[μ] fun x => x ^ s := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with x (hx : 1 < x)
    exact Real.rpow_nonneg (by linarith) _
  have hF : ((∫⁻ x, ENNReal.ofReal (x ^ s) ∂μ) < ∞) ↔ s < -1 := by
    rw [← hasFiniteIntegral_iff_ofReal hNonneg, ← integrableOn_Ioi_rpow_iff (zero_lt_one : (0 : ℝ) < 1)]
    exact ⟨fun h => ⟨hMeas.aestronglyMeasurable,h⟩, fun h => h.2⟩
  change (∫⁻ x, ENNReal.ofReal (x ^ s) ∂μ) = _
  by_cases hs : s < -1
  · rw [if_pos hs, ← ENNReal.ofReal_toReal (hF.mpr hs).ne,
      ← integral_eq_lintegral_of_nonneg_ae hNonneg hMeas.aestronglyMeasurable]
    change ENNReal.ofReal (∫ x in Ioi (1 : ℝ), x ^ s) = _
    rw [integral_Ioi_rpow_of_lt hs zero_lt_one, Real.one_rpow]
    congr 1
    rw [show -s-1 = -(s+1) by ring, div_neg, neg_div]
  · rw [if_neg hs]
    exact (not_lt_top_iff.mp (mt hF.mp hs))

/-- The actual normalized density has finite order-q power moment exactly above `p = q+1`. -/
theorem paretoExercise_powerMoment (p : ℝ) (hp : 1 < p) (q : ℝ) :
    (∫⁻ x, ENNReal.ofReal (x ^ q) ∂paretoMeasure 1 (p-1)) =
      if q + 1 < p then ENNReal.ofReal ((p-1) / (p-q-1)) else ∞ := by
  have hLaw : (paretoMeasure 1 (p-1)).map id =
      (volume : Measure ℝ).withDensity (fun x => ENNReal.ofReal (paretoPDFReal 1 (p-1) x)) := by
    rw [Measure.map_id]
    rfl
  rw [show (fun x : ℝ => ENNReal.ofReal (x ^ q)) =
      (fun x : ℝ => ENNReal.ofReal ((fun y : ℝ => y ^ q) (id x))) from rfl,
    density_nonnegative_expectation (X := id) measurable_id (measurable_paretoPDFReal _ _)
      (paretoPDFReal_nonneg zero_le_one (sub_pos.mpr hp).le) hLaw (fun x => x ^ q) (measurable_id.pow_const _)]
  have he (x : ℝ) : ENNReal.ofReal (paretoPDFReal 1 (p-1) x * x ^ q) =
      (Ici (1 : ℝ)).indicator (fun x => ENNReal.ofReal (p-1) * ENNReal.ofReal (x ^ (q-p))) x := by
    rw [paretoExercise_pdf]
    by_cases hx : 1 ≤ x
    · have hxPos : 0 < x := by linarith
      rw [if_pos hx, Set.indicator_of_mem (show x ∈ Ici (1 : ℝ) from hx), ← ENNReal.ofReal_mul (sub_pos.mpr hp).le, mul_assoc,
        ← Real.rpow_add hxPos, show -p+q = q-p by ring]
    · rw [if_neg hx, Set.indicator_of_notMem (show x ∉ Ici (1 : ℝ) from hx), zero_mul, ENNReal.ofReal_zero]
  simp_rw [he]
  have hMeas : Measurable (fun x : ℝ => ENNReal.ofReal (x ^ (q-p))) :=
    (measurable_id.pow_const (q-p)).ennreal_ofReal
  rw [lintegral_indicator measurableSet_Ici, ← restrict_Ioi_eq_restrict_Ici,
    lintegral_const_mul _ hMeas, powerIntegral_from_one]
  by_cases h : q + 1 < p
  · rw [if_pos h, if_pos (by linarith : q-p < -1), ← ENNReal.ofReal_mul (sub_pos.mpr hp).le]
    congr 1
    have hEq : -(q-p)-1 = p-q-1 := by ring
    rw [hEq, mul_one_div]
  · rw [if_neg h, if_neg (by linarith : ¬ q-p < -1)]
    simp [(ENNReal.ofReal_pos.mpr (sub_pos.mpr hp)).ne']

private theorem paretoExercise_nonneg_ae (p : ℝ) : 0 ≤ᵐ[paretoMeasure 1 (p-1)] (id : ℝ → ℝ) := by
  change ∀ᵐ x ∂paretoMeasure 1 (p-1), 0 ≤ x
  rw [ae_iff]
  have h : {x : ℝ | ¬ 0 ≤ x} = Iio 0 := by
    ext x
    exact not_le
  rw [h, paretoMeasure, withDensity_apply _ measurableSet_Iio]
  exact lintegral_paretoPDF_of_le (zero_le_one : (0 : ℝ) ≤ 1)

/-- The finite-truncation formula has a logarithm at the critical exponent. -/
theorem paretoExercise_truncated_integral (p q T : ℝ) (hT : 1 < T) :
    (∫ x in (1 : ℝ)..T, x ^ q * paretoPDFReal 1 (p-1) x) =
      if p = q + 1 then (p-1) * Real.log T
      else (p-1) * (T ^ (q+1-p) - 1) / (q+1-p) := by
  have hEq : EqOn (fun x : ℝ => x ^ q * paretoPDFReal 1 (p-1) x)
      (fun x : ℝ => (p-1) * x ^ (q-p)) (uIcc 1 T) := by
    intro x hx
    rw [uIcc_of_le hT.le] at hx
    have hx' : 0 < x := by linarith [hx.1]
    change x ^ q * paretoPDFReal 1 (p-1) x = (p-1) * x ^ (q-p)
    rw [paretoExercise_pdf, if_pos hx.1]
    calc
      _ = (p-1) * (x ^ q * x ^ (-p)) := by ring
      _ = _ := by rw [← Real.rpow_add hx', ← sub_eq_add_neg]
  rw [intervalIntegral.integral_congr hEq, intervalIntegral.integral_const_mul]
  have hZero : (0 : ℝ) ∉ uIcc 1 T := by rw [uIcc_of_le hT.le]; norm_num
  by_cases h : p = q + 1
  · rw [if_pos h, show q-p = -1 by linarith]
    simp_rw [Real.rpow_neg_one, integral_inv hZero, div_one]
  · have hh : q - p ≠ -1 := fun he => h (by linarith)
    rw [if_neg h, integral_rpow (Or.inr ⟨hh,hZero⟩), Real.one_rpow,
      show q-p+1 = q+1-p by ring, mul_div_assoc]

/-- A finite mean exists exactly when `p>2`; the other range has positive infinite expectation. -/
theorem paretoExercise_mean (p : ℝ) (hp : 1 < p) :
    (Integrable id (paretoMeasure 1 (p-1)) ↔ 2 < p) ∧
    (2 < p → (∫ x, x ∂paretoMeasure 1 (p-1)) = (p-1)/(p-2)) ∧
    (p ≤ 2 → (∫⁻ x, ENNReal.ofReal x ∂paretoMeasure 1 (p-1)) = ∞) := by
  have hPow := paretoExercise_powerMoment p hp 1
  rw [show (1 : ℝ) + 1 = 2 by norm_num, show p - 1 - 1 = p - 2 by ring] at hPow
  simp only [Real.rpow_one] at hPow
  constructor
  · have hInt : (∫⁻ x, ENNReal.ofReal x ∂paretoMeasure 1 (p-1)) < ∞ ↔ 2 < p := by
      rw [hPow]
      split_ifs with h <;> simp [h, ENNReal.ofReal_lt_top]
    rw [← hInt]
    have hF := hasFiniteIntegral_iff_ofReal (paretoExercise_nonneg_ae p)
    exact ⟨fun h => hF.mp h.2,fun h => ⟨measurable_id.aestronglyMeasurable,hF.mpr h⟩⟩
  · constructor
    · intro hp₂
      have hN : 0 ≤ᵐ[paretoMeasure 1 (p-1)] fun x => x := paretoExercise_nonneg_ae p
      have hMeas : Measurable (fun x : ℝ => x) := measurable_id
      rw [integral_eq_lintegral_of_nonneg_ae hN hMeas.aestronglyMeasurable, hPow, if_pos hp₂,
        ENNReal.toReal_ofReal (div_nonneg (sub_pos.mpr hp).le (sub_pos.mpr hp₂).le)]
    · intro hp₂
      rw [hPow, if_neg (not_lt.mpr hp₂)]

/-- With finite mean, the extended variance is infinite at and below `p=3`. Above that
threshold the stated second moment gives the exact ordinary variance. -/
theorem paretoExercise_variance (p : ℝ) (hp : 2 < p) :
    (p ≤ 3 → eVar[id; paretoMeasure 1 (p-1)] = ∞) ∧
    (3 < p → (∫ x, x ^ 2 ∂paretoMeasure 1 (p-1)) = (p-1)/(p-3) ∧
      Var[id; paretoMeasure 1 (p-1)] = (p-1)/((p-3)*(p-2)^2)) := by
  have hp₁ : 1 < p := by linarith
  letI := isProbabilityMeasure_paretoMeasure (t := 1) (r := p-1) zero_lt_one (sub_pos.mpr hp₁)
  have hSq := paretoExercise_powerMoment p hp₁ 2
  rw [show (2 : ℝ) + 1 = 3 by norm_num, show p - 2 - 1 = p - 3 by ring] at hSq
  simp only [Real.rpow_two] at hSq
  have hLp : MemLp id 2 (paretoMeasure 1 (p-1)) ↔ 3 < p := by
    rw [memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable]
    have hInt : (∫⁻ x, ENNReal.ofReal (x ^ 2) ∂paretoMeasure 1 (p-1)) < ∞ ↔ 3 < p := by
      rw [hSq]
      split_ifs with h <;> simp [h, ENNReal.ofReal_lt_top]
    rw [← hInt, ← hasFiniteIntegral_iff_ofReal (ae_of_all _ (fun x => sq_nonneg x))]
    exact ⟨fun h => h.2,fun h => ⟨(measurable_id.pow_const (2 : ℕ)).aestronglyMeasurable,h⟩⟩
  constructor
  · intro hp₃
    exact evariance_eq_top measurable_id.aestronglyMeasurable (fun h => (not_lt.mpr hp₃) (hLp.mp h))
  · intro hp₃
    have hn : 0 ≤ (p-1)/(p-3) := div_nonneg (sub_pos.mpr hp₁).le (sub_pos.mpr hp₃).le
    have hM₂ : (∫ x, x ^ 2 ∂paretoMeasure 1 (p-1)) = (p-1)/(p-3) := by
      rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (fun x => sq_nonneg x))
        (measurable_id.pow_const (2 : ℕ)).aestronglyMeasurable, hSq, if_pos hp₃, ENNReal.toReal_ofReal hn]
    refine ⟨hM₂,?_⟩
    rw [variance_eq_sub (hLp.mpr hp₃)]
    change (∫ x, x ^ 2 ∂paretoMeasure 1 (p-1)) - (∫ x, x ∂paretoMeasure 1 (p-1)) ^ 2 = _
    rw [hM₂,(paretoExercise_mean p hp₁).2.1 hp]
    field_simp [(sub_pos.mpr hp).ne',(sub_pos.mpr hp₃).ne']
    ring

end

end MathLibrary.Probability.ContinuousDistributions
