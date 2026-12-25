import Mathlib.Probability.Moments.Variance
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Tactic

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory

namespace MathLibrary.Probability

noncomputable section

/-- A fair two-point reading that takes negative and positive values with equal mass. -/
def signedFairValue (b : Bool) : ℝ := cond b 1 (-1)

def signedFairLaw : Measure Bool := (PMF.bernoulli (1/2) (by norm_num)).toMeasure

/-- The nonnegativity assumption in Markov's inequality is needed even for a two-point law. -/
theorem signedFairValue_markov_counterexample :
    (∫ b, signedFairValue b ∂signedFairLaw) = 0 ∧
    signedFairLaw.real {b | 1 ≤ signedFairValue b} = 1/2 ∧
    ¬ signedFairLaw.real {b | 1 ≤ signedFairValue b} ≤
      (∫ b, signedFairValue b ∂signedFairLaw) / (1 : ℝ) := by
  have hMean : (∫ b, signedFairValue b ∂signedFairLaw) = 0 := by
    rw [signedFairLaw, PMF.integral_eq_sum, Fintype.sum_bool]
    norm_num [signedFairValue, PMF.bernoulli_apply, smul_eq_mul]
  have hEvent : {b | (1 : ℝ) ≤ signedFairValue b} = {true} := by
    ext b
    cases b <;> norm_num [signedFairValue]
  have hMass : signedFairLaw.real {b | 1 ≤ signedFairValue b} = 1/2 := by
    rw [hEvent,signedFairLaw,measureReal_def,
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
    norm_num [PMF.bernoulli_apply]
  exact ⟨hMean,hMass,by rw [hMean,hMass]; norm_num⟩

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Markov's bound also applies to a strict tail and can be capped at one. -/
theorem markov_real_strict_and_capped [IsProbabilityMeasure μ] {Z : Ω → ℝ}
    (hInt : Integrable Z μ) (hNonneg : 0 ≤ᵐ[μ] Z) {t : ℝ} (ht : 0 < t) :
    μ.real {w | t ≤ Z w} ≤ min 1 ((∫ w, Z w ∂μ) / t) ∧
    μ.real {w | t < Z w} ≤ min 1 ((∫ w, Z w ∂μ) / t) := by
  have hBound : μ.real {w | t ≤ Z w} ≤ (∫ w, Z w ∂μ) / t := by
    apply (le_div_iff₀ ht).mpr
    simpa only [mul_comm] using mul_meas_ge_le_integral_of_nonneg hNonneg hInt t
  have hWeak := le_min (measureReal_le_one (μ := μ) (s := {w | t ≤ Z w})) hBound
  exact ⟨hWeak,(measureReal_mono (fun w hw ↦ (show t < Z w from hw).le)).trans hWeak⟩

/-- At a zero threshold the nonnegative variable's Markov event has probability one. -/
theorem markov_zero_threshold_mass [IsProbabilityMeasure μ] {Z : Ω → ℝ}
    (hZ : Measurable Z) (hNonneg : 0 ≤ᵐ[μ] Z) :
    μ.real {w | 0 ≤ Z w} = 1 := by
  have hNull : μ {w | ¬0 ≤ Z w} = 0 := ae_iff.mp hNonneg
  have hReal : μ.real {w | 0 ≤ Z w}ᶜ = 0 := by
    rw [measureReal_def]
    change (μ {w | ¬0 ≤ Z w}).toReal = 0
    rw [hNull,ENNReal.toReal_zero]
  rw [measureReal_compl (measurableSet_le measurable_const hZ),probReal_univ,sub_eq_zero] at hReal
  exact hReal.symm

/-- Chebyshev's bound with real event probabilities and a strictly positive threshold. -/
theorem chebyshev_real_tail_le [IsFiniteMeasure μ] {X : Ω → ℝ} (hX : MemLp X 2 μ)
    {t : ℝ} (ht : 0 < t) :
    let m := ∫ w, X w ∂μ
    μ.real {w | t ≤ |X w - m|} ≤ Var[X; μ] / t ^ 2 := by
  have h := meas_ge_le_variance_div_sq hX ht
  have hr := (ENNReal.toReal_le_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).mpr h
  rwa [ENNReal.toReal_ofReal (div_nonneg (variance_nonneg _ _) (sq_nonneg t))] at hr

/-- Strict and capped Chebyshev tails and the lower probability bound for the open central interval. -/
theorem chebyshev_real_interval_and_strict [IsProbabilityMeasure μ] {X : Ω → ℝ}
    (hMeas : Measurable X) (hX : MemLp X 2 μ) {t : ℝ} (ht : 0 < t) :
    let m := ∫ w, X w ∂μ
    μ.real {w | t ≤ |X w - m|} ≤ min 1 (Var[X; μ] / t ^ 2) ∧
    μ.real {w | t < |X w - m|} ≤ min 1 (Var[X; μ] / t ^ 2) ∧
    1 - Var[X; μ] / t ^ 2 ≤ μ.real {w | X w ∈ Ioo (m-t) (m+t)} := by
  let m := ∫ w, X w ∂μ
  let D : Set Ω := {w | t ≤ |X w - m|}
  have hBound : μ.real D ≤ Var[X; μ] / t ^ 2 := chebyshev_real_tail_le hX ht
  have hCap := le_min (measureReal_le_one (μ := μ) (s := D)) hBound
  refine ⟨hCap, (measureReal_mono (fun w hw ↦ (show t < |X w - m| from hw).le)).trans hCap,?_⟩
  have hDiff : Measurable (fun w ↦ X w - m) := hMeas.sub measurable_const
  have hAbs : Measurable (fun w ↦ |X w - m|) := by
    simpa only [Real.norm_eq_abs] using hDiff.norm
  have hMeasD : MeasurableSet D := measurableSet_le measurable_const hAbs
  have hEvent : {w | X w ∈ Ioo (m-t) (m+t)} = Dᶜ := by
    ext w
    change (m-t < X w ∧ X w < m+t) ↔ ¬t ≤ |X w - m|
    rw [not_le, abs_lt]
    constructor <;> rintro ⟨h₁,h₂⟩ <;> exact ⟨by linarith,by linarith⟩
  change _ ≤ μ.real {w | X w ∈ Ioo (m-t) (m+t)}
  rw [hEvent, measureReal_compl hMeasD, probReal_univ]
  linarith

/-- When variance is zero, every strictly positive Chebyshev tail has probability zero. -/
theorem chebyshev_zero_variance_tail [IsProbabilityMeasure μ] {X : Ω → ℝ}
    (hX : MemLp X 2 μ) (hVar : Var[X; μ] = 0) {t : ℝ} (ht : 0 < t) :
    μ.real {w | t ≤ |X w - ∫ y, X y ∂μ|} = 0 := by
  have h := chebyshev_real_tail_le hX ht
  dsimp only at h
  rw [hVar,zero_div] at h
  exact le_antisymm h measureReal_nonneg

/-- Every observation satisfies the inclusive zero-threshold deviation event. -/
theorem chebyshev_zero_threshold_mass [IsProbabilityMeasure μ] (X : Ω → ℝ) :
    μ.real {w | 0 ≤ |X w - ∫ y, X y ∂μ|} = 1 := by
  have h : {w | 0 ≤ |X w - ∫ y, X y ∂μ|} = univ := by ext w; simp
  rw [h,probReal_univ]

/-- At strictly positive variance, the standardized Chebyshev threshold has bound one over k squared. -/
theorem chebyshev_standard_deviation_units [IsProbabilityMeasure μ] {X : Ω → ℝ}
    (hX : MemLp X 2 μ) (hVar : 0 < Var[X; μ]) {k : ℝ} (hk : 0 < k) :
    μ.real {w | k * Real.sqrt (Var[X; μ]) ≤ |X w - ∫ y, X y ∂μ|} ≤ 1 / k ^ 2 := by
  have hThreshold : 0 < k * Real.sqrt (Var[X; μ]) := mul_pos hk (Real.sqrt_pos.mpr hVar)
  have h := chebyshev_real_tail_le hX hThreshold
  exact h.trans_eq (by rw [mul_pow,Real.sq_sqrt hVar.le]; field_simp [hk.ne',hVar.ne'])

/-- In standard-deviation units a constant observation produces the zero threshold,
whose inclusive event has probability one. -/
theorem chebyshev_constant_standardization_boundary [IsProbabilityMeasure μ] (c : ℝ) :
    let X : Ω → ℝ := fun _ ↦ c
    Var[X; μ] = 0 ∧
      μ.real {w | 2 * Real.sqrt (Var[X; μ]) ≤ |X w - ∫ y, X y ∂μ|} = 1 ∧
      ¬ μ.real {w | 2 * Real.sqrt (Var[X; μ]) ≤ |X w - ∫ y, X y ∂μ|} ≤ 1/4 := by
  let X : Ω → ℝ := fun _ ↦ c
  have hv : Var[X; μ] = 0 := by
    rw [variance_eq_integral (show AEMeasurable X μ from aemeasurable_const)]
    simp [X]
  have h : μ.real {w | 2 * Real.sqrt (Var[X; μ]) ≤ |X w - ∫ y, X y ∂μ|} = 1 := by
    rw [hv,Real.sqrt_zero,mul_zero]
    exact chebyshev_zero_threshold_mass X
  exact ⟨hv,h, by rw [h]; norm_num⟩

end

end MathLibrary.Probability
