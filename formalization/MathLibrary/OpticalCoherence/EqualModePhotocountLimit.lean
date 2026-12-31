import MathLibrary.OpticalCoherence.GammaEnergyLaw
import MathLibrary.OpticalCoherence.WeakModePhotocountLimit
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal ProbabilityTheory Topology

noncomputable section
namespace MathLibrary.OpticalCoherence

private theorem equalModeEnergy_pdf_measurable (lam : ℝ) (n : ℕ) : Measurable (equalModePdf n lam) := by
  unfold equalModePdf
  exact Measurable.ite (measurableSet_Ici : MeasurableSet (Ici (0 : ℝ))) (by fun_prop) measurable_const

private theorem equalModeEnergy_pdf_nonneg (lam : ℝ) (hlam : 0 < lam) (n : ℕ) (x : ℝ) :
    0 ≤ equalModePdf n lam x := by
  unfold equalModePdf
  split_ifs <;> positivity

private theorem equalModeEnergy_ae_nonneg (lam : ℝ) (hlam : 0 < lam) (n : ℕ) :
    ∀ᵐ x ∂equalModeEnergyMeasure lam n, 0 ≤ x := by
  rw [equal_mode_energy_density lam hlam n, ae_withDensity_iff (equalModeEnergy_pdf_measurable lam n).ennreal_ofReal]
  exact Eventually.of_forall fun x hx => by
    by_contra h
    simp [equalModePdf, h] at hx

private theorem equalModeEnergy_damped_moment (lam t : ℝ) (hlam : 0 < lam) (ht : 0 < 1 / lam + t) (n k : ℕ) :
    (∫ x : ℝ, Real.exp (-(t * x)) * x ^ k ∂equalModeEnergyMeasure lam n) =
      ((n + k).factorial : ℝ) / (1 / lam + t) ^ (n + k + 1) / (lam ^ (n + 1) * (n.factorial : ℝ)) := by
  let c := lam ^ (n + 1) * (n.factorial : ℝ)
  rw [equal_mode_energy_density lam hlam n, integral_withDensity_eq_integral_toReal_smul
    (equalModeEnergy_pdf_measurable lam n).ennreal_ofReal (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) _]
  simp_rw [ENNReal.toReal_ofReal (equalModeEnergy_pdf_nonneg lam hlam n _)]
  have hF (x : ℝ) : equalModePdf n lam x • (Real.exp (-(t * x)) * x ^ k) =
      (Ici (0 : ℝ)).indicator (fun y : ℝ => c⁻¹ * (y ^ (n + k) * Real.exp (-((1 / lam + t) * y)))) x := by
    by_cases hx : 0 ≤ x
    · simp only [equalModePdf, hx, if_true, mem_Ici, indicator_of_mem, smul_eq_mul, pow_add]
      rw [show -((1 / lam + t) * x) = -x / lam + -(t * x) by ring, Real.exp_add]
      simp only [c, pow_add, pow_one, div_eq_mul_inv]
      ring
    · simp [equalModePdf, hx]
  simp_rw [hF]
  rw [integral_indicator measurableSet_Ici, ← setIntegral_congr_set Ioi_ae_eq_Ici, integral_const_mul]
  have hG := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := ((n + k : ℕ) : ℝ) + 1) (r := 1 / lam + t)
    (by positivity) ht
  rw [add_sub_cancel_right, Real.Gamma_nat_eq_factorial, ← Nat.cast_succ] at hG
  simp only [Real.rpow_natCast, div_pow, one_pow] at hG
  rw [hG, div_mul_eq_mul_div, one_mul, div_eq_mul_inv, mul_comm]
  rfl

/-- The detected random rate for `n + 1` equal thermal modes and mean `m`. -/
def equalBrightnessPhotocountRate (m : ℝ) (n : ℕ) : Measure NNReal :=
  (equalModeEnergyMeasure (m / ((n + 1 : ℕ) : ℝ)) n).map Real.toNNReal

private theorem equalBrightness_rate_probability (m : ℝ) (hm : 0 < m) (n : ℕ) :
    IsProbabilityMeasure (equalBrightnessPhotocountRate m n) := by
  letI := equal_mode_energy_probability (m / ((n + 1 : ℕ) : ℝ)) (by positivity : 0 < m / ((n + 1 : ℕ) : ℝ)) n
  unfold equalBrightnessPhotocountRate
  exact Measure.isProbabilityMeasure_map continuous_real_toNNReal.measurable.aemeasurable

/-- The actual mixed Poisson count law for `n + 1` equal optical modes. -/
def equalBrightnessPhotocountLaw (m : ℝ) (hm : 0 < m) (n : ℕ) : Measure ℕ :=
  letI := equalBrightness_rate_probability m hm n
  mixedPoissonMeasure (equalBrightnessPhotocountRate m n)

private theorem equalBrightness_rate_moment (m : ℝ) (hm : 0 < m) (n k : ℕ) :
    (∫ x : NNReal, (x : ℝ) ^ k ∂equalBrightnessPhotocountRate m n) =
      ((n + k).factorial : ℝ) / (n.factorial : ℝ) * (m / ((n + 1 : ℕ) : ℝ)) ^ k := by
  let lam := m / ((n + 1 : ℕ) : ℝ)
  have hl : 0 < lam := by dsimp [lam]; positivity
  unfold equalBrightnessPhotocountRate
  change (∫ x : NNReal, (x : ℝ) ^ k ∂(equalModeEnergyMeasure lam n).map Real.toNNReal) = _
  rw [integral_map continuous_real_toNNReal.measurable.aemeasurable (by fun_prop)]
  have hE : (fun x : ℝ => ((Real.toNNReal x : NNReal) : ℝ) ^ k) =ᵐ[equalModeEnergyMeasure lam n] (fun x => x ^ k) := by
    filter_upwards [equalModeEnergy_ae_nonneg lam hl n] with x hx
    rw [Real.coe_toNNReal _ hx]
  rw [integral_congr_ae hE]
  have h := equalModeEnergy_damped_moment lam 0 hl (by positivity) n k
  simp only [zero_mul, neg_zero, Real.exp_zero, one_mul, add_zero] at h
  change (∫ x : ℝ, x ^ k ∂equalModeEnergyMeasure lam n) =
    ((n + k).factorial : ℝ) / (n.factorial : ℝ) * lam ^ k
  rw [h, show n + k + 1 = (n + 1) + k by omega, pow_add, div_pow, div_pow]
  have hn : (n.factorial : ℝ) ≠ 0 := by positivity
  field_simp [hl.ne', hn]
  rw [one_pow, one_mul, ← mul_pow, one_div_mul_cancel hl.ne', one_pow]

private theorem equalBrightness_zero_mass (m : ℝ) (hm : 0 < m) (n : ℕ) :
    (equalBrightnessPhotocountLaw m hm n).real {0} = ((1 + m / ((n + 1 : ℕ) : ℝ)) ^ (n + 1))⁻¹ := by
  let lam := m / ((n + 1 : ℕ) : ℝ)
  have hl : 0 < lam := by dsimp [lam]; positivity
  letI := equalBrightness_rate_probability m hm n
  change (mixedPoissonMeasure (equalBrightnessPhotocountRate m n)).real {0} = ((1 + lam) ^ (n + 1))⁻¹
  rw [mixedPoisson_mass_real, equalBrightnessPhotocountRate,
    integral_map continuous_real_toNNReal.measurable.aemeasurable (poisson_kernel_measurable 0).aestronglyMeasurable]
  have hE : (fun x : ℝ => poissonPMFReal (Real.toNNReal x) 0) =ᵐ[equalModeEnergyMeasure lam n]
      (fun x => Real.exp (-(1 * x)) * x ^ (0 : ℕ)) := by
    filter_upwards [equalModeEnergy_ae_nonneg lam hl n] with x hx
    unfold poissonPMFReal
    rw [Real.coe_toNNReal _ hx]
    norm_num
  change (∫ x : ℝ, poissonPMFReal (Real.toNNReal x) 0 ∂equalModeEnergyMeasure lam n) = _
  rw [integral_congr_ae hE, equalModeEnergy_damped_moment lam 1 hl (by positivity) n 0]
  simp only [add_zero]
  have hR : 1 / lam + 1 = (1 + lam) / lam := by field_simp [hl.ne']
  have hpos : 0 < 1 + lam := by positivity
  have hf : (n.factorial : ℝ) ≠ 0 := by positivity
  rw [hR, div_pow]
  field_simp [hl.ne', hpos.ne', hf]

/-- Math Workspace anchor: h-8dae6df933e1517b.
Math Workspace anchor: h-a567e471cf561050.
Exercise 14.2 for the actual equal-brightness count laws of `n + 1` modes. -/
theorem equalBrightnessPhotocount_exercise (m : ℝ) (hm : 0 < m) :
    (∀ n : ℕ,
      let r : ℝ := ((n + 1 : ℕ) : ℝ)
      let ν := equalBrightnessPhotocountRate m n
      (equalBrightnessPhotocountLaw m hm n).real {0} = ((1 + m / r) ^ (n + 1))⁻¹ ∧
      (∫ x : NNReal, (x : ℝ) ∂ν) = m ∧ Var[fun x : NNReal => (x : ℝ); ν] = m ^ 2 / r ∧
      photocountTVDistance (equalBrightnessPhotocountLaw m hm n) (poissonMeasure (Real.toNNReal m)) ≤
        m / Real.sqrt r) ∧
    Tendsto (fun n : ℕ => (equalBrightnessPhotocountLaw m hm n).real {0}) atTop (𝓝 (Real.exp (-m))) := by
  refine ⟨?_, ?_⟩
  · intro n
    let r : ℝ := ((n + 1 : ℕ) : ℝ)
    let ν := equalBrightnessPhotocountRate m n
    letI : IsProbabilityMeasure ν := equalBrightness_rate_probability m hm n
    have hr : 0 < r := by dsimp [r]; positivity
    have hf : (n.factorial : ℝ) ≠ 0 := by positivity
    have hMean : (∫ x : NNReal, (x : ℝ) ∂ν) = m := by
      have h := equalBrightness_rate_moment m hm n 1
      change (∫ x : NNReal, (x : ℝ) ^ 1 ∂ν) = ((n + 1).factorial : ℝ) / (n.factorial : ℝ) * (m / r) ^ 1 at h
      simp only [pow_one, Nat.factorial_succ, Nat.cast_mul] at h
      rw [h]
      change r * (n.factorial : ℝ) / (n.factorial : ℝ) * (m / r) = m
      field_simp [hr.ne', hf]
    have hSecond : (∫ x : NNReal, (x : ℝ) ^ 2 ∂ν) = (r + 1) * m ^ 2 / r := by
      have h := equalBrightness_rate_moment m hm n 2
      change (∫ x : NNReal, (x : ℝ) ^ 2 ∂ν) = ((n + 2).factorial : ℝ) / (n.factorial : ℝ) * (m / r) ^ 2 at h
      simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ] at h
      rw [h]
      dsimp [r]
      field_simp [hr.ne', hf]
      push_cast
      rfl
    have hInt : Integrable (fun x : NNReal => (x : ℝ) ^ 2) ν := by
      by_contra hn
      rw [integral_undef hn] at hSecond
      exact (ne_of_gt (by positivity : 0 < (r + 1) * m ^ 2 / r)) hSecond.symm
    have hLp : MemLp (fun x : NNReal => (x : ℝ)) 2 ν := (memLp_two_iff_integrable_sq (by fun_prop)).mpr hInt
    have hVar : Var[fun x : NNReal => (x : ℝ); ν] = m ^ 2 / r := by
      rw [variance_eq_sub hLp]
      simp only [Pi.pow_apply, hSecond, hMean]
      field_simp [hr.ne']
      ring
    refine ⟨equalBrightness_zero_mass m hm n, hMean, hVar, ?_⟩
    have h := mixedPoisson_TV_le_stddev ν (Real.toNNReal m) hLp
    rw [hVar, hMean, Real.coe_toNNReal _ hm.le, sub_self, abs_zero, add_zero,
      Real.sqrt_div (sq_nonneg m), Real.sqrt_sq hm.le] at h
    exact h
  · have h := ((Real.tendsto_one_add_div_pow_exp m).comp (tendsto_add_atTop_nat 1)).inv₀ (Real.exp_ne_zero _)
    rw [← Real.exp_neg] at h
    exact h.congr (fun n => (equalBrightness_zero_mass m hm n).symm)

end MathLibrary.OpticalCoherence
