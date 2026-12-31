import MathLibrary.OpticalCoherence.EqualModePhotocountLimit

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal ProbabilityTheory

noncomputable section
namespace MathLibrary.OpticalCoherence

/-- Math Workspace anchor: h-75afe3bb3f6d6028.
Equation (14.2). For `n + 1` equal bright modes, the full count distribution
is the negative binomial law obtained by mixing the actual Gamma energy. -/
theorem equalModePhotocountDistribution_source (m : ℝ) (hm : 0 < m) (n k : ℕ) :
    let lam := m / ((n + 1 : ℕ) : ℝ)
    (equalBrightnessPhotocountLaw m hm n).real {k} =
      (Nat.choose (n + k) n : ℝ) / (1 + lam) ^ (n + 1) * (lam / (1 + lam)) ^ k := by
  let lam := m / ((n + 1 : ℕ) : ℝ)
  let c := lam ^ (n + 1) * (n.factorial : ℝ) * (k.factorial : ℝ)
  have hlam : 0 < lam := by dsimp [lam]; positivity
  have hPos : 0 < 1 + lam := by positivity
  letI : IsProbabilityMeasure (equalBrightnessPhotocountRate m n) := by
    unfold equalBrightnessPhotocountRate
    change IsProbabilityMeasure ((equalModeEnergyMeasure lam n).map Real.toNNReal)
    letI := equal_mode_energy_probability lam hlam n
    exact Measure.isProbabilityMeasure_map continuous_real_toNNReal.measurable.aemeasurable
  change (mixedPoissonMeasure (equalBrightnessPhotocountRate m n)).real {k} =
    (Nat.choose (n + k) n : ℝ) / (1 + lam) ^ (n + 1) * (lam / (1 + lam)) ^ k
  rw [mixedPoisson_mass_real, equalBrightnessPhotocountRate,
    integral_map continuous_real_toNNReal.measurable.aemeasurable (poisson_kernel_measurable k).aestronglyMeasurable]
  change (∫ x : ℝ, poissonPMFReal x.toNNReal k ∂equalModeEnergyMeasure lam n) = _
  rw [equal_mode_energy_density lam hlam n]
  have hMeas : Measurable (equalModePdf n lam) := by
    unfold equalModePdf
    exact Measurable.ite (measurableSet_Ici : MeasurableSet (Ici (0 : ℝ))) (by fun_prop) measurable_const
  have hNonneg (x : ℝ) : 0 ≤ equalModePdf n lam x := by
    unfold equalModePdf
    split_ifs <;> positivity
  rw [integral_withDensity_eq_integral_toReal_smul hMeas.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) _]
  simp_rw [ENNReal.toReal_ofReal (hNonneg _)]
  have hFun (x : ℝ) : equalModePdf n lam x • poissonPMFReal x.toNNReal k =
      (Ici (0 : ℝ)).indicator (fun y => c⁻¹ * (y ^ (n + k) * Real.exp (-((1 / lam + 1) * y)))) x := by
    by_cases hx : 0 ≤ x
    · simp only [equalModePdf, hx, if_true, mem_Ici, indicator_of_mem, smul_eq_mul, poissonPMFReal,
        Real.coe_toNNReal _ hx, pow_add]
      rw [show -((1 / lam + 1) * x) = -x / lam + -x by ring, Real.exp_add]
      simp only [c, pow_add, pow_one, div_eq_mul_inv, mul_inv_rev]
      ring
    · simp [equalModePdf, hx]
  simp_rw [hFun]
  rw [integral_indicator measurableSet_Ici, ← setIntegral_congr_set Ioi_ae_eq_Ici, integral_const_mul]
  have hG := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := ((n + k : ℕ) : ℝ) + 1) (r := 1 / lam + 1)
    (by positivity) (by positivity : 0 < 1 / lam + 1)
  rw [add_sub_cancel_right, Real.Gamma_nat_eq_factorial, ← Nat.cast_succ] at hG
  simp only [Real.rpow_natCast] at hG
  have hRatio : 1 / (1 / lam + 1) = lam / (1 + lam) := by field_simp [hlam.ne', hPos.ne']
  have hBin : (Nat.choose (n + k) n : ℝ) * (n.factorial : ℝ) * (k.factorial : ℝ) = ((n + k).factorial : ℝ) := by
    have h := Nat.choose_mul_factorial_mul_factorial (n := n + k) (k := n) (by omega)
    have he : n + k - n = k := by omega
    rw [he] at h
    exact_mod_cast h
  have hFacN : (n.factorial : ℝ) ≠ 0 := by positivity
  have hFacK : (k.factorial : ℝ) ≠ 0 := by positivity
  rw [hG, hRatio, ← hBin, show (n + k).succ = (n + 1) + k by omega, pow_add]
  simp only [c, div_pow]
  field_simp [hlam.ne', hPos.ne', hFacN, hFacK]

end MathLibrary.OpticalCoherence
