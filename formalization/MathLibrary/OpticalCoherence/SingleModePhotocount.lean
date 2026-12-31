import MathLibrary.OpticalCoherence.ModeEnergyLaw
import MathLibrary.OpticalCoherence.MixedPoissonFactorialMoments

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal ProbabilityTheory

noncomputable section
namespace MathLibrary.OpticalCoherence

/-- The nonnegative Poisson rate supplied by the actual squared Gaussian mode. -/
def singleModePhotocountRate (m : ℝ) : Measure NNReal :=
  (modeEnergyMeasure m).map Real.toNNReal

instance singleModePhotocountRate_prob (m : ℝ) : IsProbabilityMeasure (singleModePhotocountRate m) :=
  Measure.isProbabilityMeasure_map continuous_real_toNNReal.measurable.aemeasurable

/-- The optical count measure obtained by conditioning on that random rate. -/
def singleModePhotocountLaw (m : ℝ) : Measure ℕ := mixedPoissonMeasure (singleModePhotocountRate m)

private theorem modeEnergy_ae_nonneg (m : ℝ) : ∀ᵐ x ∂modeEnergyMeasure m, 0 ≤ x := by
  unfold modeEnergyMeasure
  rw [ae_map_iff mode_squared_radius_measurable.aemeasurable (measurableSet_Ici : MeasurableSet (Ici (0 : ℝ)))]
  exact Eventually.of_forall fun p => add_nonneg (sq_nonneg p.1) (sq_nonneg p.2)

private theorem exponential_damped_nat_moment (a b : ℝ) (n : ℕ) (ha : 0 < a) (hab : 0 < a + b) :
    (∫ x : ℝ, Real.exp (-(b * x)) * x ^ n ∂expMeasure a) = a * n.factorial / (a + b) ^ (n + 1) := by
  rw [exponential_measure_density]
  change (∫ x : ℝ, Real.exp (-(b * x)) * x ^ n
    ∂(volume.withDensity (fun x => ENNReal.ofReal (exponentialPDFReal a x)))) = _
  rw [integral_withDensity_eq_integral_toReal_smul (measurable_exponentialPDFReal a).ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) _]
  simp_rw [ENNReal.toReal_ofReal (exponentialPDFReal_nonneg ha _), exponential_pdf_real_exact]
  have hf (x : ℝ) :
      (if 0 ≤ x then a * Real.exp (-(a * x)) else 0) • (Real.exp (-(b * x)) * x ^ n) =
        (Ici (0 : ℝ)).indicator (fun y : ℝ => a * (y ^ n * Real.exp (-((a + b) * y)))) x := by
    by_cases hx : 0 ≤ x
    · simp only [hx, if_true, mem_Ici, indicator_of_mem, smul_eq_mul]
      rw [show -((a + b) * x) = -(a * x) + -(b * x) by ring, Real.exp_add]
      ring
    · simp [hx]
  simp_rw [hf]
  rw [integral_indicator measurableSet_Ici, ← setIntegral_congr_set Ioi_ae_eq_Ici, integral_const_mul]
  have hΓ := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := (n : ℝ) + 1) (r := a + b) (by positivity) hab
  rw [add_sub_cancel_right, Real.Gamma_nat_eq_factorial, ← Nat.cast_succ] at hΓ
  simp only [Real.rpow_natCast, div_pow, one_pow] at hΓ
  rw [hΓ, div_mul_eq_mul_div, one_mul, ← mul_div_assoc]

private theorem singleModeRate_moment (m : ℝ) (hm : 0 < m) (n : ℕ) :
    (∫ x : NNReal, (x : ℝ) ^ n ∂singleModePhotocountRate m) = (n.factorial : ℝ) * m ^ n := by
  unfold singleModePhotocountRate
  rw [integral_map continuous_real_toNNReal.measurable.aemeasurable (by fun_prop)]
  have hE : (fun x : ℝ => ((Real.toNNReal x : NNReal) : ℝ) ^ n) =ᵐ[modeEnergyMeasure m] (fun x => x ^ n) := by
    filter_upwards [modeEnergy_ae_nonneg m] with x hx
    rw [Real.coe_toNNReal _ hx]
  change (∫ x : ℝ, ((Real.toNNReal x : NNReal) : ℝ) ^ n ∂modeEnergyMeasure m) = _
  rw [integral_congr_ae hE, mode_energy_exponential m hm]
  have ha : 0 < 1 / m := by positivity
  have h := exponential_damped_nat_moment (1 / m) 0 n ha (by simpa using ha)
  simp only [zero_mul, neg_zero, Real.exp_zero, one_mul, add_zero] at h
  rw [h, div_pow, one_pow, pow_succ]
  field_simp [hm.ne']

/-- The count law for an actual single excited thermal mode is geometric. -/
theorem singleModePhotocount_geometric (m : ℝ) (hm : 0 < m) (n : ℕ) :
    (singleModePhotocountLaw m).real {n} = (1 + m)⁻¹ * (m / (1 + m)) ^ n := by
  unfold singleModePhotocountLaw
  rw [mixedPoisson_mass_real, singleModePhotocountRate,
    integral_map continuous_real_toNNReal.measurable.aemeasurable (poisson_kernel_measurable n).aestronglyMeasurable]
  have hE : (fun x : ℝ => poissonPMFReal (Real.toNNReal x) n) =ᵐ[modeEnergyMeasure m]
      (fun x => (n.factorial : ℝ)⁻¹ * (Real.exp (-(1 * x)) * x ^ n)) := by
    filter_upwards [modeEnergy_ae_nonneg m] with x hx
    unfold poissonPMFReal
    rw [Real.coe_toNNReal _ hx, one_mul]
    ring
  rw [integral_congr_ae hE, integral_const_mul, mode_energy_exponential m hm,
    exponential_damped_nat_moment (1 / m) 1 n (by positivity) (by positivity)]
  have hpos : 0 < 1 + m := by positivity
  have hn : (n.factorial : ℝ) ≠ 0 := by positivity
  rw [show 1 / m + 1 = (1 + m) / m by field_simp [hm.ne'], div_pow, div_pow, pow_succ]
  field_simp [hm.ne', hpos.ne', hn]
  exact pow_succ' m n

private theorem fixedPhotocount_as_mixture (a : NNReal) :
    poissonMeasure a = mixedPoissonMeasure (Measure.dirac a) := by
  apply Measure.ext_of_singleton
  intro n
  rw [mixedPoisson_singleton, lintegral_dirac' _ ((poisson_kernel_measurable n).ennreal_ofReal),
    poissonPMFReal_ofReal_eq_poissonPMF]
  exact PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)

/-- Math Workspace anchor: h-1702dff2f66428ed.
Math Workspace anchor: h-2d626513df604d18.
Exercise 14.1, including the Fano factor and the strict comparison at zero. -/
theorem singleModePhotocount_exercise (m : ℝ) (hm : 0 < m) :
    let ν := singleModePhotocountLaw m
    let ρ := poissonMeasure (Real.toNNReal m)
    let N := fun n : ℕ => (n : ℝ)
    ν.real {0} = (1 + m)⁻¹ ∧ (∫ n, N n ∂ν) = m ∧
    Var[N; ν] = m + m ^ 2 ∧ Var[N; ν] / (∫ n, N n ∂ν) = 1 + m ∧
    ρ.real {0} = Real.exp (-m) ∧ (∫ n, N n ∂ρ) = m ∧
    Var[N; ρ] = m ∧ Var[N; ρ] / (∫ n, N n ∂ρ) = 1 ∧ ρ.real {0} < ν.real {0} := by
  let μ := singleModePhotocountRate m
  let ν := singleModePhotocountLaw m
  let a := Real.toNNReal m
  let ρ := poissonMeasure a
  let r := fun x : NNReal => (x : ℝ)
  let N := fun n : ℕ => (n : ℝ)
  have ha : (a : ℝ) = m := Real.coe_toNNReal _ hm.le
  have hμm : (∫ x, r x ∂μ) = m := by simpa [r, μ] using singleModeRate_moment m hm 1
  have hμs : (∫ x, (r x) ^ 2 ∂μ) = 2 * m ^ 2 := by simpa [r, μ] using singleModeRate_moment m hm 2
  have hμsInt : Integrable (fun x => (r x) ^ 2) μ := by
    by_contra h
    rw [integral_undef h] at hμs
    exact (ne_of_gt (by positivity : 0 < 2 * m ^ 2)) hμs.symm
  have hμLp : MemLp r 2 μ := (memLp_two_iff_integrable_sq (by fun_prop)).mpr hμsInt
  have hνLp : MemLp N 2 ν := (mixed_poisson_memLp_two_iff μ).mpr hμLp
  have hνm : (∫ n, N n ∂ν) = m := (mixed_poisson_real_mean μ).trans hμm
  have hμvar : Var[r; μ] = m ^ 2 := by
    rw [variance_eq_sub hμLp]
    simp only [Pi.pow_apply, hμs, hμm]
    ring
  have hνv : Var[N; ν] = m + m ^ 2 := by
    have h := mixed_poisson_actual_variance μ hνLp
    have he : Var[N; ν] - (∫ n, N n ∂ν) = Var[r; μ] := h.1.trans h.2.1
    rw [hνm, hμvar] at he
    linarith
  have hν0 : ν.real {0} = (1 + m)⁻¹ := by simpa [ν] using singleModePhotocount_geometric m hm 0
  have hρm : (∫ n, N n ∂ρ) = m := by
    rw [show ρ = mixedPoissonMeasure (Measure.dirac a) from fixedPhotocount_as_mixture a]
    rw [show (∫ n, N n ∂mixedPoissonMeasure (Measure.dirac a)) = _ from mixed_poisson_real_mean (Measure.dirac a)]
    rw [integral_dirac, ha]
  have hρv : Var[N; ρ] = m := by
    have hDir : MemLp r 2 (Measure.dirac a) :=
      (memLp_two_iff_integrable_sq (by fun_prop)).mpr (integrable_dirac (by simp))
    have hLp := (mixed_poisson_memLp_two_iff (Measure.dirac a)).mpr hDir
    have h := mixed_poisson_actual_variance (Measure.dirac a) hLp
    have hz : Var[r; Measure.dirac a] = 0 := by
      rw [variance_eq_sub hDir, integral_dirac, integral_dirac]
      exact sub_self _
    have he := h.1.trans h.2.1
    change Var[N; mixedPoissonMeasure (Measure.dirac a)] - (∫ n, N n ∂mixedPoissonMeasure (Measure.dirac a)) =
      Var[r; Measure.dirac a] at he
    rw [← fixedPhotocount_as_mixture a, hρm, hz] at he
    linarith
  have hρ0 : ρ.real {0} = Real.exp (-m) := by
    rw [show ρ = mixedPoissonMeasure (Measure.dirac a) from fixedPhotocount_as_mixture a,
      mixedPoisson_mass_real, integral_dirac]
    unfold poissonPMFReal
    simp [ha]
  refine ⟨hν0, hνm, hνv, ?_, hρ0, hρm, hρv, ?_, ?_⟩
  · rw [hνv, hνm]
    field_simp [hm.ne']
  · rw [hρv, hρm, div_self hm.ne']
  · rw [hρ0, hν0, Real.exp_neg]
    exact (inv_lt_inv₀ (Real.exp_pos m) (by positivity)).mpr (by linarith [Real.add_one_lt_exp hm.ne'])

end MathLibrary.OpticalCoherence
