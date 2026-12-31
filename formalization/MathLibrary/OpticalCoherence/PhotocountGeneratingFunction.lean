import MathLibrary.OpticalCoherence.WeakModePhotocountLimit
import MathLibrary.OpticalCoherence.FiniteGaussianSpectra

open MeasureTheory ProbabilityTheory Set Filter InnerProductSpace
open scoped ENNReal NNReal ProbabilityTheory Topology BigOperators

noncomputable section
namespace MathLibrary.OpticalCoherence

/-- The count probability generating function. -/
def photocountPGF (ρ : Measure ℕ) (z : ℝ) : ℝ := ∫ k : ℕ, z ^ k ∂ρ

/-- The log factorial moment generating function of the actual count law. -/
def photocountFactorialCGF (ρ : Measure ℕ) (t : ℝ) : ℝ := Real.log (photocountPGF ρ (1 + t))

private theorem poisson_pgf_hasSum (a : NNReal) (z : ℝ) :
    HasSum (fun n : ℕ => z ^ n * poissonPMFReal a n) (Real.exp ((a : ℝ) * (z - 1))) := by
  have h := (NormedSpace.expSeries_div_hasSum_exp ((a : ℝ) * z)).mul_left (Real.exp (-(a : ℝ)))
  rw [← Real.exp_eq_exp_ℝ, ← Real.exp_add, show -(a : ℝ) + (a : ℝ) * z = (a : ℝ) * (z - 1) by ring] at h
  have he : (fun n : ℕ => Real.exp (-(a : ℝ)) * (((a : ℝ) * z) ^ n / (n.factorial : ℝ))) =
      (fun n : ℕ => z ^ n * poissonPMFReal a n) := by
    funext n
    unfold poissonPMFReal
    rw [mul_pow]
    ring
  rwa [he] at h

/-- Conditioning on the rate evaluates the generating function at every
nonnegative argument, including the atom at zero. -/
theorem mixedPoisson_pgf_energy (μ : Measure NNReal) [IsProbabilityMeasure μ] (z : ℝ) (hz : 0 ≤ z) :
    photocountPGF (mixedPoissonMeasure μ) z = ∫ x : NNReal, Real.exp ((x : ℝ) * (z - 1)) ∂μ := by
  unfold photocountPGF
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun n => pow_nonneg hz n) (by fun_prop),
    integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => (Real.exp_pos _).le) (by fun_prop),
    mixed_poisson_lintegral_test]
  congr 1
  apply lintegral_congr
  intro x
  simp_rw [← ENNReal.ofReal_mul (pow_nonneg hz _)]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => mul_nonneg (pow_nonneg hz n) poissonPMFReal_nonneg)
    (poisson_pgf_hasSum x z).summable, (poisson_pgf_hasSum x z).tsum_eq]

section OpticalPGF

universe u v
variable {Ω : Type u} [MeasurableSpace Ω] {H : Type v}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {μ : Measure Ω} [IsProbabilityMeasure μ]

omit [CompleteSpace H] [IsProbabilityMeasure μ] in
private theorem generatingRate_aeMeasurable {A : Ω → H} (hA : ProperHilbertGaussian μ A) (η : NNReal) :
    AEMeasurable (hilbertPhotocountRate η A) μ :=
  continuous_real_toNNReal.measurable.comp_aemeasurable
    (aemeasurable_const.mul (hA.memLp.aestronglyMeasurable.norm.aemeasurable.pow_const _))

omit [MeasurableSpace Ω] [InnerProductSpace ℂ H] [CompleteSpace H] in
private theorem generatingRate_coe (η : NNReal) (A : Ω → H) (ω : Ω) :
    (hilbertPhotocountRate η A ω : ℝ) = (η : ℝ) * ‖A ω‖ ^ 2 :=
  Real.coe_toNNReal _ (mul_nonneg η.coe_nonneg (sq_nonneg _))

omit [CompleteSpace H] in
/-- The count PGF is the actual exposure MGF evaluated at the scaled argument. -/
theorem hilbertPhotocount_pgf_energy {A : Ω → H} (hA : ProperHilbertGaussian μ A) (η : NNReal)
    (z : ℝ) (hz : 0 ≤ z) :
    photocountPGF (hilbertPhotocountLaw hA η) z = mgf (fun ω => ‖A ω‖ ^ 2) μ ((η : ℝ) * (z - 1)) := by
  let R := hilbertPhotocountRate η A
  have hR : AEMeasurable R μ := generatingRate_aeMeasurable hA η
  letI := Measure.isProbabilityMeasure_map hR
  change photocountPGF (mixedPoissonMeasure (μ.map R)) z = _
  rw [mixedPoisson_pgf_energy (μ.map R) z hz, integral_map hR (by fun_prop)]
  unfold mgf
  apply integral_congr_ae
  exact Eventually.of_forall fun ω => by
    change Real.exp ((R ω : ℝ) * (z - 1)) = _
    rw [generatingRate_coe]
    congr 1
    ring

/-- Math Workspace anchor: h-0c614131b86dc1ab.
Equation (14.1) for the actual optical field, including the count atom at `z = 0`. -/
theorem hilbertPhotocount_pgf_source {ι : Type*} [Countable ι] (b : HilbertBasis ι ℂ H)
    {A : Ω → H} (hA : ProperHilbertGaussian μ A) (lam : ι → ℝ)
    (he : ∀ i, covariance μ A (b i) = (lam i : ℂ) • b i) (η : NNReal) (z : ℝ) (hz : z ∈ Icc (0 : ℝ) 1) :
    photocountPGF (hilbertPhotocountLaw hA η) z =
      (∫ ω, Real.exp (-((η : ℝ) * (1 - z)) * ‖A ω‖ ^ 2) ∂μ) ∧
    photocountPGF (hilbertPhotocountLaw hA η) z = ∏' i : PositiveMode lam, (1 + (η : ℝ) * lam i * (1 - z))⁻¹ := by
  have hs : 0 ≤ (η : ℝ) * (1 - z) := mul_nonneg η.coe_nonneg (sub_nonneg.mpr hz.2)
  have h := hilbertPhotocount_pgf_energy hA η z hz.1
  rw [show (η : ℝ) * (z - 1) = -((η : ℝ) * (1 - z)) by ring] at h
  refine ⟨h, h.trans ((eigen_positive_laplace_eq b hA lam he _ hs).trans ?_)⟩
  apply tprod_congr
  intro i
  congr 1
  ring

omit [CompleteSpace H] in
/-- Locally at zero the factorial CGF is the exposure CGF after rate scaling. -/
theorem hilbertPhotocount_factorialCGF_local {A : Ω → H} (hA : ProperHilbertGaussian μ A) (η : NNReal) :
    photocountFactorialCGF (hilbertPhotocountLaw hA η) =ᶠ[𝓝 0]
      fun t => cgf (fun ω => ‖A ω‖ ^ 2) μ ((η : ℝ) * t) := by
  have hNear : ∀ᶠ t : ℝ in 𝓝 0, (-1 : ℝ) < t := Ioi_mem_nhds (by norm_num)
  filter_upwards [hNear] with t ht
  unfold photocountFactorialCGF cgf
  rw [hilbertPhotocount_pgf_energy hA η (1 + t) (by linarith), add_sub_cancel_left]

omit [CompleteSpace H] in
private theorem hilbertPhotocount_mean_variance {A : Ω → H} (hA : ProperHilbertGaussian μ A) (η : NNReal)
    (hEnergy : MemLp (fun ω => ‖A ω‖ ^ 2) 2 μ) :
    let ρ := hilbertPhotocountLaw hA η
    let N := fun k : ℕ => (k : ℝ)
    (∫ k, N k ∂ρ) = (η : ℝ) * meanEnergy μ A ∧
    Var[N; ρ] = (∫ k, N k ∂ρ) + (η : ℝ) ^ 2 * Var[fun ω => ‖A ω‖ ^ 2; μ] := by
  let R := hilbertPhotocountRate η A
  let ν := μ.map R
  let r := fun x : NNReal => (x : ℝ)
  have hR : AEMeasurable R μ := generatingRate_aeMeasurable hA η
  letI : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map hR
  have hr : r ∘ R = fun ω => (η : ℝ) * ‖A ω‖ ^ 2 := funext (generatingRate_coe η A)
  have hrLp : MemLp r 2 ν := (memLp_map_measure_iff NNReal.continuous_coe.aestronglyMeasurable hR).mpr
    (hr.symm ▸ hEnergy.const_smul (η : ℝ))
  have hMean : (∫ x, r x ∂ν) = (η : ℝ) * meanEnergy μ A := by
    change (∫ x, r x ∂μ.map R) = _
    rw [integral_map hR NNReal.continuous_coe.aestronglyMeasurable]
    change (∫ x, (r ∘ R) x ∂μ) = _
    rw [hr, integral_const_mul]
    rfl
  have hVar : Var[r; ν] = (η : ℝ) ^ 2 * Var[fun ω => ‖A ω‖ ^ 2; μ] := by
    change Var[r; μ.map R] = _
    rw [variance_map NNReal.continuous_coe.measurable.aemeasurable hR, hr, variance_const_mul]
  have hCountLp := (mixed_poisson_memLp_two_iff ν).mpr hrLp
  have h := mixed_poisson_actual_variance ν hCountLp
  exact ⟨(mixed_poisson_real_mean ν).trans hMean, sub_eq_iff_eq_add'.mp (h.1.trans (h.2.1.trans hVar))⟩

end OpticalPGF

section FiniteSpectra

variable {ι : Type*} [Fintype ι]

/-- The finite-spectrum thermal count law at unit detection efficiency. -/
def finiteThermalPhotocountLaw (w : ι → ℝ) (hw : ∀ i, 0 < w i) : Measure ℕ :=
  hilbertPhotocountLaw (finite_field_proper_gaussian w hw) 1

private theorem photocountPGF_zero (ρ : Measure ℕ) : photocountPGF ρ 0 = ρ.real {0} := by
  unfold photocountPGF
  have hF : (fun n : ℕ => (0 : ℝ) ^ n) = ({0} : Set ℕ).indicator (fun _ => (1 : ℝ)) := by
    funext n
    cases n <;> simp
  rw [hF, integral_indicator (measurableSet_singleton 0), integral_const, smul_eq_mul, mul_one]
  simp [measureReal_def]

private theorem finiteThermalPhotocount_zero (w : ι → ℝ) (hw : ∀ i, 0 < w i) :
    (finiteThermalPhotocountLaw w hw).real {0} = ∏ i, (1 + w i)⁻¹ := by
  have h := (hilbertPhotocount_pgf_source finiteSpectrumBasis (finite_field_proper_gaussian w hw) w
    (finite_field_eigenvalues w hw) 1 0 (by constructor <;> norm_num)).2
  rw [photocountPGF_zero] at h
  simp only [NNReal.coe_one, one_mul, sub_zero, mul_one] at h
  rw [finiteThermalPhotocountLaw, h]
  have hPos : ({i : ι | 0 < w i} : Set ι).mulIndicator (fun i => (1 + w i)⁻¹) = fun i => (1 + w i)⁻¹ := by
    funext i
    exact Set.mulIndicator_of_mem (show i ∈ {j : ι | 0 < w j} from hw i) (fun j => (1 + w j)⁻¹)
  calc
    _ = ∏' i : ι, ({i : ι | 0 < w i} : Set ι).mulIndicator (fun i => (1 + w i)⁻¹) i :=
      tprod_subtype {i : ι | 0 < w i} (fun i => (1 + w i)⁻¹)
    _ = _ := by rw [hPos, tprod_fintype]

private theorem finiteThermalPhotocount_mean_variance (w : ι → ℝ) (hw : ∀ i, 0 < w i) :
    let ρ := finiteThermalPhotocountLaw w hw
    let N := fun k : ℕ => (k : ℝ)
    (∫ k, N k ∂ρ) = ∑ i, w i ∧ Var[N; ρ] = (∑ i, w i) + ∑ i, w i ^ 2 := by
  let hg := finite_field_proper_gaussian w hw
  have hQ : MemLp (fun p : FiniteSpectrumSample ι => ‖finiteSpectrumField p‖ ^ 2) 2 (finiteSpectrumMeasure w) :=
    memLp_of_mem_interior_integrableExpSet
      (eigen_energy_integrableExpSet_zero_interior finiteSpectrumBasis hg w (finite_field_eigenvalues w hw)) 2
  obtain ⟨hm, hv⟩ := finite_spectrum_actual_mean_variance w hw
  obtain ⟨hn, hVar⟩ := hilbertPhotocount_mean_variance hg 1 hQ
  have hn' : (∫ k : ℕ, (k : ℝ) ∂finiteThermalPhotocountLaw w hw) = ∑ i, w i := by
    simpa only [finiteThermalPhotocountLaw, NNReal.coe_one, one_mul, hm] using hn
  refine ⟨hn', ?_⟩
  have hn'' : (∫ k : ℕ, (k : ℝ) ∂hilbertPhotocountLaw hg 1) = ∑ i, w i := hn'
  simpa only [NNReal.coe_one, one_pow, one_mul, hn'', hv] using hVar

private theorem finiteThermalPhotocount_factorialCumulant (w : ι → ℝ) (hw : ∀ i, 0 < w i) (k : ℕ) :
    iteratedDeriv k (photocountFactorialCGF (finiteThermalPhotocountLaw w hw)) 0 =
      iteratedDeriv k (cgf (fun p : FiniteSpectrumSample ι => ‖finiteSpectrumField p‖ ^ 2)
        (finiteSpectrumMeasure w)) 0 := by
  simpa only [finiteThermalPhotocountLaw, NNReal.coe_one, one_mul] using
    (hilbertPhotocount_factorialCGF_local (finite_field_proper_gaussian w hw) 1).iteratedDeriv_eq k

/-- Math Workspace anchor: h-5e6eac8a2d0381af.
Math Workspace anchor: h-636c2ac350296cf8.
Exercise 14.4, for the two actual Gaussian illumination spectra and their measured count laws. -/
theorem finiteThermalPhotocount_spectra_exercise :
    let ρ := finiteThermalPhotocountLaw equalSpectrum33 spectrum33_positive
    let ν := finiteThermalPhotocountLaw unequalSpectrum411 spectrum411_positive
    let N := fun k : ℕ => (k : ℝ)
    ρ.real {0} = 1 / 16 ∧ ν.real {0} = 1 / 20 ∧
    iteratedDeriv 3 (photocountFactorialCGF ρ) 0 = 108 ∧ iteratedDeriv 3 (photocountFactorialCGF ν) 0 = 132 ∧
    (∫ k, N k ∂ρ) = 6 ∧ (∫ k, N k ∂ν) = 6 ∧ Var[N; ρ] = 24 ∧ Var[N; ν] = 24 ∧ ρ ≠ ν := by
  let ρ := finiteThermalPhotocountLaw equalSpectrum33 spectrum33_positive
  let ν := finiteThermalPhotocountLaw unequalSpectrum411 spectrum411_positive
  let N := fun k : ℕ => (k : ℝ)
  have hρZero : ρ.real {0} = 1 / 16 := by
    unfold ρ
    rw [finiteThermalPhotocount_zero]
    norm_num [Fin.prod_univ_succ, equalSpectrum33]
  have hνZero : ν.real {0} = 1 / 20 := by
    unfold ν
    rw [finiteThermalPhotocount_zero]
    norm_num [Fin.prod_univ_succ, unequalSpectrum411]
  have hC := spectrum33_411_actual_third_cumulants
  have hρC : iteratedDeriv 3 (photocountFactorialCGF ρ) 0 = 108 :=
    (finiteThermalPhotocount_factorialCumulant equalSpectrum33 spectrum33_positive 3).trans hC.1
  have hνC : iteratedDeriv 3 (photocountFactorialCGF ν) 0 = 132 :=
    (finiteThermalPhotocount_factorialCumulant unequalSpectrum411 spectrum411_positive 3).trans hC.2
  obtain ⟨h₁, h₂, h₃, h₄, _, _⟩ := spectrum33_411_powers
  have hρStats := finiteThermalPhotocount_mean_variance equalSpectrum33 spectrum33_positive
  have hνStats := finiteThermalPhotocount_mean_variance unequalSpectrum411 spectrum411_positive
  simp only [h₁, h₃] at hρStats
  simp only [h₂, h₄] at hνStats
  refine ⟨hρZero, hνZero, hρC, hνC, hρStats.1, hνStats.1,
    hρStats.2.trans (by norm_num), hνStats.2.trans (by norm_num), ?_⟩
  intro hEq
  have h := congrArg (fun q : Measure ℕ => q.real {0}) hEq
  change ρ.real {0} = ν.real {0} at h
  rw [hρZero, hνZero] at h
  norm_num at h

end FiniteSpectra

end MathLibrary.OpticalCoherence
