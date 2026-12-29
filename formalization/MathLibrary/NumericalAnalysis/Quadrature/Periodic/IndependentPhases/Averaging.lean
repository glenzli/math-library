import MathLibrary.NumericalAnalysis.Quadrature.Periodic.PoissonKernel.Exact
import Mathlib.Probability.Moments.Variance
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # Averaging independent uniform shifts of the Poisson-kernel grid -/

open Finset MeasureTheory ProbabilityTheory Set

namespace MathLibrary.NumericalAnalysis.Quadrature.Periodic

noncomputable section

/-- The actual real sample mean offset by its exact integral, one. -/
def poissonSampleError (r : ℝ) (N : ℕ) (t : ℝ) : ℝ :=
  sampleMean N (poissonKernel r) t - 1

private theorem poisson_sample_complex (r : ℝ) (N : ℕ) (t : ℝ) :
    complexSampleMean N (fun x => (poissonKernel r x : ℂ)) t =
      (sampleMean N (poissonKernel r) t : ℂ) := by
  simp [complexSampleMean, sampleMean]

private theorem poisson_error_complex {r : ℝ} (hr : 0 < r) (small : r < 1) (N : ℕ) (t : ℝ) :
    periodicError N (fun x => (poissonKernel r x : ℂ)) t = (poissonSampleError r N t : ℂ) := by
  rw [periodicError, poissonKernel_periodMean hr small, poisson_sample_complex, poissonSampleError]
  push_cast
  rfl

private theorem poisson_representation {r : ℝ} (hr : 0 < r) (small : r < 1) (t : ℝ) :
    (poissonKernel r t : ℂ) = ∑' k : ℤ,
      fourierCoefficient (fun x => (poissonKernel r x : ℂ)) k * fourierMode k t := by
  simp_rw [poissonKernel_fourier_coefficient hr small]
  exact poissonKernel_fourier_series hr small t

private theorem poisson_absolute {r : ℝ} (hr : 0 < r) (small : r < 1) :
    Summable (fun k => ‖fourierCoefficient (fun x => (poissonKernel r x : ℂ)) k‖) := by
  simp_rw [poissonKernel_fourier_coefficient hr small]
  exact summable_poissonCoefficient hr small

private theorem poisson_error_continuous {r : ℝ} (hr : 0 < r) (small : r < 1)
    {N : ℕ} (positive : 0 < N) : Continuous (poissonSampleError r N) := by
  have h := Complex.continuous_re.comp (continuous_periodicError positive
    (poisson_absolute hr small) (poisson_representation hr small))
  change Continuous (fun t => (periodicError N (fun x => (poissonKernel r x : ℂ)) t).re) at h
  simpa only [poisson_error_complex hr small, Complex.ofReal_re] using h

private theorem poisson_error_memLp {r : ℝ} (hr : 0 < r) (small : r < 1)
    {N : ℕ} (positive : 0 < N) : MemLp (poissonSampleError r N) 2 (shiftLaw N) := by
  letI := shiftLaw_isProbability positive
  have continuous := poisson_error_continuous hr small positive
  obtain ⟨u, _, max⟩ := isCompact_Icc.exists_isMaxOn
    (show (Icc (0 : ℝ) (gridPeriod N)).Nonempty from ⟨0, le_rfl, (gridPeriod_positive positive).le⟩)
    continuous.norm.continuousOn
  exact MemLp.of_bound continuous.aestronglyMeasurable ‖poissonSampleError r N u‖
    (ae_cond_of_forall_mem measurableSet_Icc (fun t ht => max ht))

/-- Math Workspace anchor: h-60e4218ead15150c
The real Poisson-kernel quadrature error has expectation zero. -/
theorem poissonSampleError_expectation {r : ℝ} (hr : 0 < r) (small : r < 1)
    {N : ℕ} (positive : 0 < N) :
    (∫ t, poissonSampleError r N t ∂shiftLaw N) = 0 := by
  letI := shiftLaw_isProbability positive
  have h := random_shift_unbiased positive (poisson_absolute hr small) (poisson_representation hr small)
  simp_rw [poisson_sample_complex, poissonKernel_periodMean hr small, integral_complex_ofReal] at h
  have expectation : (∫ t, sampleMean N (poissonKernel r) t ∂shiftLaw N) = 1 :=
    Complex.ofReal_injective (h.trans Complex.ofReal_one.symm)
  have hg := (poisson_error_memLp hr small positive).integrable (by norm_num)
  have integrable : Integrable (sampleMean N (poissonKernel r)) (shiftLaw N) := by
    have sum : (fun t => poissonSampleError r N t + (1 : ℝ)) = sampleMean N (poissonKernel r) := by
      funext t
      simp [poissonSampleError]
    exact sum ▸ hg.add (integrable_const _)
  simp_rw [poissonSampleError]
  rw [integral_sub integrable (integrable_const _), expectation, integral_const]
  simp

private theorem poisson_geometric_energy {r : ℝ} (hr : 0 < r) (small : r < 1)
    {N : ℕ} (positive : 0 < N) :
    (∑' k : {k : ℤ // k ≠ 0}, ‖poissonCoefficient r (k.val * (N : ℤ))‖ ^ 2) =
      2 * r ^ (2 * N) / (1 - r ^ (2 * N)) := by
  let q := r ^ (2 * N)
  have q_pos : 0 < q := pow_pos hr _
  have q_lt : q < 1 := pow_lt_one₀ hr.le small (by omega)
  have normed (k : ℤ) : ‖poissonCoefficient r (k * (N : ℤ))‖ ^ 2 = q ^ k.natAbs := by
    rw [poissonCoefficient, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hr.le _),
      Int.natAbs_mul, Int.natAbs_natCast, ← pow_mul, show q = r ^ (2 * N) from rfl, ← pow_mul]
    congr 1
    ring
  simp_rw [normed]
  let g := fun k : ℤ => q ^ k.natAbs
  have summable : Summable g := by
    simpa only [g, poissonCoefficient, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (pow_nonneg q_pos.le _)] using
      summable_poissonCoefficient q_pos q_lt
  have full : (∑' k : ℤ, g k) = poissonKernel q 0 := by
    apply Complex.ofReal_injective
    rw [poissonKernel_fourier_series q_pos q_lt, Complex.ofReal_tsum]
    simp [g, poissonCoefficient, fourierMode]
  have split := summable.sum_add_tsum_subtype_compl ({0} : Finset ℤ)
  simp only [Finset.sum_singleton, g, Int.natAbs_zero, pow_zero] at split
  rw [full] at split
  have nonzero : (∑' k : {k : ℤ // k ≠ 0}, g k.val) = poissonKernel q 0 - 1 := by
    apply eq_sub_iff_add_eq.mpr
    rw [add_comm, ← split]
    congr 1
    exact tsum_congr_subtype g (fun _ => (not_congr Finset.mem_singleton).symm)
  change (∑' k : {k : ℤ // k ≠ 0}, g k.val) = 2 * q / (1 - q)
  rw [nonzero, poissonKernel, Real.cos_zero, mul_one]
  have hden : (1 - 2 * q + q ^ 2) = (1 - q) ^ 2 := by ring
  rw [hden]
  field_simp [(sub_pos.mpr q_lt).ne']
  ring

/-- Math Workspace anchor: h-60e4218ead15150c
The squared error under one genuine uniform shift is the textbook's geometric fraction. -/
theorem poissonSampleError_mean_square {r : ℝ} (hr : 0 < r) (small : r < 1)
    {N : ℕ} (positive : 0 < N) :
    (∫ t, (poissonSampleError r N t) ^ 2 ∂shiftLaw N) =
      2 * r ^ (2 * N) / (1 - r ^ (2 * N)) := by
  have mean := random_shift_mean_square positive (poisson_absolute hr small)
    (poisson_representation hr small)
  simp_rw [poisson_error_complex hr small, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    poissonKernel_fourier_coefficient hr small] at mean
  exact mean.trans (poisson_geometric_energy hr small positive)

/-- Math Workspace anchor: h-a228d31243aa8f16
Averaging independent identically distributed shifts divides the mean square by their count. -/
theorem poisson_independent_shift_mean_square {r : ℝ} (hr : 0 < r) (small : r < 1)
    {N m : ℕ} (positive : 0 < N) (m_pos : 0 < m) :
    (∫ ω : Fin m → ℝ, ((∑ i : Fin m, poissonSampleError r N (ω i)) / (m : ℝ)) ^ 2
      ∂Measure.pi (fun _ : Fin m => shiftLaw N)) =
      2 * r ^ (2 * N) / ((m : ℝ) * (1 - r ^ (2 * N))) := by
  letI := shiftLaw_isProbability positive
  let μ : Measure (Fin m → ℝ) := Measure.pi (fun _ : Fin m => shiftLaw N)
  let E := poissonSampleError r N
  let S : (Fin m → ℝ) → ℝ := fun ω => ∑ i : Fin m, E (ω i)
  let A := fun ω => S ω / (m : ℝ)
  have hE : MemLp E 2 (shiftLaw N) := poisson_error_memLp hr small positive
  have E_cont : Continuous E := poisson_error_continuous hr small positive
  have E_zero : (∫ x, E x ∂shiftLaw N) = 0 := poissonSampleError_expectation hr small positive
  have coord (i : Fin m) : MeasurePreserving (Function.eval i) μ (shiftLaw N) :=
    measurePreserving_eval (fun _ : Fin m => shiftLaw N) i
  have mean_coord (i : Fin m) : (∫ ω : Fin m → ℝ, E (ω i) ∂μ) = 0 := by
    have mapped := integral_map (μ := μ) (f := E) (coord i).measurable.aemeasurable
      E_cont.aestronglyMeasurable
    rw [(coord i).map_eq] at mapped
    exact mapped.symm.trans E_zero
  have mean_sum : (∫ ω, S ω ∂μ) = 0 := by
    have hi (i : Fin m) : Integrable (fun ω : Fin m → ℝ => E (ω i)) μ :=
      (coord i).integrable_comp_of_integrable (hE.integrable (by norm_num))
    change (∫ ω, ∑ i : Fin m, E (ω i) ∂μ) = 0
    rw [integral_finset_sum (univ : Finset (Fin m)) (fun i _ => hi i)]
    simp only [mean_coord, sum_const_zero]
  have mean_avg : (∫ ω, A ω ∂μ) = 0 := by
    rw [show A = (fun ω => S ω / (m : ℝ)) from rfl, integral_div, mean_sum, zero_div]
  have cont : Continuous A := by
    have hS : Continuous S := by
      simp only [S]
      exact continuous_finset_sum _ (fun i _ => E_cont.comp (continuous_apply i))
    exact hS.div_const _
  have var_i : variance E (shiftLaw N) = 2 * r ^ (2 * N) / (1 - r ^ (2 * N)) := by
    exact (variance_of_integral_eq_zero hE.aemeasurable E_zero).trans
      (poissonSampleError_mean_square hr small positive)
  have var_sum : variance S μ = (m : ℝ) * (2 * r ^ (2 * N) / (1 - r ^ (2 * N))) := by
    have independent := variance_sum_pi (ι := Fin m) (μ := fun _ => shiftLaw N)
      (X := fun _ => E) (fun _ => hE)
    have hS : (∑ i : Fin m, fun ω : Fin m → ℝ => E (ω i)) = S := by
      funext ω
      simp [S, sum_apply]
    simpa [hS, var_i, nsmul_eq_mul] using independent
  change (∫ ω, A ω ^ 2 ∂μ) = _
  rw [← variance_of_integral_eq_zero cont.measurable.aemeasurable mean_avg]
  have normA : A = fun ω => S ω * (m : ℝ)⁻¹ := funext (fun ω => div_eq_mul_inv _ _)
  rw [normA, variance_mul_const, var_sum]
  have hm : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m_pos.ne'
  have hrn : 1 - r ^ (2 * N) ≠ 0 := (sub_pos.mpr (pow_lt_one₀ hr.le small (by omega))).ne'
  field_simp [hm, hrn]

end

end MathLibrary.NumericalAnalysis.Quadrature.Periodic
