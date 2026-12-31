import MathLibrary.OpticalCoherence.PhotocountFactorialCumulants

open MeasureTheory ProbabilityTheory Filter Set InnerProductSpace
open scoped NNReal ProbabilityTheory Topology

noncomputable section
namespace MathLibrary.OpticalCoherence

private theorem count_exp_pow (s : ℝ) (k : ℕ) : Real.exp (s * k) = Real.exp s ^ k := by
  rw [mul_comm, Real.exp_nat_mul]

private theorem count_cgf_eq_factorial_cgf (ρ : Measure ℕ) :
    cgf (fun k : ℕ => (k : ℝ)) ρ = fun s => photocountFactorialCGF ρ (Real.exp s - 1) := by
  funext s
  unfold cgf mgf photocountFactorialCGF photocountPGF
  rw [show 1 + (Real.exp s - 1) = Real.exp s by ring]
  congr 1
  exact integral_congr_ae (Eventually.of_forall (count_exp_pow s))

private theorem cgf_exp_shift_derivatives {f : ℝ → ℝ} (hf : AnalyticAt ℝ f 0) :
    deriv (fun s => f (Real.exp s - 1)) 0 = deriv f 0 ∧
    iteratedDeriv 2 (fun s => f (Real.exp s - 1)) 0 = iteratedDeriv 2 f 0 + deriv f 0 := by
  let g := fun s : ℝ => Real.exp s - 1
  have hg (s : ℝ) : HasDerivAt g (Real.exp s) s := (Real.hasDerivAt_exp s).sub_const 1
  have hg0 : g 0 = 0 := by simp [g]
  have hgt : Tendsto g (𝓝 0) (𝓝 0) := by
    simpa only [hg0] using ((hg 0).continuousAt.tendsto : Tendsto g (𝓝 0) (𝓝 (g 0)))
  have hDeriv : deriv (fun s => f (g s)) =ᶠ[𝓝 0] fun s => deriv f (g s) * Real.exp s := by
    filter_upwards [hgt.eventually hf.eventually_analyticAt] with s hs
    exact (hs.differentiableAt.hasDerivAt.comp s (hg s)).deriv
  have hFirst : deriv (fun s => f (g s)) 0 = deriv f 0 := by
    simpa only [hg0, Real.exp_zero, mul_one] using hDeriv.self_of_nhds
  have hF' : HasDerivAt (deriv f) (deriv (deriv f) (g 0)) (g 0) := by
    rw [hg0]
    exact hf.deriv.differentiableAt.hasDerivAt
  have hSecond := ((hF'.comp 0 (hg 0)).mul (Real.hasDerivAt_exp 0)).deriv
  refine ⟨hFirst, ?_⟩
  simp only [show (2 : ℕ) = 1 + 1 by decide, iteratedDeriv_succ, iteratedDeriv_zero]
  change deriv (deriv (fun s => f (g s))) 0 = _
  rw [hDeriv.deriv_eq]
  simpa only [Function.comp_apply, Real.exp_zero, hg0, mul_one] using hSecond

/-- Math Workspace anchor: h-e597ea793b02eb6d.
Equation (14.3) for the actual Hilbert-field count distribution. The ordinary
count cumulants come from substituting `exp s - 1` in the factorial CGF. -/
theorem hilbertPhotocount_mean_excess_variance_source
    {Ω H ι : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [Countable ι] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (b : HilbertBasis ι ℂ H) {A : Ω → H} (hA : ProperHilbertGaussian μ A) (lam : ι → ℝ)
    (he : ∀ i, covariance μ A (b i) = (lam i : ℂ) • b i) (η : NNReal) :
    let ρ := hilbertPhotocountLaw hA η
    let N := fun k : ℕ => (k : ℝ)
    let Q := fun ω => ‖A ω‖ ^ 2
    (∫ k, N k ∂ρ) = (η : ℝ) * ∫ ω, Q ω ∂μ ∧
    Var[N; ρ] - (∫ k, N k ∂ρ) = (η : ℝ) ^ 2 * Var[Q; μ] := by
  let ρ := hilbertPhotocountLaw hA η
  let N := fun k : ℕ => (k : ℝ)
  let Q := fun ω => ‖A ω‖ ^ 2
  let F := photocountFactorialCGF ρ
  letI : IsProbabilityMeasure ρ := by unfold ρ hilbertPhotocountLaw; infer_instance
  have hQ : 0 ∈ interior (integrableExpSet Q μ) := eigen_energy_integrableExpSet_zero_interior b hA lam he
  have hF : AnalyticAt ℝ F 0 := by
    have hComp : AnalyticAt ℝ (fun s : ℝ => (η : ℝ) * s) 0 := by fun_prop
    have hCGF : AnalyticAt ℝ (cgf Q μ) ((η : ℝ) * 0) := by simpa only [mul_zero] using analyticAt_cgf hQ
    exact (hCGF.comp hComp).congr (hilbertPhotocount_factorialCGF_local hA η).symm
  have hN : 0 ∈ interior (integrableExpSet N ρ) := by
    have hg : Continuous (fun s : ℝ => Real.exp s - 1) := by fun_prop
    have ht : Tendsto (fun s : ℝ => Real.exp s - 1) (𝓝 0) (𝓝 0) := by
      simpa only [Real.exp_zero, sub_self] using (hg.continuousAt (x := (0 : ℝ))).tendsto
    rw [mem_interior_iff_mem_nhds]
    filter_upwards [ht.eventually (hilbertPhotocount_factorialMGF_source b hA lam he η)] with s hs
    have hPow := hs.2.1
    change Integrable (fun k : ℕ => Real.exp (s * (k : ℝ))) ρ
    refine hPow.congr (Eventually.of_forall fun k => ?_)
    change (1 + (Real.exp s - 1)) ^ k = Real.exp (s * (k : ℝ))
    rw [show 1 + (Real.exp s - 1) = Real.exp s by ring, count_exp_pow]
  have hNmean : deriv (cgf N ρ) 0 = ∫ k, N k ∂ρ := by simp [deriv_cgf_zero hN]
  have hNvar : iteratedDeriv 2 (cgf N ρ) 0 = Var[N; ρ] := by
    rw [iteratedDeriv_two_cgf_eq_integral hN, hNmean,
      variance_eq_integral (Measurable.of_discrete : Measurable N).aemeasurable]
    simp
  obtain ⟨hFirst, hSecond⟩ := cgf_exp_shift_derivatives hF
  rw [← count_cgf_eq_factorial_cgf ρ] at hFirst hSecond
  have hScale₁ := hilbertPhotocount_factorialCumulant_source hA η 1
  have hScale₂ := hilbertPhotocount_factorialCumulant_source hA η 2
  change iteratedDeriv 1 F 0 = (η : ℝ) ^ 1 * iteratedDeriv 1 (cgf Q μ) 0 at hScale₁
  change iteratedDeriv 2 F 0 = (η : ℝ) ^ 2 * iteratedDeriv 2 (cgf Q μ) 0 at hScale₂
  rw [iteratedDeriv_one, iteratedDeriv_one, pow_one, deriv_cgf_zero hQ] at hScale₁
  simp only [probReal_univ, div_one] at hScale₁
  rw [(eigen_energy_mean_variance b hA lam he).2.1] at hScale₂
  rw [hNmean] at hFirst
  rw [hNvar] at hSecond
  exact ⟨hFirst.trans hScale₁, by linarith⟩

end MathLibrary.OpticalCoherence
