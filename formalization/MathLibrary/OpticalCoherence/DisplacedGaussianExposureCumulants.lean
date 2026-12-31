import MathLibrary.OpticalCoherence.DisplacedGaussianExposureTransform
import Mathlib.Probability.Moments.MGFAnalytic
import Mathlib.LinearAlgebra.Matrix.Trace

open MeasureTheory ProbabilityTheory Filter Set InnerProductSpace Matrix
open scoped NNReal ComplexConjugate ProbabilityTheory Topology BigOperators

noncomputable section
namespace MathLibrary.OpticalCoherence

private def displacedModeCGF (lam r t : ℝ) : ℝ := -Real.log (1 - t * lam) + t * r / (1 - t * lam)

private theorem inverse_affine_power_hasDerivAt (lam t : ℝ) (ht : 0 < 1 - t * lam) (n : ℕ) :
    HasDerivAt (fun x => ((1 - x * lam)⁻¹) ^ (n + 1))
      ((↑(n + 1) : ℝ) * lam * ((1 - t * lam)⁻¹) ^ (n + 2)) t := by
  have hD : HasDerivAt (fun x => 1 - x * lam) (-lam) t := by
    simpa using (hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_id t).mul_const lam)
  have hInv : HasDerivAt (fun x => (1 - x * lam)⁻¹) (lam * ((1 - t * lam)⁻¹) ^ 2) t := by
    convert hD.inv ht.ne' using 1
    rw [neg_neg, div_eq_mul_inv, inv_pow]
  convert hInv.fun_pow (n + 1) using 1
  simp only [Nat.add_sub_cancel]
  rw [pow_add _ n 2]
  ring

private theorem displaced_mode_cgf_hasDerivAt (lam r t : ℝ) (ht : 0 < 1 - t * lam) :
    HasDerivAt (displacedModeCGF lam r)
      (lam * (1 - t * lam)⁻¹ + r * ((1 - t * lam)⁻¹) ^ 2) t := by
  have hD : HasDerivAt (fun x => 1 - x * lam) (-lam) t := by
    simpa using (hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_id t).mul_const lam)
  have hLog := (hD.log ht.ne').neg
  have hFraction := ((hasDerivAt_id t).mul_const r).div hD ht.ne'
  convert hLog.add hFraction using 1
  dsimp
  field_simp [ht.ne']
  ring

private theorem affine_positive_near_zero (lam : ℝ) : ∀ᶠ t : ℝ in 𝓝 0, 0 < 1 - t * lam := by
  have hCont : Continuous (fun t : ℝ => 1 - t * lam) := by fun_prop
  exact (isOpen_lt continuous_const hCont).eventually_mem (by norm_num : 0 ∈ {t : ℝ | 0 < 1 - t * lam})

private theorem displaced_mode_cgf_derivatives (lam r : ℝ) (n : ℕ) :
    iteratedDeriv (n + 1) (displacedModeCGF lam r) =ᶠ[𝓝 0] fun t =>
      (n.factorial : ℝ) * lam ^ (n + 1) * ((1 - t * lam)⁻¹) ^ (n + 1) +
      ((n + 1).factorial : ℝ) * r * lam ^ n * ((1 - t * lam)⁻¹) ^ (n + 2) := by
  induction n with
  | zero =>
    rw [zero_add, iteratedDeriv_one]
    filter_upwards [affine_positive_near_zero lam] with t ht
    simpa using (displaced_mode_cgf_hasDerivAt lam r t ht).deriv
  | succ n ih =>
    rw [iteratedDeriv_succ]
    refine ih.deriv.trans ?_
    filter_upwards [affine_positive_near_zero lam] with t ht
    have hOne := (inverse_affine_power_hasDerivAt lam t ht n).const_mul ((n.factorial : ℝ) * lam ^ (n + 1))
    have hTwo := (inverse_affine_power_hasDerivAt lam t ht (n + 1)).const_mul
      (((n + 1).factorial : ℝ) * r * lam ^ n)
    change deriv (fun s => (n.factorial : ℝ) * lam ^ (n + 1) * ((1 - s * lam)⁻¹) ^ (n + 1) +
      ((n + 1).factorial : ℝ) * r * lam ^ n * ((1 - s * lam)⁻¹) ^ (n + 2)) t = _
    convert (hOne.add hTwo).deriv using 1
    simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, pow_succ]
    ring

private theorem displaced_mode_cgf_zero (lam r : ℝ) (n : ℕ) :
    iteratedDeriv (n + 1) (displacedModeCGF lam r) 0 =
      (n.factorial : ℝ) * lam ^ (n + 1) + ((n + 1).factorial : ℝ) * r * lam ^ n := by
  simpa only [zero_mul, sub_zero, inv_one, one_pow, mul_one] using
    (displaced_mode_cgf_derivatives lam r n).self_of_nhds

private theorem displaced_mode_cgf_contDiffAt (lam r : ℝ) (n : ℕ) :
    ContDiffAt ℝ n (displacedModeCGF lam r) 0 := by
  have hD : ContDiffAt ℝ n (fun t : ℝ => 1 - t * lam) 0 := by fun_prop
  have hNonzero : 1 - (0 : ℝ) * lam ≠ 0 := by norm_num
  have hNum : ContDiffAt ℝ n (fun t : ℝ => t * r) 0 := by fun_prop
  exact (hD.log hNonzero).neg.add (hNum.div hD hNonzero)

variable {Ω H : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem displaced_gaussian_exposure_cumulant_spectral {ι : Type*} [Fintype ι]
    (b : HilbertBasis ι ℂ H) {A : Ω → H} (hA : ProperHilbertGaussian μ A) (lam : ι → ℝ)
    (he : ∀ i, covariance μ A (b i) = (lam i : ℂ) • b i) (m : H) (n : ℕ) :
    iteratedDeriv (n + 1) (cgf (fun ω => ‖m + A ω‖ ^ 2) μ) 0 =
      (n.factorial : ℝ) * (∑ i, lam i ^ (n + 1)) +
      ((n + 1).factorial : ℝ) * (∑ i, ‖inner ℂ (b i) m‖ ^ 2 * lam i ^ n) := by
  let r (i : ι) := ‖inner ℂ (b i) m‖ ^ 2
  have hCGF : cgf (fun ω => ‖m + A ω‖ ^ 2) μ =ᶠ[𝓝 0]
      fun t => ∑ i, displacedModeCGF (lam i) (r i) t := by
    filter_upwards [eventually_all.mpr (fun i => affine_positive_near_zero (lam i))] with t ht
    have hPos : 0 < ∏ i, (1 - t * lam i) := Finset.prod_pos fun i _ => ht i
    unfold cgf
    rw [displaced_gaussian_exposure_transform_spectral b hA lam he m t (fun i => sub_pos.mp (ht i)),
      Real.log_mul (inv_ne_zero hPos.ne') (Real.exp_pos _).ne', Real.log_inv, Real.log_exp,
      Real.log_prod (fun i _ => (ht i).ne')]
    simp only [displacedModeCGF, Finset.sum_add_distrib, Finset.sum_neg_distrib, r]
  rw [hCGF.iteratedDeriv_eq (n + 1), iteratedDeriv_fun_sum (fun i _ => displaced_mode_cgf_contDiffAt (lam i) (r i) _)]
  simp_rw [displaced_mode_cgf_zero]
  rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_assoc]

/-- Math Workspace anchor: h-7622ec1f9ee65fdb.
Equation (15.2) in the covariance eigenbasis. The order is `n + 1`. -/
theorem displaced_gaussian_exposure_cumulant_source {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : HilbertBasis ι ℂ H) {A : Ω → H} (hA : ProperHilbertGaussian μ A) (lam : ι → ℝ)
    (he : ∀ i, covariance μ A (b i) = (lam i : ℂ) • b i) (m : H) (n : ℕ) :
    let K : Matrix ι ι ℂ := Matrix.diagonal fun i => (lam i : ℂ)
    let C (i : ι) := inner ℂ (b i) m
    iteratedDeriv (n + 1) (cgf (fun ω => ‖m + A ω‖ ^ 2) μ) 0 =
      ((n.factorial : ℂ) * Matrix.trace (K ^ (n + 1)) +
        ((n + 1).factorial : ℂ) * dotProduct (fun i => conj (C i)) (K ^ n *ᵥ C)).re := by
  let K : Matrix ι ι ℂ := Matrix.diagonal fun i => (lam i : ℂ)
  let C (i : ι) := inner ℂ (b i) m
  have hTrace : Matrix.trace (K ^ (n + 1)) = (↑(∑ i, lam i ^ (n + 1)) : ℂ) := by
    unfold K
    rw [Matrix.diagonal_pow, Matrix.trace_diagonal, Complex.ofReal_sum]
    congr 1
    funext i
    simp [Pi.pow_apply]
  have hQuad : dotProduct (fun i => conj (C i)) (K ^ n *ᵥ C) = (↑(∑ i, ‖C i‖ ^ 2 * lam i ^ n) : ℂ) := by
    unfold K
    rw [Matrix.diagonal_pow, dotProduct, Complex.ofReal_sum]
    simp_rw [Matrix.mulVec_diagonal]
    apply Finset.sum_congr rfl
    intro i _
    rw [Complex.ofReal_mul, Complex.sq_norm, Complex.normSq_eq_conj_mul_self, Complex.ofReal_pow, Pi.pow_apply]
    ring
  change _ = ((n.factorial : ℂ) * Matrix.trace (K ^ (n + 1)) +
    ((n + 1).factorial : ℂ) * dotProduct (fun i => conj (C i)) (K ^ n *ᵥ C)).re
  rw [hTrace, hQuad, displaced_gaussian_exposure_cumulant_spectral b hA lam he m n]
  simp only [← Complex.ofReal_natCast, ← Complex.ofReal_mul, ← Complex.ofReal_add, Complex.ofReal_re, C]

theorem displaced_gaussian_exposure_integrableExpSet {ι : Type*} [Fintype ι]
    (b : HilbertBasis ι ℂ H) {A : Ω → H} (hA : ProperHilbertGaussian μ A) (lam : ι → ℝ)
    (he : ∀ i, covariance μ A (b i) = (lam i : ℂ) • b i) (m : H) :
    0 ∈ interior (integrableExpSet (fun ω => ‖m + A ω‖ ^ 2) μ) := by
  rw [mem_interior_iff_mem_nhds]
  filter_upwards [eventually_all.mpr (fun i => affine_positive_near_zero (lam i))] with t ht
  exact displaced_gaussian_exposure_exp_integrable b hA lam he m t (fun i => sub_pos.mp (ht i))

/-- Math Workspace anchor: h-7622ec1f9ee65fdb.
The mean and variance clauses following (15.1), for the actual exposure law. -/
theorem displaced_gaussian_exposure_mean_variance {ι : Type*} [Fintype ι]
    (b : HilbertBasis ι ℂ H) {A : Ω → H} (hA : ProperHilbertGaussian μ A) (lam : ι → ℝ)
    (he : ∀ i, covariance μ A (b i) = (lam i : ℂ) • b i) (m : H) :
    (∫ ω, ‖m + A ω‖ ^ 2 ∂μ) = (∑ i, lam i) + ‖m‖ ^ 2 ∧
    Var[fun ω => ‖m + A ω‖ ^ 2; μ] = (∑ i, lam i ^ 2) + 2 * (∑ i, ‖inner ℂ (b i) m‖ ^ 2 * lam i) := by
  let Q := fun ω => ‖m + A ω‖ ^ 2
  have hExp : 0 ∈ interior (integrableExpSet Q μ) := displaced_gaussian_exposure_integrableExpSet b hA lam he m
  have hMean : deriv (cgf Q μ) 0 = ∫ ω, Q ω ∂μ := by rw [deriv_cgf_zero hExp, probReal_univ, div_one]
  have hVar : iteratedDeriv 2 (cgf Q μ) 0 = Var[Q; μ] := by
    rw [iteratedDeriv_two_cgf_eq_integral hExp, hMean,
      variance_eq_integral (aemeasurable_of_mem_interior_integrableExpSet hExp)]
    simp
  have hParseval := (hilbert_parseval_hasSum b m).tsum_eq
  rw [tsum_fintype] at hParseval
  have hFirst := displaced_gaussian_exposure_cumulant_spectral b hA lam he m 0
  have hSecond := displaced_gaussian_exposure_cumulant_spectral b hA lam he m 1
  change iteratedDeriv 1 (cgf Q μ) 0 = _ at hFirst
  change iteratedDeriv 2 (cgf Q μ) 0 = _ at hSecond
  rw [iteratedDeriv_one, hMean] at hFirst
  rw [hVar] at hSecond
  refine ⟨?_, ?_⟩
  · simpa [hParseval] using hFirst
  · simpa using hSecond

/-- Math Workspace anchor: h-14d54055bd60d06f.
Math Workspace anchor: h-f1ad032d7994dbd0.
Exercise 15.1, including the coherent contribution to the actual variance. -/
theorem displaced_single_mode_cumulants_exercise
    (b : HilbertBasis Unit ℂ H) {A : Ω → H} (hA : ProperHilbertGaussian μ A)
    (he : ∀ i, covariance μ A (b i) = (2 : ℂ) • b i) (m : H) (hm : ‖m‖ ^ 2 = 3) :
    let Q := fun ω => ‖m + A ω‖ ^ 2
    let Q₀ := fun ω => ‖A ω‖ ^ 2
    iteratedDeriv 1 (cgf Q μ) 0 = 5 ∧ iteratedDeriv 2 (cgf Q μ) 0 = 16 ∧
    iteratedDeriv 3 (cgf Q μ) 0 = 88 ∧ Var[Q; μ] = 16 ∧ Var[Q₀; μ] = 4 ∧
    Var[Q; μ] - Var[Q₀; μ] = 12 := by
  have hr : ‖inner ℂ (b ()) m‖ ^ 2 = 3 := by
    have h := (hilbert_parseval_hasSum b m).tsum_eq
    rw [tsum_fintype, Fintype.sum_unique, hm] at h
    exact h
  have hc (n : ℕ) := displaced_gaussian_exposure_cumulant_spectral b hA (fun _ => 2) (by simpa using he) m n
  have hv := (displaced_gaussian_exposure_mean_variance b hA (fun _ => 2) (by simpa using he) m).2
  have hv₀ := (displaced_gaussian_exposure_mean_variance b hA (fun _ => 2) (by simpa using he) 0).2
  have h1 := hc 0
  have h2 := hc 1
  have h3 := hc 2
  norm_num [Fintype.sum_unique, hr] at h1 h2 h3 hv hv₀
  simp only [iteratedDeriv_one]
  exact ⟨h1, h2, h3, hv, hv₀, by rw [hv, hv₀]; norm_num⟩

end MathLibrary.OpticalCoherence
