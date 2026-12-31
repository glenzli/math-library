import MathLibrary.OpticalCoherence.GaussianIntensityMoments
import MathLibrary.OpticalCoherence.FiniteProperGaussianWeighted

open MeasureTheory ProbabilityTheory Filter Matrix
open scoped ComplexConjugate ComplexOrder Matrix ProbabilityTheory

noncomputable section
namespace MathLibrary.OpticalCoherence

variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι] {μ : Measure Ω}

/-- An actual weighted sum of instantaneous intensities. -/
def gaussianWeightedIntensity (w : ι → ℝ) (A : Ω → EuclideanSpace ℂ ι) (ω : Ω) : ℝ :=
  ∑ i, w i * ‖(A ω).ofLp i‖ ^ 2

private theorem finiteWeightRoot_entry (w : ι → ℝ) (K : Matrix ι ι ℂ) (i j : ι) :
    (finiteWeightRoot w * K * finiteWeightRoot w) i j =
      (Real.sqrt (w i) : ℂ) * K i j * (Real.sqrt (w j) : ℂ) := by
  simp only [finiteWeightRoot, Matrix.mul_diagonal, Matrix.diagonal_mul]

private theorem finiteWeightRoot_entry_norm_sq (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (K : Matrix ι ι ℂ) (i j : ι) :
    ‖(finiteWeightRoot w * K * finiteWeightRoot w) i j‖ ^ 2 = w i * w j * ‖K i j‖ ^ 2 := by
  rw [finiteWeightRoot_entry, norm_mul, norm_mul, mul_pow, mul_pow, Complex.norm_real,
    Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (Real.sqrt_nonneg _),
    Real.sq_sqrt (hw i), Real.sq_sqrt (hw j)]
  ring

private theorem finiteOpticalHermitian_trace_sq {B : Matrix ι ι ℂ} (hB : B.IsHermitian) :
    (B ^ 2).trace = ((∑ i, ∑ j, ‖B i j‖ ^ 2 : ℝ) : ℂ) := by
  simp only [pow_two, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [← hB.apply j i]
  change B i j * conj (B i j) = _
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, pow_two]

/-- Math Workspace anchor: h-4462706922826132. The first two moments of actual weighted intensities. -/
theorem properGaussianWeightedIntensity_moments (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    {A : Ω → EuclideanSpace ℂ ι} (hA : HasGaussianLaw A μ)
    (hA₀ : ∀ i, ∫ ω, (A ω).ofLp i ∂μ = 0)
    (hproper : ∀ i j, opticalPseudoCorrelation μ (fun ω => (A ω).ofLp i) (fun ω => (A ω).ofLp j) = 0) :
    let B := finiteWeightRoot w * finiteRowCovariance μ A * finiteWeightRoot w
    B.PosSemidef ∧
      ((∫ ω, gaussianWeightedIntensity w A ω ∂μ : ℝ) : ℂ) = B.trace ∧
      (Var[gaussianWeightedIntensity w A; μ] : ℂ) = (B ^ 2).trace := by
  letI := hA.isProbabilityMeasure
  let F := finiteWeightedField w A
  let B := finiteWeightRoot w * finiteRowCovariance μ A * finiteWeightRoot w
  let E (i : ι) : Ω → ℂ := fun ω => (A ω).ofLp i
  let X (i : ι) : Ω → ℝ := fun ω => w i * ‖E i ω‖ ^ 2
  have hK (i j : ι) : finiteRowCovariance μ A i j = cross μ (E i) (E j) := rfl
  have hB : finiteRowCovariance μ F = B := finite_weighted_row_cov w A
  have hF : MemLp F 2 μ := hA.memLp_two.continuousLinearMap_comp (finiteWeightedMap w)
  have hBH : B.IsHermitian := by
    have h := (finite_column_cov_hermitian F hF).transpose
    rwa [finiteColumnCovariance, Matrix.transpose_transpose, hB] at h
  have hBP : B.PosSemidef := by
    have h := (finite_column_cov_psd F hF).transpose
    rwa [finiteColumnCovariance, Matrix.transpose_transpose, hB] at h
  have hE (i : ι) : HasGaussianLaw (E i) μ :=
    hA.map (PiLp.proj (𝕜 := ℝ) (p := 2) (β := fun _ : ι => ℂ) i)
  have hX (i : ι) : MemLp (X i) 2 μ := (gaussianInstantaneousIntensity_memLp (hE i)).const_smul (w i)
  have hdiag (i : ι) : B i i = ((w i * intensity μ (E i) : ℝ) : ℂ) := by
    dsimp only [B]
    rw [finiteWeightRoot_entry, hK, cross_self]
    calc
      _ = ((Real.sqrt (w i) ^ 2 : ℝ) : ℂ) * (intensity μ (E i) : ℂ) := by push_cast; ring
      _ = _ := by rw [Real.sq_sqrt (hw i), Complex.ofReal_mul]
  have hC (i j : ι) : cov[X i, X j; μ] = ‖B i j‖ ^ 2 := by
    have hc := finiteComplexGaussian_intensity_covariance hA hA₀ i j
    change cov[(fun ω => ‖E i ω‖ ^ 2), (fun ω => ‖E j ω‖ ^ 2); μ] =
      ‖cross μ (E i) (E j)‖ ^ 2 + ‖opticalPseudoCorrelation μ (E i) (E j)‖ ^ 2 at hc
    have hpr : opticalPseudoCorrelation μ (E i) (E j) = 0 := hproper i j
    dsimp only [X, B]
    rw [covariance_const_mul_left, covariance_const_mul_right, hc, hpr,
      finiteWeightRoot_entry_norm_sq _ hw, hK]
    simp only [norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero]
    ring
  change B.PosSemidef ∧ ((∫ ω, ∑ i, X i ω ∂μ : ℝ) : ℂ) = B.trace ∧
    (Var[fun ω => ∑ i, X i ω; μ] : ℂ) = (B ^ 2).trace
  refine ⟨hBP, ?_, ?_⟩
  · rw [integral_finset_sum _ (fun i _ => (hX i).integrable (by norm_num)), Complex.ofReal_sum]
    change (∑ i, ((∫ ω, X i ω ∂μ : ℝ) : ℂ)) = ∑ i, B i i
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hdiag i]
    exact congrArg Complex.ofReal (integral_const_mul (w i) (fun ω => ‖E i ω‖ ^ 2))
  · rw [variance_fun_sum hX, finiteOpticalHermitian_trace_sq hBH]
    congr 1
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hC i j

end MathLibrary.OpticalCoherence
