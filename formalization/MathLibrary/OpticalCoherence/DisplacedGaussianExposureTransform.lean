import MathLibrary.OpticalCoherence.HilbertGaussianModes
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

open MeasureTheory ProbabilityTheory Filter InnerProductSpace Matrix
open scoped NNReal ComplexConjugate ProbabilityTheory BigOperators

noncomputable section
namespace MathLibrary.OpticalCoherence

private theorem displaced_real_gaussian_square_transform (lam d t : ℝ) (hlam : 0 ≤ lam)
    (ht : t * lam < 1) :
    (∫ x, Real.exp (t * (x + d) ^ 2) ∂gaussianReal 0 (modeNormalVariance lam)) =
      (√(1 - t * lam))⁻¹ * Real.exp (t * d ^ 2 / (1 - t * lam)) := by
  by_cases hl : lam = 0
  · subst lam
    simp [modeNormalVariance]
  let D := 1 - t * lam
  have hD : 0 < D := sub_pos.mpr ht
  have hL : 0 < lam := lt_of_le_of_ne hlam (Ne.symm hl)
  let v := modeNormalVariance lam
  let w := Real.toNNReal (lam / (2 * D))
  let c := t * lam * d / D
  have hv : (v : ℝ) = lam / 2 := Real.coe_toNNReal _ (by positivity)
  have hw : (w : ℝ) = lam / (2 * D) := Real.coe_toNNReal _ (by positivity)
  have hv₀ : v ≠ 0 := by
    have h : 0 < (v : ℝ) := by rw [hv]; positivity
    exact_mod_cast h.ne'
  have hw₀ : w ≠ 0 := by
    have h : 0 < (w : ℝ) := by rw [hw]; positivity
    exact_mod_cast h.ne'
  have hExp (x : ℝ) : -(x ^ 2) / (2 * (lam / 2)) + t * (x + d) ^ 2 =
      t * d ^ 2 / D + -((x - c) ^ 2) / (2 * (lam / (2 * D))) := by
    dsimp [c]
    field_simp [hl, hD.ne']
    dsimp [D]
    ring
  have hPrefactor : (√(2 * Real.pi * (lam / (2 * D))))⁻¹ =
      √D * (√(2 * Real.pi * (lam / 2)))⁻¹ := by
    have hVariance : 2 * Real.pi * (lam / (2 * D)) = (Real.pi * lam) / D := by
      field_simp [hD.ne']
    rw [hVariance,
      show 2 * Real.pi * (lam / 2) = Real.pi * lam by ring,
      Real.sqrt_div (mul_nonneg Real.pi_pos.le hlam) D]
    have hRoot : √D ≠ 0 := (Real.sqrt_pos.mpr hD).ne'
    have hBase : √(Real.pi * lam) ≠ 0 := (Real.sqrt_pos.mpr (mul_pos Real.pi_pos hL)).ne'
    field_simp [hRoot, hBase]
  have hWeight (x : ℝ) : gaussianPDFReal 0 v x * Real.exp (t * (x + d) ^ 2) =
      ((√D)⁻¹ * Real.exp (t * d ^ 2 / D)) * gaussianPDFReal c w x := by
    rw [gaussianPDFReal, gaussianPDFReal, hv, hw, sub_zero, mul_assoc, ← Real.exp_add, hExp,
      Real.exp_add, hPrefactor]
    have hRoot : √D ≠ 0 := (Real.sqrt_pos.mpr hD).ne'
    field_simp [hRoot]
  change (∫ x, Real.exp (t * (x + d) ^ 2) ∂gaussianReal 0 v) = _
  rw [integral_gaussianReal_eq_integral_smul hv₀]
  simp_rw [smul_eq_mul, hWeight]
  rw [integral_const_mul, integral_gaussianPDFReal_eq_one _ hw₀, mul_one]

/-- The displaced intensity of one complex mode expressed in its real coordinates. -/
def displacedModeRadius (m : ℂ) (p : ℝ × ℝ) : ℝ := (p.1 + m.re) ^ 2 + (p.2 + m.im) ^ 2

theorem displaced_mode_energy_transform (lam : ℝ) (hlam : 0 ≤ lam) (m : ℂ) (t : ℝ)
    (ht : t * lam < 1) :
    (∫ p, Real.exp (t * displacedModeRadius m p) ∂modeGaussianPair lam) =
      (1 - t * lam)⁻¹ * Real.exp (t * ‖m‖ ^ 2 / (1 - t * lam)) := by
  unfold modeGaussianPair displacedModeRadius
  simp_rw [mul_add, Real.exp_add]
  rw [integral_prod_mul (fun x : ℝ => Real.exp (t * (x + m.re) ^ 2))
    (fun x : ℝ => Real.exp (t * (x + m.im) ^ 2)),
    displaced_real_gaussian_square_transform lam m.re t hlam ht,
    displaced_real_gaussian_square_transform lam m.im t hlam ht]
  let D := 1 - t * lam
  have hD : 0 < D := sub_pos.mpr ht
  change ((√D)⁻¹ * Real.exp (t * m.re ^ 2 / D)) * ((√D)⁻¹ * Real.exp (t * m.im ^ 2 / D)) = _
  rw [mul_mul_mul_comm, ← mul_inv, ← pow_two, Real.sq_sqrt hD.le, ← Real.exp_add, Complex.sq_norm,
    Complex.normSq_apply]
  congr 2
  simp only [pow_two]
  ring

variable {Ω H : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- The displaced Gaussian exposure transform in any finite covariance eigenbasis,
including every zero-eigenvalue displacement. -/
theorem displaced_gaussian_exposure_transform_spectral {ι : Type*} [Fintype ι]
    (b : HilbertBasis ι ℂ H) {A : Ω → H} (hA : ProperHilbertGaussian μ A) (lam : ι → ℝ)
    (he : ∀ i, covariance μ A (b i) = (lam i : ℂ) • b i) (m : H) (t : ℝ)
    (ht : ∀ i, t * lam i < 1) :
    mgf (fun ω => ‖m + A ω‖ ^ 2) μ t =
      (∏ i, (1 - t * lam i))⁻¹ * Real.exp (∑ i, t * ‖inner ℂ (b i) m‖ ^ 2 / (1 - t * lam i)) := by
  let C (i : ι) := inner ℂ (b i) m
  let g (i : ι) (p : ℝ × ℝ) := Real.exp (t * displacedModeRadius (C i) p)
  let X (i : ι) (ω : Ω) := g i (fieldModePair A (b i) ω)
  have hn := (covariance_eigen_trace b hA.memLp lam he).1
  have hg (i : ι) : Measurable (g i) := by unfold g displacedModeRadius; fun_prop
  have hPair (i : ι) : AEMeasurable (fieldModePair A (b i)) μ :=
    ((field_inner_memLp hA.memLp (b i)).continuousLinearMap_comp Complex.reCLM).aemeasurable.prodMk
      ((field_inner_memLp hA.memLp (b i)).continuousLinearMap_comp Complex.imCLM).aemeasurable
  have hX : iIndepFun X μ := (eigen_field_pairs_independent b hA lam he).comp g hg
  have hMeas (i : ι) : AEStronglyMeasurable (X i) μ :=
    ((hg i).comp_aemeasurable (hPair i)).aestronglyMeasurable
  have hnrm (ω : Ω) : ‖m + A ω‖ ^ 2 = ∑ i, displacedModeRadius (C i) (fieldModePair A (b i) ω) := by
    rw [← (hilbert_parseval_hasSum b (m + A ω)).tsum_eq, tsum_fintype]
    apply Finset.sum_congr rfl
    intro i _
    rw [inner_add_right, Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im]
    unfold displacedModeRadius fieldModePair C
    ring
  have hSingle (i : ι) : (∫ ω, X i ω ∂μ) =
      (1 - t * lam i)⁻¹ * Real.exp (t * ‖C i‖ ^ 2 / (1 - t * lam i)) := by
    change (∫ ω, g i (fieldModePair A (b i) ω) ∂μ) = _
    rw [← integral_map (hPair i) (hg i).aestronglyMeasurable, eigen_field_pair_law b hA lam he]
    exact displaced_mode_energy_transform (lam i) (hn i) (C i) t (ht i)
  unfold mgf
  simp_rw [hnrm, Finset.mul_sum, Real.exp_sum]
  change (∫ ω, ∏ i, X i ω ∂μ) = _
  rw [hX.integral_fun_prod_eq_prod_integral hMeas]
  simp_rw [hSingle]
  rw [Finset.prod_mul_distrib, Finset.prod_inv_distrib, ← Real.exp_sum]

/-- Math Workspace anchor: h-2f1b60443edeb00a.
Equation (15.1), with the actual finite-dimensional covariance matrix and the
coherent displacement represented in a covariance eigenbasis. -/
theorem displaced_gaussian_exposure_transform_source {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : HilbertBasis ι ℂ H) {A : Ω → H} (hA : ProperHilbertGaussian μ A) (lam : ι → ℝ)
    (he : ∀ i, covariance μ A (b i) = (lam i : ℂ) • b i) (m : H) (t : ℝ)
    (ht : ∀ i, t * lam i < 1) :
    let K : Matrix ι ι ℂ := Matrix.diagonal fun i => (lam i : ℂ)
    let S : Matrix ι ι ℂ := 1 - (t : ℂ) • K
    let C (i : ι) := inner ℂ (b i) m
    mgf (fun ω => ‖m + A ω‖ ^ 2) μ t =
      ((S.det)⁻¹ : ℂ).re * Real.exp (((t : ℂ) * dotProduct (fun i => conj (C i)) (S⁻¹ *ᵥ C)).re) := by
  let D (i : ι) := 1 - t * lam i
  let S : Matrix ι ι ℂ := 1 - (t : ℂ) • Matrix.diagonal (fun i => (lam i : ℂ))
  let C (i : ι) := inner ℂ (b i) m
  have hS : S = Matrix.diagonal (fun i => (D i : ℂ)) := by
    unfold S
    rw [← Matrix.diagonal_one, ← Matrix.diagonal_smul, Matrix.diagonal_sub]
    congr 1
    funext i
    change (1 : ℂ) - (t : ℂ) * (lam i : ℂ) = (D i : ℂ)
    simp [D]
  have hInv : S⁻¹ = Matrix.diagonal (fun i => (D i : ℂ)⁻¹) := by
    apply Matrix.inv_eq_right_inv
    rw [hS, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext i
    have hPos : 0 < D i := sub_pos.mpr (ht i)
    exact mul_inv_cancel₀ (by exact_mod_cast hPos.ne')
  have hDet : ((S.det)⁻¹ : ℂ).re = (∏ i, D i)⁻¹ := by
    rw [hS, Matrix.det_diagonal, ← Complex.ofReal_prod, ← Complex.ofReal_inv, Complex.ofReal_re]
  have hQuad : ((t : ℂ) * dotProduct (fun i => conj (C i)) (S⁻¹ *ᵥ C)).re =
      ∑ i, t * ‖C i‖ ^ 2 / D i := by
    rw [hInv, dotProduct, Finset.mul_sum]
    simp_rw [Matrix.mulVec_diagonal]
    change Complex.reCLM (∑ i, (t : ℂ) * (conj (C i) * ((D i : ℂ)⁻¹ * C i))) = _
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    have hTerm : (t : ℂ) * (conj (C i) * ((D i : ℂ)⁻¹ * C i)) =
        (↑(t * ‖C i‖ ^ 2 / D i) : ℂ) := by
      rw [Complex.ofReal_div, Complex.ofReal_mul, Complex.sq_norm, Complex.normSq_eq_conj_mul_self, div_eq_mul_inv]
      ring
    rw [hTerm]
    rfl
  change mgf (fun ω => ‖m + A ω‖ ^ 2) μ t = _
  rw [hDet, hQuad]
  exact displaced_gaussian_exposure_transform_spectral b hA lam he m t ht

/-- Math Workspace anchor: h-2f1b60443edeb00a.
The exponential moment in (15.1) is integrable throughout its stated domain. -/
theorem displaced_gaussian_exposure_exp_integrable {ι : Type*} [Fintype ι]
    (b : HilbertBasis ι ℂ H) {A : Ω → H} (hA : ProperHilbertGaussian μ A) (lam : ι → ℝ)
    (he : ∀ i, covariance μ A (b i) = (lam i : ℂ) • b i) (m : H) (t : ℝ)
    (ht : ∀ i, t * lam i < 1) : Integrable (fun ω => Real.exp (t * ‖m + A ω‖ ^ 2)) μ := by
  by_contra h
  have hMGF := displaced_gaussian_exposure_transform_spectral b hA lam he m t ht
  unfold mgf at hMGF
  rw [integral_undef h] at hMGF
  have hPos : 0 < ∏ i, (1 - t * lam i) := Finset.prod_pos fun i _ => sub_pos.mpr (ht i)
  exact (mul_pos (inv_pos.mpr hPos) (Real.exp_pos _)).ne' hMGF.symm

end MathLibrary.OpticalCoherence
