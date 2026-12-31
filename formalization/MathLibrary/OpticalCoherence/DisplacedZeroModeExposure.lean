import MathLibrary.OpticalCoherence.DisplacedGaussianExposureCumulants

open MeasureTheory ProbabilityTheory Filter Set InnerProductSpace
open scoped NNReal ProbabilityTheory Topology BigOperators

noncomputable section
namespace MathLibrary.OpticalCoherence

/-- The ordered covariance spectrum `(0, 1)` from Exercise 15.2. -/
def nullAndPositiveSpectrum (i : Fin 2) : ℝ := if i = 0 then 0 else 1

private theorem positive_gaussian_open_support {v : NNReal} (hv : v ≠ 0) :
    Measure.IsOpenPosMeasure (gaussianReal 0 v) := by
  apply Measure.AbsolutelyContinuous.isOpenPosMeasure (μ := volume)
  intro s hs
  rw [gaussianReal_of_var_ne_zero _ hv, withDensity_apply_eq_zero (measurable_gaussianPDF _ _)] at hs
  have hSupp : {x | gaussianPDF 0 v x ≠ 0} = Set.univ := by
    ext x
    simp [(gaussianPDF_pos 0 hv x).ne']
  rwa [hSupp, univ_inter] at hs

private theorem unit_mode_displaced_radius_pos (m : ℂ) {ε : ℝ} (hε : 0 < ε) :
    0 < modeGaussianPair 1 {p | displacedModeRadius m p < ε} := by
  letI : Measure.IsOpenPosMeasure (gaussianReal 0 (modeNormalVariance 1)) :=
    positive_gaussian_open_support (by norm_num [modeNormalVariance])
  letI : Measure.IsOpenPosMeasure (modeGaussianPair 1) := by
    unfold modeGaussianPair
    infer_instance
  have hCont : Continuous (displacedModeRadius m) := by unfold displacedModeRadius; fun_prop
  exact (isOpen_lt hCont continuous_const).measure_pos _ ⟨(-m.re, -m.im), by simp [displacedModeRadius, hε]⟩

variable {Ω H : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Math Workspace anchor: h-797b3972071d63d4.
Math Workspace anchor: h-8fdb6fd372e2b374.
Exercise 15.2. The null-direction shift adds a constant to the actual exposure,
while shifting the excited direction leaves zero in the support. -/
theorem displaced_zero_mode_exposure_exercise (b : HilbertBasis (Fin 2) ℂ H)
    {A : Ω → H} (hA : ProperHilbertGaussian μ A)
    (he : ∀ i, covariance μ A (b i) = (nullAndPositiveSpectrum i : ℂ) • b i) :
    let Q₀ := fun ω => ‖(2 : ℂ) • b 0 + A ω‖ ^ 2
    let Q₁ := fun ω => ‖(2 : ℂ) • b 1 + A ω‖ ^ 2
    (∀ t : ℝ, t < 1 → mgf Q₀ μ t = Real.exp (4 * t) / (1 - t)) ∧
    (∀ t : ℝ, t < 1 → mgf Q₁ μ t = Real.exp (4 * t / (1 - t)) / (1 - t)) ∧
    (∫ ω, Q₀ ω ∂μ) = 5 ∧ (∫ ω, Q₁ ω ∂μ) = 5 ∧ Var[Q₀; μ] = 1 ∧ Var[Q₁; μ] = 9 ∧
    (∀ᵐ ω ∂μ, 4 ≤ Q₀ ω) ∧ (∀ ε : ℝ, 0 < ε → 0 < μ {ω | Q₀ ω < 4 + ε}) ∧
    (∀ ε : ℝ, 0 < ε → 0 < μ {ω | Q₁ ω < ε}) := by
  let m₀ : H := (2 : ℂ) • b 0
  let m₁ : H := (2 : ℂ) • b 1
  let Q₀ := fun ω => ‖m₀ + A ω‖ ^ 2
  let Q₁ := fun ω => ‖m₁ + A ω‖ ^ 2
  have hCoeff (i j : Fin 2) : inner ℂ (b i) ((2 : ℂ) • b j) = if i = j then 2 else 0 := by
    rw [inner_smul_right, orthonormal_iff_ite.mp b.orthonormal]
    split_ifs <;> simp
  have hNorm (x : H) : ‖x‖ ^ 2 = ‖inner ℂ (b 0) x‖ ^ 2 + ‖inner ℂ (b 1) x‖ ^ 2 := by
    have h := (hilbert_parseval_hasSum b x).tsum_eq
    rw [tsum_fintype, Fin.sum_univ_two] at h
    exact h.symm
  have hNull : covariance μ A (b 0) = 0 := by rw [he]; simp [nullAndPositiveSpectrum]
  have hZero := zero_eigen_coefficient hA.memLp (b 0) hNull
  have hPair : AEMeasurable (fieldModePair A (b 1)) μ :=
    ((field_inner_memLp hA.memLp (b 1)).continuousLinearMap_comp Complex.reCLM).aemeasurable.prodMk
      ((field_inner_memLp hA.memLp (b 1)).continuousLinearMap_comp Complex.imCLM).aemeasurable
  have hPairLaw : μ.map (fieldModePair A (b 1)) = modeGaussianPair 1 := by
    rw [eigen_field_pair_law b hA nullAndPositiveSpectrum he]
    norm_num [nullAndPositiveSpectrum]
  have hRadius (m : ℂ) (ω : Ω) : ‖m + inner ℂ (b 1) (A ω)‖ ^ 2 =
      displacedModeRadius m (fieldModePair A (b 1) ω) := by
    rw [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im]
    unfold displacedModeRadius fieldModePair
    ring
  have hQ₀ : Q₀ =ᵐ[μ] fun ω => 4 + displacedModeRadius 0 (fieldModePair A (b 1) ω) := by
    filter_upwards [hZero] with ω hω
    change ‖(2 : ℂ) • b 0 + A ω‖ ^ 2 = _
    have h0 : inner ℂ (b 0) (A ω) = 0 := hω
    rw [hNorm, inner_add_right, inner_add_right, hCoeff, hCoeff, h0]
    norm_num [← hRadius]
  have hQ₁ : Q₁ =ᵐ[μ] fun ω => displacedModeRadius 2 (fieldModePair A (b 1) ω) := by
    filter_upwards [hZero] with ω hω
    change ‖(2 : ℂ) • b 1 + A ω‖ ^ 2 = _
    have h0 : inner ℂ (b 0) (A ω) = 0 := hω
    rw [hNorm, inner_add_right, inner_add_right, hCoeff, hCoeff, h0]
    norm_num [← hRadius]
  have hSupport (m : ℂ) {ε : ℝ} (hε : 0 < ε) :
      0 < μ {ω | displacedModeRadius m (fieldModePair A (b 1) ω) < ε} := by
    have hCont : Continuous (displacedModeRadius m) := by unfold displacedModeRadius; fun_prop
    have hSet : MeasurableSet {p | displacedModeRadius m p < ε} := (isOpen_lt hCont continuous_const).measurableSet
    have hPos := unit_mode_displaced_radius_pos m hε
    rwa [← hPairLaw, Measure.map_apply_of_aemeasurable hPair hSet] at hPos
  have hDom (t : ℝ) (ht : t < 1) (i : Fin 2) : t * nullAndPositiveSpectrum i < 1 := by
    by_cases hi : i = 0 <;> simp [nullAndPositiveSpectrum, hi, ht]
  have hMom₀ := displaced_gaussian_exposure_mean_variance b hA nullAndPositiveSpectrum he m₀
  have hMom₁ := displaced_gaussian_exposure_mean_variance b hA nullAndPositiveSpectrum he m₁
  have hm₀ : ‖m₀‖ ^ 2 = 4 := by simp [m₀, norm_smul, b.orthonormal.norm_eq_one]; norm_num
  have hm₁ : ‖m₁‖ ^ 2 = 4 := by simp [m₁, norm_smul, b.orthonormal.norm_eq_one]; norm_num
  rcases hMom₀ with ⟨hMean₀, hVar₀⟩
  rcases hMom₁ with ⟨hMean₁, hVar₁⟩
  norm_num [Fin.sum_univ_two, nullAndPositiveSpectrum, hm₀, hm₁, m₀, m₁, hCoeff, norm_smul,
    b.orthonormal.norm_eq_one] at hMean₀ hMean₁ hVar₀ hVar₁
  refine ⟨?_, ?_, hMean₀, hMean₁, hVar₀, hVar₁, ?_, ?_, ?_⟩
  · intro t ht
    rw [displaced_gaussian_exposure_transform_spectral b hA nullAndPositiveSpectrum he m₀ t (hDom t ht)]
    norm_num [Fin.prod_univ_two, Fin.sum_univ_two, nullAndPositiveSpectrum, m₀, hCoeff, div_eq_mul_inv, mul_comm]
  · intro t ht
    rw [displaced_gaussian_exposure_transform_spectral b hA nullAndPositiveSpectrum he m₁ t (hDom t ht)]
    norm_num [Fin.prod_univ_two, Fin.sum_univ_two, nullAndPositiveSpectrum, m₁, hCoeff, div_eq_mul_inv, mul_comm]
  · filter_upwards [hQ₀] with ω hω
    change 4 ≤ Q₀ ω
    rw [hω]
    exact le_add_of_nonneg_right (add_nonneg (sq_nonneg _) (sq_nonneg _))
  · intro ε hε
    have hSet : {ω | Q₀ ω < 4 + ε} =ᵐ[μ] {ω | displacedModeRadius 0 (fieldModePair A (b 1) ω) < ε} := by
      filter_upwards [hQ₀] with ω hω
      change (Q₀ ω < 4 + ε) = (displacedModeRadius 0 (fieldModePair A (b 1) ω) < ε)
      rw [hω, add_lt_add_iff_left]
    rw [measure_congr hSet]
    exact hSupport 0 hε
  · intro ε hε
    have hSet : {ω | Q₁ ω < ε} =ᵐ[μ] {ω | displacedModeRadius 2 (fieldModePair A (b 1) ω) < ε} := by
      filter_upwards [hQ₁] with ω hω
      change (Q₁ ω < ε) = (displacedModeRadius 2 (fieldModePair A (b 1) ω) < ε)
      rw [hω]
    rw [measure_congr hSet]
    exact hSupport 2 hε

end MathLibrary.OpticalCoherence
