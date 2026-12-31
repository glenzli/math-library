import MathLibrary.OpticalCoherence.FourierUnitary
import MathLibrary.OpticalCoherence.GaussianCoherentFocus
import MathLibrary.OpticalCoherence.ParaxialWignerShear

open MeasureTheory ProbabilityTheory InnerProductSpace Filter
open scoped ENNReal NNReal FourierTransform

noncomputable section
namespace MathLibrary.OpticalCoherence

/-- Modal fractions of an actual covariance operator, witnessed by a maximal
eigenmode and by the trace and squared trace of a Hilbert eigenbasis. -/
def OpticalModeFractions (K : RealLineL2 →L[ℂ] RealLineL2) (T f N : ℝ) : Prop :=
  (∃ (lam : ℝ) (ψ : RealLineL2),
    0 < lam ∧ ‖ψ‖ = 1 ∧ K ψ = (lam : ℂ) • ψ ∧ lam / T = f ∧
      ∀ (u : RealLineL2) (z : ℂ), u ≠ 0 → K u = z • u → z.re ≤ lam) ∧
  (∃ (ι : Type) (_ : Countable ι) (b : HilbertBasis ι ℂ RealLineL2) (lam : ι → ℝ),
    (∀ i, 0 ≤ lam i) ∧ (∀ i, K (b i) = (lam i : ℂ) • b i) ∧ Summable lam ∧
    Summable (fun i => lam i ^ 2) ∧ (∑' i, lam i) = T ∧ 0 < ∑' i, lam i ^ 2 ∧
      (∑' i, lam i) ^ 2 / (∑' i, lam i ^ 2) = N)

private theorem opticalModeFractions_transport
    {K K' : RealLineL2 →L[ℂ] RealLineL2} {T f N : ℝ}
    (U : RealLineL2 ≃ₗᵢ[ℂ] RealLineL2) (hU : ∀ x, K' (U x) = U (K x))
    (h : OpticalModeFractions K T f N) : OpticalModeFractions K' T f N := by
  classical
  obtain ⟨⟨lam, ψ, hlam, hψ, he, hf, hTop⟩, ⟨ι, hCount, b, vals, hn, hEig, hs, hsq, ht, hpos, hN⟩⟩ := h
  constructor
  · refine ⟨lam, U ψ, hlam, (U.norm_map _).trans hψ, ?_, hf, ?_⟩
    · rw [hU, he, map_smul]
    · intro u z hu he'
      obtain ⟨x, rfl⟩ := U.surjective u
      apply hTop x z
      · intro hx
        exact hu (by rw [hx, map_zero])
      · apply U.injective
        rw [← hU, he', map_smul]
  · let b' : HilbertBasis ι ℂ RealLineL2 := HilbertBasis.ofRepr (U.symm.trans b.repr)
    have hb (i : ι) : b' i = U (b i) := by
      change U (b.repr.symm (lp.single 2 i (1 : ℂ))) = _
      rw [b.repr_symm_single]
    refine ⟨ι, hCount, b', vals, hn, ?_, hs, hsq, ht, hpos, hN⟩
    intro i
    rw [hb, hU, hEig, map_smul]

private theorem opticalCovariance_intertwines
    {K : RealLineL2 →L[ℂ] RealLineL2} (U : RealLineL2 ≃ₗᵢ[ℂ] RealLineL2) (x : RealLineL2) :
    let L := U.toLinearIsometry.toContinuousLinearMap
    (L.comp (K.comp L.adjoint)) (U x) = U (K x) := by
  let L := U.toLinearIsometry.toContinuousLinearMap
  have hL : L.adjoint.comp L = 1 := L.norm_map_iff_adjoint_comp_self.mp U.norm_map
  have h : L.adjoint (U x) = x := by
    exact congrFun (congrArg DFunLike.coe hL) x
  change U (K (L.adjoint (U x))) = _
  rw [h]

private theorem gaussianZeroDecay_modeFractions (s β I₀ : ℝ) (hs : 0 < s) (hI : 0 < I₀) :
    let F := gaussianPhaseField s β I₀
    let E := sectionField (volume : Measure ℝ) F
    OpticalModeFractions (covariance (gaussianReal 0 0) E) (gaussianCoherenceTrace s I₀) 1 1 := by
  let F := gaussianPhaseField s β I₀
  let μ := gaussianReal 0 0
  let E := sectionField (volume : Measure ℝ) F
  let K := covariance μ E
  let T := gaussianCoherenceTrace s I₀
  have hTp : 0 < T := by unfold T gaussianCoherenceTrace; positivity
  obtain ⟨hRank, hNorm, _, _, hOnly⟩ := gaussianZeroDecay_single_mode s β I₀ hs hI
  change K = rankOne ℂ (E 0) (E 0) at hRank
  change ‖E 0‖ ^ 2 = T at hNorm
  have hE0 : 0 < ‖E 0‖ := by nlinarith [norm_nonneg (E 0)]
  have hEig : K (E 0) = (T : ℂ) • E 0 := by
    have hc : (‖E 0‖ : ℂ) ^ 2 = (T : ℂ) := by exact_mod_cast hNorm
    calc
      _ = inner ℂ (E 0) (E 0) • E 0 := by rw [hRank, rankOne_apply]
      _ = _ := congrArg (fun z : ℂ => z • E 0) ((inner_self_eq_norm_sq_to_K (E 0)).trans hc)
  refine ⟨?_, ?_⟩
  · let c : ℂ := (‖E 0‖⁻¹ : ℝ)
    refine ⟨T, c • E 0, hTp, ?_, ?_, div_self hTp.ne', ?_⟩
    · rw [norm_smul, show ‖c‖ = ‖E 0‖⁻¹ by dsimp [c]; simp, inv_mul_cancel₀ hE0.ne']
    · rw [map_smul, hEig, smul_comm c (T : ℂ)]
    · intro u z hu he
      by_cases hz : z = 0
      · simp [hz, hTp.le]
      · have h := hOnly u z hu hz he
        change z = (T : ℂ) at h
        simp [h]
  · obtain ⟨hFm, hF⟩ := gaussian_phase_field_memLp s β I₀ 0 hs hI.le
    have hE := (sectionField_memLp_rep hFm hF).1
    letI : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩
    letI : SecondCountableTopology (Lp ℂ 2 (volume : Measure ℝ)) := inferInstance
    obtain ⟨ι, hCount, b, lam, hn, he⟩ := covariance_complete_eigenbasis hE
    letI := hCount
    obtain ⟨_, hslam, htrace⟩ := covariance_eigen_trace b hE lam he
    rw [gaussian_phase_trace s β I₀ 0 hs hI.le] at htrace
    have hSq (i : ι) : lam i ^ 2 = T * lam i := by
      by_cases hz : lam i = 0
      · simp [hz]
      · have hbi : b i ≠ 0 := by
          intro h
          have hn' := b.orthonormal.1 i
          rw [h, norm_zero] at hn'
          exact zero_ne_one hn'
        have h : (lam i : ℂ) = (T : ℂ) :=
          hOnly (b i) (lam i : ℂ) hbi (Complex.ofReal_ne_zero.mpr hz) (he i)
        have hr : lam i = T := Complex.ofReal_injective h
        rw [hr, pow_two]
    have hsSq : Summable (fun i => lam i ^ 2) := (hslam.mul_left T).congr (fun i => (hSq i).symm)
    have hsum : (∑' i, lam i ^ 2) = T ^ 2 := by
      simp_rw [hSq]
      rw [tsum_mul_left, htrace, pow_two]
    refine ⟨ι, hCount, b, lam, hn, he, hslam, hsSq, htrace, ?_, ?_⟩
    · rw [hsum]
      positivity
    · rw [hsum, htrace, div_self (pow_ne_zero _ hTp.ne')]

/-- The actual chirped Gaussian–Schell operator has the stated fractions for
positive coherence decay as well as at the zero-decay boundary. -/
theorem gaussianPhase_modeFractions (s β I₀ : ℝ) (r : NNReal) (hs : 0 < s) (hI : 0 < I₀) :
    let D := 2 * Real.sqrt (1 / 4 + s ^ 2 * (r : ℝ))
    OpticalModeFractions (covariance (gaussianReal 0 r) (sectionField volume (gaussianPhaseField s β I₀)))
      (gaussianCoherenceTrace s I₀) (2 / (1 + D)) D := by
  dsimp only
  by_cases hr : r = 0
  · subst r
    have hD : 2 * Real.sqrt (1 / 4 + s ^ 2 * ((0 : NNReal) : ℝ)) = 1 := by
      rw [NNReal.coe_zero, mul_zero, add_zero, show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num : 0 ≤ (1 / 2 : ℝ))]
      norm_num
    rw [hD, show (2 : ℝ) / (1 + 1) = 1 by norm_num]
    exact gaussianZeroDecay_modeFractions s β I₀ hs hI
  let l := Real.sqrt (1 / (r : ℝ))
  have hrp : 0 < (r : ℝ) := by exact_mod_cast pos_iff_ne_zero.mpr hr
  have hl : 0 < l := Real.sqrt_pos.mpr (one_div_pos.mpr hrp)
  have hrl : 1 / l ^ 2 = (r : ℝ) := by
    rw [show l ^ 2 = 1 / (r : ℝ) from Real.sq_sqrt (one_div_nonneg.mpr hrp.le)]
    field_simp
  have hvar : gaussianCoherenceVariance l = r := NNReal.eq hrl
  have hμ : gaussianCoherenceMeasure l = gaussianReal 0 r := by rw [gaussianCoherenceMeasure, hvar]
  have hD : gaussianCoherenceD s l = 2 * Real.sqrt (1 / 4 + s ^ 2 * (r : ℝ)) := by
    rw [gaussianCoherenceD, show 1 + 4 * s ^ 2 / l ^ 2 = 4 * (1 / 4 + s ^ 2 * (r : ℝ)) by
      rw [div_eq_mul_one_div (4 * s ^ 2) (l ^ 2), hrl]; ring, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
    norm_num
  let F := gaussianCoherenceField s I₀
  let K := gaussianCovariance s l I₀
  let φ (x : ℝ) := β * x ^ 2 / 2
  have hφ : Measurable φ := by fun_prop
  let V := phaseLpIsometry (ν := volume) φ hφ
  let U := LinearIsometryEquiv.ofSurjective V (phaseLpIsometry_surjective φ hφ)
  have hPhase := phase_screen_source (μ := gaussianCoherenceMeasure l) (ν := volume)
    (gaussian_coherence_field_measurable s I₀) (gaussian_coherence_field_memLp s l I₀ hs hI.le) φ hφ
  have hTransport : covariance (gaussianCoherenceMeasure l) (sectionField volume (gaussianPhaseField s β I₀)) =
      V.toContinuousLinearMap.comp (K.comp V.toContinuousLinearMap.adjoint) := hPhase.2.2.2.2.1
  rw [← hD, ← hμ, hTransport]
  apply opticalModeFractions_transport (U := U) (hU := opticalCovariance_intertwines U)
  constructor
  · obtain ⟨hp, hn, he, _, hTop, hf⟩ := gaussian_first_mode_source s l I₀ hs hl hI
    exact ⟨_, _, hp, hn, he, hf, fun u z hu hzu => (hTop u hu z hzu).2.2⟩
  · obtain ⟨ι, hCount, b, lam, hn, he, hslam, hsSq, htrace, hratio, hN⟩ :=
      gaussian_coherence_effective_spectrum s l I₀ hs hl hI
    refine ⟨ι, hCount, b, lam, hn, he, hslam, hsSq, htrace, ?_, hN⟩
    have hpos : 0 < (∑' i, lam i ^ 2) / (∑' i, lam i) ^ 2 := by
      rw [hratio]
      unfold gaussianCoherenceD
      positivity
    by_contra! hnon
    exact (div_nonpos_of_nonpos_of_nonneg hnon (sq_nonneg _)).not_gt hpos

/-- Free-space transport preserves the actual Gaussian–Schell modal fractions
by carrying the eigenbasis through the quadratic Fourier isometry. -/
theorem gaussianFreePropagation_modeFractions (s β I₀ τ : ℝ) (r : NNReal) (hs : 0 < s) (hI : 0 < I₀) :
    let F := gaussianPhaseField s β I₀
    let E := sectionField (volume : Measure ℝ) F
    let μ := gaussianReal 0 r
    let D := 2 * Real.sqrt (1 / 4 + s ^ 2 * (r : ℝ))
    OpticalModeFractions (covariance μ (fun t => quadraticFourierOperator τ (E t)))
      (gaussianCoherenceTrace s I₀) (2 / (1 + D)) D := by
  dsimp only
  obtain ⟨hFm, hF⟩ := gaussian_phase_field_memLp s β I₀ r hs hI.le
  have hE := (sectionField_memLp_rep hFm hF).1
  rw [(quadratic_fourier_covariance hE τ).1]
  exact opticalModeFractions_transport (quadraticFourierEquiv τ)
    (opticalCovariance_intertwines (quadraticFourierEquiv τ)) (gaussianPhase_modeFractions s β I₀ r hs hI)

private theorem gaussianDensity_quadratic (A B C u p : ℝ) (hA : 0 < A)
    (hD : 0 < gaussianCovarianceDelta A B C) :
    let D := gaussianCovarianceDelta A B C
    generalGaussianDensity A B C (u, p) =
      (Real.sqrt ((2 * Real.pi) ^ 2 * D))⁻¹ *
        Real.exp (-(C * u ^ 2 - 2 * B * u * p + A * p ^ 2) / (2 * D)) := by
  let D := gaussianCovarianceDelta A B C
  have hD' : 0 < D := hD
  obtain ⟨hV, hα, _, _⟩ := general_gaussian_parameters A B C hA hD
  change _ = (Real.sqrt ((2 * Real.pi) ^ 2 * D))⁻¹ * _
  unfold generalGaussianDensity normalPairPDF
  rw [gaussianPDFReal_def, gaussianPDFReal_def]
  dsimp only
  rw [hV, hα, sub_zero]
  have hExp : -u ^ 2 / (2 * A) - (p - (B / A) * u) ^ 2 / (2 * (D / A)) =
      -(C * u ^ 2 - 2 * B * u * p + A * p ^ 2) / (2 * D) := by
    have hdef : D = A * C - B ^ 2 := rfl
    field_simp [hA.ne', hD'.ne']
    rw [hdef]
    ring
  have hDenom : Real.sqrt (2 * Real.pi * A) * Real.sqrt (2 * Real.pi * (D / A)) =
      Real.sqrt ((2 * Real.pi) ^ 2 * D) := by
    rw [← Real.sqrt_mul (by positivity)]
    congr 1
    field_simp [hA.ne']
  calc
    _ = (Real.sqrt (2 * Real.pi * A) * Real.sqrt (2 * Real.pi * (D / A)))⁻¹ *
        (Real.exp (-u ^ 2 / (2 * A)) * Real.exp (-(p - (B / A) * u) ^ 2 / (2 * (D / A)))) := by
      rw [mul_inv]
      ring
    _ = _ := by
      rw [hDenom, ← Real.exp_add]
      exact congrArg (fun z : ℝ => (Real.sqrt ((2 * Real.pi) ^ 2 * D))⁻¹ * Real.exp z)
        (by simpa only [sub_eq_add_neg, neg_div] using hExp)

private theorem gaussianDensity_exchange (A B C u p : ℝ) (hA : 0 < A) (hC : 0 < C)
    (hD : 0 < gaussianCovarianceDelta A B C) :
    generalGaussianDensity A B C (u, p) = generalGaussianDensity C B A (p, u) := by
  have h : gaussianCovarianceDelta C B A = gaussianCovarianceDelta A B C := by
    unfold gaussianCovarianceDelta
    ring
  rw [gaussianDensity_quadratic A B C u p hA hD,
    gaussianDensity_quadratic C B A p u hC (by rwa [h]), h]
  congr 3
  ring

private theorem gaussianDensity_freeShear (A B C τ u p : ℝ) (hA : 0 < A)
    (hD : 0 < gaussianCovarianceDelta A B C) (hA' : 0 < A + 2 * τ * B + τ ^ 2 * C) :
    generalGaussianDensity A B C (u - τ * p, p) =
      generalGaussianDensity (A + 2 * τ * B + τ ^ 2 * C) (B + τ * C) C (u, p) := by
  have h : gaussianCovarianceDelta (A + 2 * τ * B + τ ^ 2 * C) (B + τ * C) C =
      gaussianCovarianceDelta A B C := by unfold gaussianCovarianceDelta; ring
  rw [gaussianDensity_quadratic A B C (u - τ * p) p hA hD,
    gaussianDensity_quadratic _ _ C u p hA' (by rwa [h]), h]
  congr 3
  ring

/-- The mixed angular spectrum of the initial Gaussian covariance, in the
cyclic mean and difference frequencies used by `paraxialAngularKernel`. -/
def gaussianMixedAngularSpectrum (A B C T ξ : ℝ) : ℝ → ℂ :=
  𝓕 (fun u : ℝ => (↑(2 * Real.pi * T) : ℂ) * (generalGaussianDensity A B C (u, 2 * Real.pi * ξ) : ℂ))

private theorem gaussianMixedAngularSpectrum_slice (A B C T τ u ξ : ℝ) (hA : 0 < A) (hC : 0 < C)
    (hD : 0 < gaussianCovarianceDelta A B C) :
    paraxialFourierSlice (gaussianMixedAngularSpectrum A B C T) τ u ξ =
      (↑(2 * Real.pi * T) : ℂ) * (generalGaussianDensity A B C
        (u - τ * (2 * Real.pi * ξ), 2 * Real.pi * ξ) : ℂ) := by
  let p := 2 * Real.pi * ξ
  let x := u - τ * p
  let f (q : ℝ) := (↑(2 * Real.pi * T) : ℂ) * (generalGaussianDensity A B C (q, p) : ℂ)
  let k := (↑(2 * Real.pi * T) : ℂ) * (gaussianPDFReal 0 (generalGaussianV C) p : ℂ)
  let v := generalGaussianConditionalVar C B A
  let m := B / C * p
  have hSwap : gaussianCovarianceDelta C B A = gaussianCovarianceDelta A B C := by
    unfold gaussianCovarianceDelta
    ring
  have hv : 0 < (v : ℝ) := by
    unfold v
    rw [(general_gaussian_parameters C B A hC (by rwa [hSwap])).2.1]
    rw [hSwap]
    positivity
  have hv0 : v ≠ 0 := by exact_mod_cast hv.ne'
  have hf : f = fun q => k * (gaussianPDFReal m v q : ℂ) := by
    funext q
    unfold f k m v
    rw [gaussianDensity_exchange A B C q p hA hC hD]
    unfold generalGaussianDensity normalPairPDF
    dsimp only
    simp only [Complex.ofReal_mul, mul_assoc]
  have hCont : Continuous f := by
    rw [hf]
    simp only [gaussianPDFReal_def]
    fun_prop
  have hInt : Integrable f := by
    rw [hf]
    exact (integrable_gaussianPDFReal m v).ofReal.const_mul _
  have hFour : (𝓕 f) = fun η => k *
      ((Real.exp (-(v : ℝ) * (-2 * Real.pi * η) ^ 2 / 2) : ℝ) * phase (m * (-2 * Real.pi * η))) := by
    funext η
    rw [Real.fourier_real_eq_integral_exp_smul, hf]
    calc
      _ = ∫ q : ℝ, k * ((gaussianPDFReal m v q : ℂ) * phase (q * (-2 * Real.pi * η))) := by
        apply integral_congr_ae
        exact Eventually.of_forall fun q => by
          change phase (-2 * Real.pi * q * η) * (k * (gaussianPDFReal m v q : ℂ)) = _
          rw [show -2 * Real.pi * q * η = q * (-2 * Real.pi * η) by ring]
          ring
      _ = k * (∫ q : ℝ, (gaussianPDFReal m v q : ℂ) * phase (q * (-2 * Real.pi * η))) :=
        integral_const_mul k _
      _ = _ := congrArg (fun w : ℂ => k * w) (gaussian_shifted_pdf_phase_integral m _ v hv0)
  have hIntFour : Integrable (𝓕 f) := by
    rw [hFour]
    refine ((integrable_exp_neg_mul_sq (b := (v : ℝ) * (2 * Real.pi) ^ 2 / 2)
      (by positivity)).const_mul ‖k‖).mono' (Continuous.aestronglyMeasurable (by unfold phase; fun_prop)) ?_
    exact Eventually.of_forall fun η => by
      change ‖k * ((Real.exp (-(v : ℝ) * (-2 * Real.pi * η) ^ 2 / 2) : ℂ) *
        phase (m * (-2 * Real.pi * η)))‖ ≤
        ‖k‖ * Real.exp (-((v : ℝ) * (2 * Real.pi) ^ 2 / 2) * η ^ 2)
      simp only [norm_mul, norm_phase, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (Real.exp_pos _)]
      rw [show -(v : ℝ) * (-2 * Real.pi * η) ^ 2 / 2 = -((v : ℝ) * (2 * Real.pi) ^ 2 / 2) * η ^ 2 by ring]
  change paraxialFourierSlice (gaussianMixedAngularSpectrum A B C T) τ u ξ = f x
  rw [← hInt.fourierInv_fourier_eq hIntFour hCont.continuousAt, Real.fourierInv_eq']
  unfold paraxialFourierSlice
  apply integral_congr_ae
  exact Eventually.of_forall fun η => by
    change phase (2 * Real.pi * η * x) * (𝓕 f) η = phase (2 * Real.pi * (x * η)) * (𝓕 f) η
    rw [show 2 * Real.pi * η * x = 2 * Real.pi * (x * η) by ring]

private theorem gaussianAngularKernel_inverse (A B C T τ u v : ℝ) (hA : 0 < A) (hC : 0 < C)
    (hD : 0 < gaussianCovarianceDelta A B C) (hA' : 0 < A + 2 * τ * B + τ ^ 2 * C) :
    paraxialAngularKernel (gaussianMixedAngularSpectrum A B C T) τ (u + v / 2) (u - v / 2) =
      (T : ℂ) * ∫ p, (generalGaussianDensity (A + 2 * τ * B + τ ^ 2 * C) (B + τ * C) C (u, p) : ℂ) * phase (p * v) := by
  let G := gaussianMixedAngularSpectrum A B C T
  let g (p : ℝ) := (generalGaussianDensity (A + 2 * τ * B + τ ^ 2 * C) (B + τ * C) C (u, p) : ℂ) * phase (p * v)
  have hπ : 0 < 2 * Real.pi := by positivity
  have hScale := Measure.integral_comp_mul_left g (2 * Real.pi)
  rw [abs_of_pos (inv_pos.mpr hπ)] at hScale
  change (∫ ξ, g (2 * Real.pi * ξ)) = (↑((2 * Real.pi)⁻¹) : ℂ) * ∫ p, g p at hScale
  change paraxialAngularKernel G τ (u + v / 2) (u - v / 2) = (T : ℂ) * ∫ p, g p
  calc
    _ = ∫ ξ : ℝ, phase (2 * Real.pi * (v * ξ)) * paraxialFourierSlice G τ u ξ := by
      unfold paraxialAngularKernel paraxialFourierSlice
      apply integral_congr_ae
      exact Eventually.of_forall fun ξ => by
        change (∫ η, phase (paraxialAngularPhase τ (u + v / 2) (u - v / 2) ξ η) * G ξ η) =
          phase (2 * Real.pi * (v * ξ)) * ∫ η, phase (2 * Real.pi * η * (u - τ * (2 * Real.pi * ξ))) * G ξ η
        calc
          _ = ∫ η, phase (2 * Real.pi * (v * ξ)) *
            (phase (2 * Real.pi * η * (u - τ * (2 * Real.pi * ξ))) * G ξ η) := by
              apply integral_congr_ae
              exact Eventually.of_forall fun η => by
                change phase (paraxialAngularPhase τ (u + v / 2) (u - v / 2) ξ η) * G ξ η =
                  phase (2 * Real.pi * (v * ξ)) * (phase (2 * Real.pi * η * (u - τ * (2 * Real.pi * ξ))) * G ξ η)
                rw [← mul_assoc, ← temporal_phase_add]
                congr 2
                unfold paraxialAngularPhase
                ring
          _ = _ := integral_const_mul _ _
    _ = ∫ ξ, (↑(2 * Real.pi * T) : ℂ) * g (2 * Real.pi * ξ) := by
      apply integral_congr_ae
      exact Eventually.of_forall fun ξ => by
        change phase (2 * Real.pi * (v * ξ)) * paraxialFourierSlice G τ u ξ =
          (↑(2 * Real.pi * T) : ℂ) * g (2 * Real.pi * ξ)
        unfold G g
        rw [gaussianMixedAngularSpectrum_slice A B C T τ u ξ hA hC hD,
          gaussianDensity_freeShear A B C τ u (2 * Real.pi * ξ) hA hD hA',
          show 2 * Real.pi * (v * ξ) = (2 * Real.pi * ξ) * v by ring]
        ring
    _ = (↑(2 * Real.pi * T) : ℂ) * ∫ ξ, g (2 * Real.pi * ξ) := integral_const_mul _ _
    _ = _ := by
      rw [hScale]
      push_cast
      field_simp [Complex.ofReal_ne_zero.mpr hπ.ne']

/-- Math Workspace anchor: h-8ee2b73f48964cd2.
Theorem 11.2. Free propagation of the actual Gaussian–Schell kernel recovers
the widths of the sheared Gaussian law, including the coherent endpoint.
The physical Fourier-propagated covariance has the same modal fractions and
energy as the input, and the reconstructed kernel has those fractions too. -/
theorem gaussianFreePropagation_widths_and_modes (s β I₀ τ : ℝ) (r : NNReal) (hs : 0 < s) (hI : 0 < I₀) :
    let A := s ^ 2
    let B := β * A
    let C := β ^ 2 * A + gaussianPhaseAlpha s r
    let Aτ := A + 2 * τ * B + τ ^ 2 * C
    let Bτ := B + τ * C
    let Δ := 1 / 4 + s ^ 2 * (r : ℝ)
    let T := gaussianCoherenceTrace s I₀
    let F := gaussianPhaseField s β I₀
    let μ := gaussianReal 0 r
    let E := sectionField (volume : Measure ℝ) F
    let ν := gaussianFreeShearMeasure s β τ r
    let G := gaussianMixedAngularSpectrum A B C T
    let sτ := Real.sqrt Aτ
    let rτ := gaussianInverseRate Aτ Bτ C
    let μτ := gaussianReal 0 rτ
    let Fτ := gaussianPhaseField sτ (Bτ / Aτ) (gaussianInversePeak Aτ T)
    let K := covariance μ E
    let U := quadraticFourierOperator τ
    let Kτ := covariance μ (fun t => U (E t))
    let D := 2 * Real.sqrt Δ
    0 < Aτ ∧ gaussianCovarianceDelta Aτ Bτ C = Δ ∧
    ν = generalGaussianMeasure Aτ Bτ C ∧
    (∫ z : ℝ × ℝ, z.1 ^ 2 ∂ν) = Aτ ∧ (∫ z : ℝ × ℝ, z.1 * z.2 ∂ν) = Bτ ∧
    (∫ z : ℝ × ℝ, z.2 ^ 2 ∂ν) = C ∧
    (∀ u v, paraxialAngularKernel G 0 (u + v / 2) (u - v / 2) =
      continuousKernel μ F (u + v / 2, u - v / 2)) ∧
    (∀ u v, paraxialAngularKernel G τ (u + v / 2) (u - v / 2) =
      continuousKernel μτ Fτ (u + v / 2, u - v / 2)) ∧
    (∀ u v, continuousKernel μτ Fτ (u + v / 2, u - v / 2) =
      (T / Real.sqrt (2 * Real.pi * Aτ) : ℝ) *
        Complex.exp (-(u : ℂ) ^ 2 / (2 * (Aτ : ℂ)) -
          (Δ : ℂ) * (v : ℂ) ^ 2 / (2 * (Aτ : ℂ)) +
            Complex.I * (Bτ : ℂ) / (Aτ : ℂ) * (u : ℂ) * (v : ℂ))) ∧
    (∀ x, pointIntensity μτ Fτ x = gaussianInversePeak Aτ T * Real.exp (-x ^ 2 / (2 * Aτ))) ∧
    (rτ : ℝ) = (Δ - 1 / 4) / Aτ ∧ (rτ = 0 ↔ Δ = 1 / 4) ∧
    (1 / 4 < Δ → ∃ lτ : ℝ, 0 < lτ ∧ lτ = Real.sqrt (Aτ / (Δ - 1 / 4)) ∧
      1 / lτ ^ 2 = (rτ : ℝ) ∧ lτ / sτ = 1 / Real.sqrt (Δ - 1 / 4)) ∧
    Kτ = U.comp (K.comp U.adjoint) ∧ meanEnergy μ (fun t => U (E t)) = T ∧
    spectrum ℂ Kτ = spectrum ℂ K ∧
    (∀ (g : RealLineL2) (z : ℂ), K g = z • g ↔ Kτ (U g) = z • U g) ∧
    OpticalModeFractions K T (2 / (1 + D)) D ∧ OpticalModeFractions Kτ T (2 / (1 + D)) D ∧
    OpticalModeFractions (covariance μτ (sectionField volume Fτ)) T (2 / (1 + D)) D := by
  let A := s ^ 2
  let B := β * A
  let C := β ^ 2 * A + gaussianPhaseAlpha s r
  let Aτ := A + 2 * τ * B + τ ^ 2 * C
  let Bτ := B + τ * C
  let Δ := 1 / 4 + s ^ 2 * (r : ℝ)
  let T := gaussianCoherenceTrace s I₀
  let F := gaussianPhaseField s β I₀
  let μ := gaussianReal 0 r
  let E := sectionField (volume : Measure ℝ) F
  let G := gaussianMixedAngularSpectrum A B C T
  let sτ := Real.sqrt Aτ
  let rτ := gaussianInverseRate Aτ Bτ C
  let μτ := gaussianReal 0 rτ
  let Fτ := gaussianPhaseField sτ (Bτ / Aτ) (gaussianInversePeak Aτ T)
  let K := covariance μ E
  let V := quadraticFourierEquiv τ
  have hA : 0 < A := by dsimp [A]; positivity
  have hC : 0 < C := add_pos_of_nonneg_of_pos (mul_nonneg (sq_nonneg _) hA.le) (gaussian_phase_alpha_pos s r hs)
  have hD : gaussianCovarianceDelta A B C = Δ := by
    dsimp [A, B, C, Δ, gaussianCovarianceDelta, gaussianPhaseAlpha]
    field_simp [hs.ne']
    ring
  have hΔ : (1 / 4 : ℝ) ≤ Δ := le_add_of_nonneg_right (by positivity : 0 ≤ s ^ 2 * (r : ℝ))
  have hDpos : 0 < gaussianCovarianceDelta A B C := by rw [hD]; linarith
  obtain ⟨hAτ, hDτ, _, _, hAm, hBm, hCm, hLaw⟩ := gaussianFreeShear_exact_law s β τ r hs
  change 0 < Aτ at hAτ
  change gaussianCovarianceDelta Aτ Bτ C = Δ at hDτ
  have hDτpos : 0 < gaussianCovarianceDelta Aτ Bτ C := by rw [hDτ]; linarith
  have hDτlow : (1 / 4 : ℝ) ≤ gaussianCovarianceDelta Aτ Bτ C := by rw [hDτ]; exact hΔ
  have hT : 0 < T := by dsimp [T, gaussianCoherenceTrace]; positivity
  have hsτ : 0 < sτ := Real.sqrt_pos.mpr hAτ
  have hIτ : 0 < gaussianInversePeak Aτ T := by unfold gaussianInversePeak; positivity
  have hOut (u v : ℝ) := (gaussian_inverse_actual_source_kernel Aτ Bτ C T hAτ hDτlow hT u v).2.1
  have hrτ : (rτ : ℝ) = (Δ - 1 / 4) / Aτ :=
    (gaussian_inverse_rate_exact Aτ Bτ C hAτ hDτlow).trans (by rw [hDτ])
  have hr0 : rτ = 0 ↔ Δ = 1 / 4 := by
    simpa only [hDτ] using gaussian_inverse_rate_zero_iff Aτ Bτ C hAτ hDτlow
  have hAngIn : ∀ u v, paraxialAngularKernel G 0 (u + v / 2) (u - v / 2) =
      continuousKernel μ F (u + v / 2, u - v / 2) := by
    intro u v
    have hAng := gaussianAngularKernel_inverse A B C T 0 u v hA hC hDpos
      (by simpa only [mul_zero, zero_mul, zero_pow (by decide : 2 ≠ 0), add_zero] using hA)
    simp only [mul_zero, zero_mul, zero_pow (by decide : 2 ≠ 0), add_zero] at hAng
    have hV : generalGaussianV A = gaussianPhaseVar s := NNReal.eq (Real.coe_toNNReal _ hA.le)
    have hChirp : B / A = β := by dsimp only [B]; field_simp [hA.ne']
    have hVar : generalGaussianConditionalVar A B C = gaussianPhaseConditionalVar s r := by
      apply NNReal.eq
      rw [(general_gaussian_parameters A B C hA hDpos).2.1, hD]
      change (1 / 4 + s ^ 2 * (r : ℝ)) / s ^ 2 = 1 / (4 * s ^ 2) + (r : ℝ)
      field_simp [hs.ne']
    have hg : generalGaussianDensity A B C = gaussianJointDensity s β r := by
      unfold generalGaussianDensity
      rw [hV, hChirp, hVar]
      rfl
    change paraxialAngularKernel (gaussianMixedAngularSpectrum A B C T) 0 (u + v / 2) (u - v / 2) = _
    rw [hAng, hg]
    exact gaussian_inverse_recovers_actual_kernel s β I₀ r hs hI u v
  have hAngOut : ∀ u v, paraxialAngularKernel G τ (u + v / 2) (u - v / 2) =
      continuousKernel μτ Fτ (u + v / 2, u - v / 2) := by
    intro u v
    change paraxialAngularKernel (gaussianMixedAngularSpectrum A B C T) τ (u + v / 2) (u - v / 2) = _
    rw [gaussianAngularKernel_inverse A B C T τ u v hA hC hDpos hAτ]
    exact (general_gaussian_inverse_fourier Aτ Bτ C T hAτ hDτpos u v).trans (hOut u v).symm
  obtain ⟨hFm, hF⟩ := gaussian_phase_field_memLp s β I₀ r hs hI.le
  have hE := (sectionField_memLp_rep hFm hF).1
  have hProp := quadratic_fourier_covariance hE τ
  refine ⟨hAτ, hDτ, hLaw, hAm, hBm, hCm, hAngIn, hAngOut, ?_, ?_, hrτ, hr0, ?_, hProp.1,
    hProp.2.trans (gaussian_phase_trace s β I₀ r hs hI.le), ?_, ?_, ?_, ?_, ?_⟩
  · intro u v
    simpa only [hDτ] using hOut u v
  · intro x
    rw [gaussian_phase_intensity_actual sτ (Bτ / Aτ) (gaussianInversePeak Aτ T) rτ hIτ.le]
    unfold gaussianCoherenceIntensity sτ
    rw [Real.sq_sqrt hAτ.le]
  · intro h
    have hi : 1 / 4 < gaussianCovarianceDelta Aτ Bτ C := by rwa [hDτ]
    obtain ⟨hp, hr, hdiv⟩ := gaussian_inverse_finite_length Aτ Bτ C hAτ hi
    exact ⟨gaussianInverseLength Aτ Bτ C, hp, by rw [gaussianInverseLength, hDτ], hr,
      by simpa only [hDτ] using hdiv⟩
  · rw [hProp.1]
    change spectrum ℂ (V.toContinuousLinearEquiv.toContinuousLinearMap.comp
      (K.comp V.toContinuousLinearEquiv.toContinuousLinearMap.adjoint)) = spectrum ℂ K
    rw [V.adjoint_eq_symm]
    exact AlgEquiv.spectrum_eq V.toContinuousLinearEquiv.conjContinuousAlgEquiv K
  · intro g z
    rw [hProp.1]
    let L := V.toLinearIsometry.toContinuousLinearMap
    change K g = z • g ↔ (L.comp (K.comp L.adjoint)) (V g) = z • V g
    have h := opticalCovariance_intertwines (K := K) V g
    change (L.comp (K.comp L.adjoint)) (V g) = V (K g) at h
    rw [h, ← map_smul V, V.injective.eq_iff]
  · exact gaussianPhase_modeFractions s β I₀ r hs hI
  · exact gaussianFreePropagation_modeFractions s β I₀ τ r hs hI
  · have hinv : 1 / 4 + sτ ^ 2 * (rτ : ℝ) = Δ := by
      rw [hrτ, show sτ ^ 2 = Aτ from Real.sq_sqrt hAτ.le]
      field_simp [hAτ.ne']
      ring
    have hTrace : gaussianCoherenceTrace sτ (gaussianInversePeak Aτ T) = T :=
      gaussian_inverse_trace_exact Aτ T hAτ
    simpa only [hinv, hTrace] using
      gaussianPhase_modeFractions sτ (Bτ / Aτ) (gaussianInversePeak Aτ T) rτ hsτ hIτ

end MathLibrary.OpticalCoherence
