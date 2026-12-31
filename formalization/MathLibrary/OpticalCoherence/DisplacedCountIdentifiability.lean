import MathLibrary.OpticalCoherence.DisplacedExposureIdentifiability

open MeasureTheory ProbabilityTheory Filter Set InnerProductSpace
open scoped NNReal ProbabilityTheory Topology BigOperators

noncomputable section
namespace MathLibrary.OpticalCoherence

theorem displaced_scaled_positive_spectrum {ι : Type*} [Fintype ι] (lam : ι → ℝ) {η : ℝ} (hη : 0 < η) :
    positiveDisplacedSpectrum (fun i => η * lam i) = (positiveDisplacedSpectrum lam).image (fun x => η * x) := by
  classical
  ext x
  constructor
  · intro hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    have hPos := (Finset.mem_filter.mp hi).2
    exact Finset.mem_image.mpr ⟨lam i, Finset.mem_image.mpr ⟨i,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, pos_of_mul_pos_right hPos hη.le⟩, rfl⟩, rfl⟩
  · intro hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy
    exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, mul_pos hη (Finset.mem_filter.mp hi).2⟩, rfl⟩

variable {Ω H ι : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [Fintype ι] {μ : Measure Ω} [IsProbabilityMeasure μ]

private theorem displaced_count_pgf_effective (b : HilbertBasis ι ℂ H) {A : Ω → H}
    (hA : ProperHilbertGaussian μ A) (lam : ι → ℝ)
    (he : ∀ i, covariance μ A (b i) = (lam i : ℂ) • b i) (m : H) (η dark : NNReal)
    (hη : 0 < η) (z : ℝ) (hz : z ∈ Icc (0 : ℝ) 1) :
    let Q := fun ω => ‖m + A ω‖ ^ 2
    let ρ := backgroundPhotocountLaw Q (displaced_exposure_aeMeasurable hA m) η dark
    let r := fun i => ‖inner ℂ (b i) m‖ ^ 2
    let eff := fun i => (η : ℝ) * lam i
    let R := fun i => (η : ℝ) * r i
    photocountPGF ρ z = Real.exp
      ((z - 1) * ((dark : ℝ) + (η : ℝ) * displacedSpectralEnergy lam r 0) +
        ∑ x ∈ positiveDisplacedSpectrum eff,
          (-(displacedSpectralMultiplicity eff x : ℝ) * Real.log (1 - (z - 1) * x) +
            (z - 1) * displacedSpectralEnergy eff R x / (1 - (z - 1) * x))) := by
  let Q := fun ω => ‖m + A ω‖ ^ 2
  let ρ := backgroundPhotocountLaw Q (displaced_exposure_aeMeasurable hA m) η dark
  let r := fun i => ‖inner ℂ (b i) m‖ ^ 2
  let eff := fun i => (η : ℝ) * lam i
  let R := fun i => (η : ℝ) * r i
  have hReal : 0 < (η : ℝ) := hη
  have hSafe (i : ι) : (η : ℝ) * (z - 1) * lam i < 1 :=
    (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos η.coe_nonneg (sub_nonpos.mpr hz.2))
      ((covariance_eigen_trace b hA.memLp lam he).1 i)).trans_lt zero_lt_one
  change photocountPGF ρ z = _
  rw [backgroundPhotocount_pgf_exposure Q _ (Eventually.of_forall fun _ => sq_nonneg _) η dark z hz.1,
    displaced_exposure_mgf_grouped b hA lam he m _ hSafe, ← Real.exp_add]
  congr 1
  rw [displaced_scaled_positive_spectrum lam hReal, Finset.sum_image]
  · have hTerms :
        (∑ x ∈ positiveDisplacedSpectrum lam,
          (-(displacedSpectralMultiplicity lam x : ℝ) * Real.log (1 - (η : ℝ) * (z - 1) * x) +
            (η : ℝ) * (z - 1) * displacedSpectralEnergy lam r x / (1 - (η : ℝ) * (z - 1) * x))) =
        ∑ x ∈ positiveDisplacedSpectrum lam,
          (-(displacedSpectralMultiplicity eff ((η : ℝ) * x) : ℝ) * Real.log (1 - (z - 1) * ((η : ℝ) * x)) +
            (z - 1) * displacedSpectralEnergy eff R ((η : ℝ) * x) / (1 - (z - 1) * ((η : ℝ) * x))) := by
      apply Finset.sum_congr rfl
      intro x _
      obtain ⟨hD, hR⟩ := displaced_scaled_spectral_block lam r hReal x
      rw [hD, hR]
      rw [show (η : ℝ) * (z - 1) * x = (z - 1) * ((η : ℝ) * x) by ring,
        show (η : ℝ) * (z - 1) * displacedSpectralEnergy lam r x =
             (z - 1) * ((η : ℝ) * displacedSpectralEnergy lam r x) by ring]
    change _ + (_ + (∑ x ∈ positiveDisplacedSpectrum lam, _)) = _
    rw [hTerms]
    ring
  · intro x _ y _ h
    exact mul_left_cancel₀ hReal.ne' h

/-- Math Workspace anchor: h-3cdb21ccebf95a48.
Proposition 16.2. Full photocount distributions agree exactly when the positive
effective spectral blocks and the combined constant rate agree. -/
theorem displaced_photocount_distribution_identifiability_source
    {Ω' G κ : Type*} [MeasurableSpace Ω'] [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    [CompleteSpace G] [Fintype κ] {ν : Measure Ω'} [IsProbabilityMeasure ν]
    (b : HilbertBasis ι ℂ H) (b' : HilbertBasis κ ℂ G) {A : Ω → H} {A' : Ω' → G}
    (hA : ProperHilbertGaussian μ A) (hA' : ProperHilbertGaussian ν A') (lam : ι → ℝ) (lam' : κ → ℝ)
    (he : ∀ i, covariance μ A (b i) = (lam i : ℂ) • b i)
    (he' : ∀ i, covariance ν A' (b' i) = (lam' i : ℂ) • b' i) (m : H) (m' : G)
    (η η' dark dark' : NNReal) (hη : 0 < η) (hη' : 0 < η') :
    let r := fun i => ‖inner ℂ (b i) m‖ ^ 2
    let r' := fun i => ‖inner ℂ (b' i) m'‖ ^ 2
    let eff := fun i => (η : ℝ) * lam i
    let eff' := fun i => (η' : ℝ) * lam' i
    let R := fun i => (η : ℝ) * r i
    let R' := fun i => (η' : ℝ) * r' i
    backgroundPhotocountLaw (fun ω => ‖m + A ω‖ ^ 2) (displaced_exposure_aeMeasurable hA m) η dark =
      backgroundPhotocountLaw (fun ω => ‖m' + A' ω‖ ^ 2) (displaced_exposure_aeMeasurable hA' m') η' dark' ↔
      positiveDisplacedSpectrum eff = positiveDisplacedSpectrum eff' ∧
      (dark : ℝ) + (η : ℝ) * displacedSpectralEnergy lam r 0 =
        (dark' : ℝ) + (η' : ℝ) * displacedSpectralEnergy lam' r' 0 ∧
      ∀ x ∈ positiveDisplacedSpectrum eff, displacedSpectralMultiplicity eff x = displacedSpectralMultiplicity eff' x ∧
        displacedSpectralEnergy eff R x = displacedSpectralEnergy eff' R' x := by
  let r := fun i => ‖inner ℂ (b i) m‖ ^ 2
  let r' := fun i => ‖inner ℂ (b' i) m'‖ ^ 2
  let eff := fun i => (η : ℝ) * lam i
  let eff' := fun i => (η' : ℝ) * lam' i
  let R := fun i => (η : ℝ) * r i
  let R' := fun i => (η' : ℝ) * r' i
  let S := positiveDisplacedSpectrum eff
  let T := positiveDisplacedSpectrum eff'
  let a := fun x => (displacedSpectralMultiplicity eff x : ℝ) * x
  let a' := fun x => (displacedSpectralMultiplicity eff' x : ℝ) * x
  let ρ := backgroundPhotocountLaw (fun ω => ‖m + A ω‖ ^ 2) (displaced_exposure_aeMeasurable hA m) η dark
  let ρ' := backgroundPhotocountLaw (fun ω => ‖m' + A' ω‖ ^ 2) (displaced_exposure_aeMeasurable hA' m') η' dark'
  constructor
  · intro hLaw
    have hSlope : deriv (photocountFactorialCGF ρ) =ᶠ[𝓝 0] displacedRationalSlope S a
        (displacedSpectralEnergy eff R) ((dark : ℝ) + (η : ℝ) * displacedSpectralEnergy lam r 0) :=
      displaced_count_log_derivative_source b hA lam he m η dark hη
    have hSlope' : deriv (photocountFactorialCGF ρ') =ᶠ[𝓝 0] displacedRationalSlope T a'
        (displacedSpectralEnergy eff' R') ((dark' : ℝ) + (η' : ℝ) * displacedSpectralEnergy lam' r' 0) :=
      displaced_count_log_derivative_source b' hA' lam' he' m' η' dark' hη'
    change ρ = ρ' at hLaw
    rw [hLaw] at hSlope
    obtain ⟨hSet, hZero, hBlocks⟩ := displaced_rational_pole_models_identify S T
      (fun _ hx => (positive_displaced_spectrum_value eff hx).1)
      (fun _ hx => (positive_displaced_spectrum_value eff' hx).1)
      a (displacedSpectralEnergy eff R) a' (displacedSpectralEnergy eff' R') _ _
      (fun x hx => mul_pos (by exact_mod_cast (positive_displaced_spectrum_value eff hx).2)
        (positive_displaced_spectrum_value eff hx).1)
      (fun x hx => mul_pos (by exact_mod_cast (positive_displaced_spectrum_value eff' hx).2)
        (positive_displaced_spectrum_value eff' hx).1)
      (hSlope.symm.trans hSlope')
    refine ⟨hSet, hZero, fun x hx => ⟨?_, (hBlocks x hx).2⟩⟩
    have h := mul_right_cancel₀ (positive_displaced_spectrum_value eff hx).1.ne' (hBlocks x hx).1
    exact_mod_cast h
  · rintro ⟨hSet, hZero, hBlocks⟩
    apply photocountPGF_determines
    intro z hz
    rw [displaced_count_pgf_effective b hA lam he m η dark hη z hz,
      displaced_count_pgf_effective b' hA' lam' he' m' η' dark' hη' z hz, hZero, ← hSet]
    congr 2
    apply Finset.sum_congr rfl
    intro x hx
    rw [(hBlocks x hx).1, (hBlocks x hx).2]

/-- Math Workspace anchor: h-3cdb21ccebf95a48.
With the same positive efficiency and the same dark parameter, equal full
count laws are equivalent to equal original exposure laws. -/
theorem displaced_count_exposure_identifiability_calibrated
    {Ω' G κ : Type*} [MeasurableSpace Ω'] [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    [CompleteSpace G] [Fintype κ] {ν : Measure Ω'} [IsProbabilityMeasure ν]
    (b : HilbertBasis ι ℂ H) (b' : HilbertBasis κ ℂ G) {A : Ω → H} {A' : Ω' → G}
    (hA : ProperHilbertGaussian μ A) (hA' : ProperHilbertGaussian ν A') (lam : ι → ℝ) (lam' : κ → ℝ)
    (he : ∀ i, covariance μ A (b i) = (lam i : ℂ) • b i)
    (he' : ∀ i, covariance ν A' (b' i) = (lam' i : ℂ) • b' i) (m : H) (m' : G)
    (η dark : NNReal) (hη : 0 < η) :
    backgroundPhotocountLaw (fun ω => ‖m + A ω‖ ^ 2) (displaced_exposure_aeMeasurable hA m) η dark =
      backgroundPhotocountLaw (fun ω => ‖m' + A' ω‖ ^ 2) (displaced_exposure_aeMeasurable hA' m') η dark ↔
      μ.map (fun ω => ‖m + A ω‖ ^ 2) = ν.map (fun ω => ‖m' + A' ω‖ ^ 2) := by
  have hReal : 0 < (η : ℝ) := hη
  have hCount := displaced_photocount_distribution_identifiability_source b b' hA hA' lam lam' he he'
    m m' η η dark dark hη hη
  have hLight := displaced_exposure_distribution_identifiability_source b b' hA hA' lam lam' he he' m m'
  dsimp only at hCount hLight
  rw [hCount, hLight]
  let r := fun i => ‖inner ℂ (b i) m‖ ^ 2
  let r' := fun i => ‖inner ℂ (b' i) m'‖ ^ 2
  have hScale := displaced_scaled_positive_spectrum lam hReal
  have hScale' := displaced_scaled_positive_spectrum lam' hReal
  constructor
  · rintro ⟨hSet, hZero, hBlocks⟩
    rw [hScale, hScale'] at hSet
    have hPos : positiveDisplacedSpectrum lam = positiveDisplacedSpectrum lam' :=
      (Finset.image_inj (fun _ _ h => mul_left_cancel₀ hReal.ne' h)).mp hSet
    have hZero' : displacedSpectralEnergy lam r 0 = displacedSpectralEnergy lam' r' 0 :=
      mul_left_cancel₀ hReal.ne' (add_left_cancel hZero)
    refine ⟨hPos, hZero', fun x hx => ?_⟩
    have hxEff : (η : ℝ) * x ∈ positiveDisplacedSpectrum (fun i => (η : ℝ) * lam i) := by
      rw [hScale]
      exact Finset.mem_image_of_mem _ hx
    obtain ⟨hD, hR⟩ := hBlocks _ hxEff
    have h₁ := displaced_scaled_spectral_block lam r hReal x
    have h₂ := displaced_scaled_spectral_block lam' r' hReal x
    rw [h₁.1, h₂.1] at hD
    rw [h₁.2, h₂.2] at hR
    exact ⟨hD, mul_left_cancel₀ hReal.ne' hR⟩
  · rintro ⟨hSet, hZero, hBlocks⟩
    refine ⟨by rw [hScale, hScale', hSet], by rw [hZero], fun x hx => ?_⟩
    rw [hScale] at hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    have h₁ := displaced_scaled_spectral_block lam r hReal y
    have h₂ := displaced_scaled_spectral_block lam' r' hReal y
    obtain ⟨hD, hR⟩ := hBlocks y hy
    exact ⟨h₁.1.trans (hD.trans h₂.1.symm),
      h₁.2.trans ((congrArg (fun x : ℝ => (η : ℝ) * x) hR).trans h₂.2.symm)⟩

end MathLibrary.OpticalCoherence
