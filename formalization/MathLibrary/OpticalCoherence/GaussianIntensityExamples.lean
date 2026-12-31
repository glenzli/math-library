import MathLibrary.OpticalCoherence.GaussianIntensityMoments
import MathLibrary.OpticalCoherence.ModeEnergyExamples

open MeasureTheory ProbabilityTheory Filter
open scoped ComplexConjugate ProbabilityTheory

noncomputable section
namespace MathLibrary.OpticalCoherence

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

private theorem gaussianSelfPair_hasLaw {Z : Ω → ℂ} (hZ : HasGaussianLaw Z μ) :
    HasGaussianLaw (fun ω => (Z ω, Z ω)) μ :=
  hZ.map ((ContinuousLinearMap.id ℝ ℂ).prod (ContinuousLinearMap.id ℝ ℂ))

private theorem standardProperGaussian_self_intensity_correlation {Z : Ω → ℂ}
    (hZ : HasGaussianLaw Z μ) (hZ₀ : ∫ ω, Z ω ∂μ = 0)
    (hJ : opticalPseudoCorrelation μ Z Z = 0) (hI : intensity μ Z = 1) :
    opticalIntensityCorrelation μ Z Z = 2 := by
  have hpos : 0 < intensity μ Z * intensity μ Z := by simp [hI]
  rw [centeredProperComplexGaussian_intensity_correlation
    (gaussianSelfPair_hasLaw hZ) hZ₀ hZ₀ hJ hpos]
  norm_num [normalizedOpticalCoherence, cross_self, hI]

/-- Math Workspace anchor: h-17eac4a58e44b27d. The conjugate pair is jointly Gaussian but not proper. -/
theorem conjugateGaussianIntensityPair {Z : Ω → ℂ}
    (hZ : HasGaussianLaw Z μ) (hZ₀ : ∫ ω, Z ω ∂μ = 0)
    (hJ : opticalPseudoCorrelation μ Z Z = 0) (hI : intensity μ Z = 1) :
    let C := fun ω => conj (Z ω)
    HasGaussianLaw (fun ω => (Z ω, C ω)) μ ∧
      cross μ Z C = 0 ∧
      opticalPseudoCorrelation μ Z Z = 0 ∧
      opticalPseudoCorrelation μ C C = 0 ∧
      opticalPseudoCorrelation μ Z C = 1 ∧ intensity μ C = 1 ∧
      cov[(fun ω => ‖Z ω‖ ^ 2), (fun ω => ‖C ω‖ ^ 2); μ] = 1 ∧
      opticalIntensityCorrelation μ Z C = 2 ∧
      (∀ ω, ‖Z ω‖ ^ 2 = ‖C ω‖ ^ 2) ∧
      (∫ ω, ‖Z ω‖ ^ 4 ∂μ) = 2 := by
  let C : Ω → ℂ := fun ω => conj (Z ω)
  change HasGaussianLaw (fun ω => (Z ω, C ω)) μ ∧
    cross μ Z C = 0 ∧ opticalPseudoCorrelation μ Z Z = 0 ∧ opticalPseudoCorrelation μ C C = 0 ∧
    opticalPseudoCorrelation μ Z C = 1 ∧ intensity μ C = 1 ∧
    cov[(fun ω => ‖Z ω‖ ^ 2), (fun ω => ‖C ω‖ ^ 2); μ] = 1 ∧ opticalIntensityCorrelation μ Z C = 2 ∧
    (∀ ω, ‖Z ω‖ ^ 2 = ‖C ω‖ ^ 2) ∧ (∫ ω, ‖Z ω‖ ^ 4 ∂μ) = 2
  have hpair : HasGaussianLaw (fun ω => (Z ω, C ω)) μ :=
    hZ.map ((ContinuousLinearMap.id ℝ ℂ).prod Complex.conjCLE.toContinuousLinearMap)
  have hs : opticalPseudoCorrelation μ C C = 0 := by
    calc
      _ = ∫ ω, conj (Z ω * Z ω) ∂μ := by
        simp only [opticalPseudoCorrelation, C, map_mul]
      _ = conj (opticalPseudoCorrelation μ Z Z) := integral_conj
      _ = _ := by rw [hJ, map_zero]
  have hsc : opticalPseudoCorrelation μ Z C = 1 := by
    calc
      _ = cross μ Z Z := by simp only [opticalPseudoCorrelation, cross, C, mul_comm]
      _ = _ := by rw [cross_self, hI, Complex.ofReal_one]
  have hg := standardProperGaussian_self_intensity_correlation hZ hZ₀ hJ hI
  have hnc (ω : Ω) : ‖C ω‖ = ‖Z ω‖ := Complex.norm_conj (Z ω)
  have hCI : intensity μ C = 1 := by simpa only [intensity, hnc] using hI
  have hC₀ : ∫ ω, C ω ∂μ = 0 := integral_conj.trans ((congrArg (starRingEnd ℂ) hZ₀).trans (map_zero _))
  have hCov := centeredComplexGaussian_intensity_covariance hpair hZ₀ hC₀
  rw [show cross μ Z C = 0 from hs, hsc] at hCov
  norm_num at hCov
  refine ⟨hpair, hs, hJ, hs, hsc, hCI, hCov, ?_, fun ω => by rw [hnc], ?_⟩
  · simpa only [opticalIntensityCorrelation, intensity, hnc] using hg
  · simpa only [opticalIntensityCorrelation, hI, one_mul, div_one, ← pow_add] using hg

private theorem unitGaussianRadius_hasLaw :
    HasGaussianLaw gaussianRadiusAmplitude (modeGaussianPair 1) := by
  let L : ℝ × ℝ →L[ℝ] ℂ := Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ) +
    Complex.I • Complex.ofRealCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℝ)
  exact IsGaussian.hasGaussianLaw_id.map L

/-- Math Workspace anchor: h-0bff446b0c4dc61d. Equal second moments can give different intensity correlations. -/
theorem uniformPhaseAndGaussian_intensity_correlation :
    let U := constantRadiusAmplitude 1
    let Z := gaussianRadiusAmplitude
    let ν := modeGaussianPair 1
    (∫ θ, U θ ∂uniformPhaseMeasure) = 0 ∧ (∫ p, Z p ∂ν) = 0 ∧
      cross uniformPhaseMeasure U U = 1 ∧ cross ν Z Z = 1 ∧
      opticalPseudoCorrelation uniformPhaseMeasure U U = 0 ∧ opticalPseudoCorrelation ν Z Z = 0 ∧
      opticalIntensityCorrelation uniformPhaseMeasure U U = 1 ∧ opticalIntensityCorrelation ν Z Z = 2 ∧
      ¬ HasGaussianLaw U uniformPhaseMeasure := by
  let U := constantRadiusAmplitude 1
  let Z := gaussianRadiusAmplitude
  let ν := modeGaussianPair 1
  have hU : ∀ θ, ‖U θ‖ ^ 2 = 1 := constant_radius_amplitude_norm_sq 1 zero_le_one
  have hZ : intensity ν Z = 1 := by
    simp only [intensity, Z, gaussian_radius_amplitude_norm_sq]
    exact mode_energy_mean 1 zero_lt_one
  have hIU : intensity uniformPhaseMeasure U = 1 := by simp [intensity, hU]
  have hU₀ : ∫ θ, U θ ∂uniformPhaseMeasure = 0 := (constant_radius_regular 1).1
  have hZ₀ : ∫ p, Z p ∂ν = 0 := (gaussian_radius_regular 1 zero_lt_one).1
  have hJU : opticalPseudoCorrelation uniformPhaseMeasure U U = 0 := by
    simpa only [opticalPseudoCorrelation, pow_two] using (constant_radius_regular 1).2
  have hJZ : opticalPseudoCorrelation ν Z Z = 0 := by
    simpa only [opticalPseudoCorrelation, pow_two] using (gaussian_radius_regular 1 zero_lt_one).2
  have hKU : cross uniformPhaseMeasure U U = 1 := by rw [cross_self, hIU, Complex.ofReal_one]
  have hKZ : cross ν Z Z = 1 := by rw [cross_self, hZ, Complex.ofReal_one]
  have hGU : opticalIntensityCorrelation uniformPhaseMeasure U U = 1 := by
    simp [opticalIntensityCorrelation, hU, hIU]
  refine ⟨hU₀, hZ₀, hKU, hKZ, hJU, hJZ, hGU,
    standardProperGaussian_self_intensity_correlation unitGaussianRadius_hasLaw hZ₀ hJZ hZ, ?_⟩
  intro hLaw
  have h := standardProperGaussian_self_intensity_correlation hLaw hU₀ hJU hIU
  linarith

end MathLibrary.OpticalCoherence
