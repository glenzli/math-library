import MathLibrary.InformationTheory.ChannelCoding.ParallelGaussian.WorkedExamples.DiagonalExamples
import MathLibrary.InformationTheory.ChannelCoding.ParallelGaussian.FixedWord.ProductLikelihood
import MathLibrary.InformationTheory.RateDistortion.VectorGaussian.SpectralOptimum.CovarianceExample

/-!
# Positive definite noise in an orthonormal basis and invertible output gains
-/

open scoped BigOperators NNReal RealInnerProductSpace
open Classical MeasureTheory ProbabilityTheory Matrix WithLp
open MathLibrary.InformationTheory.RateDistortion.VectorGaussian

namespace MathLibrary.InformationTheory.ChannelCoding.ParallelGaussian

noncomputable section

def coloredNoiseCovariance : Matrix (Fin 2) (Fin 2) ℝ := !![2, 1; 1, 2]

def coloredInputCovariance : Matrix (Fin 2) (Fin 2) ℝ := !![2, -1; -1, 2]

private def normalizedComponent : ℝ := (Real.sqrt 2)⁻¹

def coloredDirections : Fin 2 → GaussianSpace 2 :=
  ![toLp 2 ![normalizedComponent, -normalizedComponent], toLp 2 ![normalizedComponent, normalizedComponent]]

private theorem normalizedComponent_sq : normalizedComponent ^ 2 = 1/2 := by
  rw [normalizedComponent, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), one_div]

private theorem coloredDirections_orthonormal : Orthonormal ℝ coloredDirections := by
  rw [orthonormal_iff_ite]
  intro i j
  change ⟪coloredDirections i, coloredDirections j⟫ = _
  have hr (a b : ℝ) : ⟪a, b⟫ = a*b := by
    change b*a = a*b
    exact mul_comm _ _
  rw [PiLp.inner_apply, Fin.sum_univ_two, hr, hr]
  fin_cases i <;> fin_cases j <;> norm_num [coloredDirections] <;> nlinarith only [normalizedComponent_sq]

def coloredBasis : OrthonormalBasis (Fin 2) ℝ (GaussianSpace 2) :=
  OrthonormalBasis.mk coloredDirections_orthonormal
    (coloredDirections_orthonormal.linearIndependent.span_eq_top_of_card_eq_finrank
      finrank_euclideanSpace.symm).ge

theorem coloredBasis_apply (i : Fin 2) : coloredBasis i = coloredDirections i :=
  congrFun (OrthonormalBasis.coe_mk _ _) i

theorem coloredNoiseCovariance_psd : coloredNoiseCovariance.PosSemidef := by
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, ?_⟩
  · change coloredNoiseCovarianceᴴ = coloredNoiseCovariance
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [coloredNoiseCovariance, Matrix.conjTranspose_apply]
  · intro x
    simp only [coloredNoiseCovariance, Matrix.mulVec, dotProduct, Fin.sum_univ_two, star_trivial]
    norm_num
    nlinarith [sq_nonneg (x 0 + x 1), sq_nonneg (x 0 - x 1)]

theorem coloredInputCovariance_psd : coloredInputCovariance.PosSemidef := by
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, ?_⟩
  · change coloredInputCovarianceᴴ = coloredInputCovariance
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [coloredInputCovariance, Matrix.conjTranspose_apply]
  · intro x
    simp only [coloredInputCovariance, Matrix.mulVec, dotProduct, Fin.sum_univ_two, star_trivial]
    norm_num
    nlinarith [sq_nonneg (x 0 + x 1), sq_nonneg (x 0 - x 1)]

def coloredNoiseSpectrum : Fin 2 → ℝ≥0 := ![1, 3]

def coloredInputSpectrum : Fin 2 → ℝ≥0 := ![3, 1]

theorem coloredNoise_eigen (i : Fin 2) :
    coloredNoiseCovariance *ᵥ ⇑(coloredBasis i) = (coloredNoiseSpectrum i : ℝ) • ⇑(coloredBasis i) := by
  rw [coloredBasis_apply]
  ext j
  fin_cases i <;> fin_cases j <;>
    norm_num [coloredNoiseCovariance, coloredNoiseSpectrum, coloredDirections,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two, smul_eq_mul] <;> ring

theorem coloredInput_eigen (i : Fin 2) :
    coloredInputCovariance *ᵥ ⇑(coloredBasis i) = (coloredInputSpectrum i : ℝ) • ⇑(coloredBasis i) := by
  rw [coloredBasis_apply]
  ext j
  fin_cases i <;> fin_cases j <;>
    norm_num [coloredInputCovariance, coloredInputSpectrum, coloredDirections,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two, smul_eq_mul] <;> ring

theorem coloredNoise_diagonalize :
    (gaussianVectorLaw coloredNoiseCovariance).map (orthogonalCoordinates coloredBasis) =
      independentGaussian coloredNoiseSpectrum :=
  gaussianVectorLaw_diagonalize_of_basis coloredNoiseCovariance_psd coloredBasis _ coloredNoise_eigen

theorem coloredInput_diagonalize :
    (gaussianVectorLaw coloredInputCovariance).map (orthogonalCoordinates coloredBasis) =
      independentGaussian coloredInputSpectrum :=
  gaussianVectorLaw_diagonalize_of_basis coloredInputCovariance_psd coloredBasis _ coloredInput_eigen

theorem coloredCoordinates_preserve_energy (x : RealVector 2) :
    ∑ i, (orthogonalCoordinates coloredBasis x i)^2 = ∑ i, (x i)^2 := by
  have hz : orthogonalCoordinates coloredBasis (0 : RealVector 2) = 0 := by
    change ofLp (coloredBasis.repr (toLp 2 (0 : RealVector 2))) = 0
    rw [show toLp 2 (0 : RealVector 2) = 0 from rfl, map_zero]
    rfl
  have h := orthogonalCoordinates_squareLoss coloredBasis x (0 : RealVector 2)
  rw [hz] at h
  simpa only [vectorSquareLoss, Pi.zero_apply, sub_zero] using h

private theorem coloredNoise_level :
    powerWaterLevel (fun i => (coloredNoiseSpectrum i : ℝ)) 4 = 4 := by
  apply powerWaterLevel_eq_of_fill _ (by norm_num)
  · exact (minNoise_le _ (0 : Fin 2)).trans (by norm_num [coloredNoiseSpectrum])
  · norm_num [fillPower, powerAbove, Fin.sum_univ_two, coloredNoiseSpectrum, max_def]

/-- Math Workspace anchor: #h-d052243e811dcb0e

The stated input covariance has the allocated powers in the orthonormal
noise eigenbasis, where the total budget is preserved. -/
theorem parallel_colored_noise_exercise_18_3 :
    (gaussianVectorLaw coloredNoiseCovariance).map (orthogonalCoordinates coloredBasis) =
      independentGaussian coloredNoiseSpectrum ∧
    (gaussianVectorLaw coloredInputCovariance).map (orthogonalCoordinates coloredBasis) =
      independentGaussian coloredInputSpectrum ∧
    (∀ i j, cov[fun x => x i, fun x => x j; gaussianVectorLaw coloredInputCovariance] =
      coloredInputCovariance i j) ∧
    powerWaterLevel (fun i => (coloredNoiseSpectrum i : ℝ)) 4 = 4 ∧
    optimalPower (fun i => (coloredNoiseSpectrum i : ℝ)) 4 = (fun i => (coloredInputSpectrum i : ℝ)) ∧
    filledRate (fun i => (coloredNoiseSpectrum i : ℝ)) 4 = Real.log (16/3)/2 := by
  refine ⟨coloredNoise_diagonalize, coloredInput_diagonalize,
    gaussianVectorLaw_covariance coloredInputCovariance_psd, coloredNoise_level, ?_, ?_⟩
  · funext i
    rw [optimalPower, coloredNoise_level]
    fin_cases i <;> norm_num [coloredNoiseSpectrum, coloredInputSpectrum, powerAbove, max_def]
  · have hp (i : Fin 2) : 0 < (coloredNoiseSpectrum i : ℝ) := by
      fin_cases i <;> norm_num [coloredNoiseSpectrum]
    rw [filledRate_eq_log_product _ hp, coloredNoise_level]
    norm_num [Fin.prod_univ_two, coloredNoiseSpectrum, max_def]

variable {ι : Type*} [Fintype ι]

def undoOutputGain (gain : ι → ℝ) (hGain : ∀ i, gain i ≠ 0) : (ι → ℝ) ≃ᵐ (ι → ℝ) where
  toFun y i := y i / gain i
  invFun z i := z i * gain i
  left_inv y := funext fun i => div_mul_cancel₀ (y i) (hGain i)
  right_inv z := funext fun i => mul_div_cancel_right₀ (z i) (hGain i)
  measurable_toFun := measurable_pi_lambda _ fun i => (measurable_pi_apply i).div_const _
  measurable_invFun := measurable_pi_lambda _ fun i => (measurable_pi_apply i).mul_const _

def effectiveNoise (gain : ι → ℝ) (noise : ι → ℝ≥0) (i : ι) : ℝ≥0 :=
  noise i / ⟨gain i ^ 2, sq_nonneg _⟩

def gainRow (gain : ι → ℝ) (noise : ι → ℝ≥0) (x : ι → ℝ) : Measure (ι → ℝ) :=
  Measure.pi fun i => gaussianReal (gain i * x i) (noise i)

theorem undoOutputGain_map_row (gain : ι → ℝ) (hGain : ∀ i, gain i ≠ 0)
    (noise : ι → ℝ≥0) (x : ι → ℝ) :
    (gainRow gain noise x).map (undoOutputGain gain hGain) = gaussianRow (effectiveNoise gain noise) x := by
  let f (i : ι) (y : ℝ) := y / gain i
  have hf (i : ι) : Measurable (f i) := measurable_id.div_const _
  change (Measure.pi (fun i => gaussianReal (gain i*x i) (noise i))).map (fun y i => f i (y i)) =
    gaussianRow (effectiveNoise gain noise) x
  rw [Measure.pi_map_pi (fun i => (hf i).aemeasurable)]
  unfold gaussianRow
  congr 1
  funext i
  change (gaussianReal (gain i * x i) (noise i)).map (fun y => y / gain i) =
    gaussianReal (x i) (effectiveNoise gain noise i)
  rw [gaussianReal_map_div_const, mul_div_cancel_left₀ (x i) (hGain i)]
  rfl

def gainsExample : Fin 2 → ℝ := ![2, 1/2]

def gainsNoiseExample : Fin 2 → ℝ≥0 := ![4, 1]

theorem gainsExample_ne_zero (i : Fin 2) : gainsExample i ≠ 0 := by
  fin_cases i <;> norm_num [gainsExample]

theorem gainsExample_effective : effectiveNoise gainsExample gainsNoiseExample = ![1, (4 : ℝ≥0)] := by
  funext i
  apply NNReal.eq
  fin_cases i <;> norm_num [effectiveNoise, gainsExample, gainsNoiseExample]

private def gainsExampleSpectrum (i : Fin 2) : ℝ := effectiveNoise gainsExample gainsNoiseExample i

@[simp] private theorem gainsExampleSpectrum_at_zero : gainsExampleSpectrum 0 = 1 := by
  simp [gainsExampleSpectrum, gainsExample_effective]

@[simp] private theorem gainsExampleSpectrum_at_one : gainsExampleSpectrum 1 = 4 := by
  simp [gainsExampleSpectrum, gainsExample_effective]

private theorem gainsExample_level : powerWaterLevel gainsExampleSpectrum (5/2) = 7/2 := by
  apply powerWaterLevel_eq_of_fill _ (by norm_num)
  · exact (minNoise_le _ (0 : Fin 2)).trans (by norm_num)
  · norm_num [fillPower, powerAbove, Fin.sum_univ_two, max_def]

/-- Math Workspace anchor: #h-3e445bad659d80ee

Dividing the observed coordinates by their gains gives the stated actual
effective noise law. The power allocation uses the original input vector. -/
theorem parallel_output_gains_exercise_18_4 :
    (∀ x, (gainRow gainsExample gainsNoiseExample x).map (undoOutputGain gainsExample gainsExample_ne_zero) =
      gaussianRow (![1, (4 : ℝ≥0)] : Fin 2 → ℝ≥0) x) ∧
    powerWaterLevel gainsExampleSpectrum (5/2) = 7/2 ∧
    optimalPower gainsExampleSpectrum (5/2) = ![5/2, 0] ∧
    filledRate gainsExampleSpectrum (5/2) = Real.log (7/2)/2 := by
  refine ⟨?_, gainsExample_level, ?_, ?_⟩
  · intro x
    rw [undoOutputGain_map_row, gainsExample_effective]
  · funext i
    rw [optimalPower, gainsExample_level]
    fin_cases i <;> norm_num [gainsExampleSpectrum, gainsExample_effective, powerAbove, max_def]
  · have hp (i : Fin 2) : 0 < gainsExampleSpectrum i := by
      fin_cases i <;> norm_num
    rw [filledRate_eq_log_product _ hp, gainsExample_level]
    norm_num [Fin.prod_univ_two, max_def]

end

end MathLibrary.InformationTheory.ChannelCoding.ParallelGaussian
