import MathLibrary.InformationTheory.RateDistortion.VectorGaussian.SpectralOptimum.BackwardRealization

/-!
# The two-dimensional covariance in Exercise 16.2
-/

open scoped BigOperators ENNReal NNReal RealInnerProductSpace
open MeasureTheory ProbabilityTheory Matrix Set WithLp

namespace MathLibrary.InformationTheory.RateDistortion.VectorGaussian

noncomputable section

def exampleSourceCovariance : Matrix (Fin 2) (Fin 2) ℝ := !![3,2;2,3]

def exampleOutputCovariance : Matrix (Fin 2) (Fin 2) ℝ := !![3/2,3/2;3/2,3/2]

def exampleNoiseCovariance : Matrix (Fin 2) (Fin 2) ℝ := !![3/2,1/2;1/2,3/2]

private def normalizedEntry : ℝ := (Real.sqrt 2)⁻¹

def covarianceExampleDirections : Fin 2 → GaussianSpace 2 :=
  ![toLp 2 ![normalizedEntry,normalizedEntry], toLp 2 ![normalizedEntry,-normalizedEntry]]

private theorem normalizedEntry_sq : normalizedEntry^2 = 1/2 := by
  unfold normalizedEntry
  rw [inv_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), one_div]

private theorem realInner_mul (a b : ℝ) : ⟪a,b⟫ = a*b := by
  change b*a = a*b
  exact mul_comm b a

private theorem covarianceExampleDirections_orthonormal : Orthonormal ℝ covarianceExampleDirections := by
  rw [orthonormal_iff_ite]
  intro i j
  change ⟪covarianceExampleDirections i,covarianceExampleDirections j⟫ = _
  rw [PiLp.inner_apply,Fin.sum_univ_two,realInner_mul,realInner_mul]
  fin_cases i <;> fin_cases j <;>
    norm_num [covarianceExampleDirections] <;> nlinarith only [normalizedEntry_sq]

private def covarianceExampleBasis : OrthonormalBasis (Fin 2) ℝ (GaussianSpace 2) :=
  OrthonormalBasis.mk covarianceExampleDirections_orthonormal
    (covarianceExampleDirections_orthonormal.linearIndependent.span_eq_top_of_card_eq_finrank
      finrank_euclideanSpace.symm).ge

private theorem covarianceExampleBasis_apply (i : Fin 2) : covarianceExampleBasis i = covarianceExampleDirections i := by
  exact congrFun (OrthonormalBasis.coe_mk _ _) i

def covarianceExampleSpectrum : Fin 2 → ℝ≥0 := ![5,1]

private theorem covarianceExample_source_psd : exampleSourceCovariance.PosSemidef := by
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_,?_⟩
  · change exampleSourceCovarianceᴴ = exampleSourceCovariance
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [exampleSourceCovariance,Matrix.conjTranspose_apply]
  · intro x
    simp only [exampleSourceCovariance,Matrix.mulVec,dotProduct,Fin.sum_univ_two,star_trivial]
    norm_num
    nlinarith [sq_nonneg (x 0 + x 1),sq_nonneg (x 0 - x 1)]

private theorem covarianceExample_output_psd : exampleOutputCovariance.PosSemidef := by
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_,?_⟩
  · change exampleOutputCovarianceᴴ = exampleOutputCovariance
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [exampleOutputCovariance,Matrix.conjTranspose_apply]
  · intro x
    simp only [exampleOutputCovariance,Matrix.mulVec,dotProduct,Fin.sum_univ_two,star_trivial]
    norm_num
    nlinarith [sq_nonneg (x 0 + x 1)]

private theorem covarianceExample_noise_psd : exampleNoiseCovariance.PosSemidef := by
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_,?_⟩
  · change exampleNoiseCovarianceᴴ = exampleNoiseCovariance
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [exampleNoiseCovariance,Matrix.conjTranspose_apply]
  · intro x
    simp only [exampleNoiseCovariance,Matrix.mulVec,dotProduct,Fin.sum_univ_two,star_trivial]
    norm_num
    nlinarith [sq_nonneg (x 0 + x 1),sq_nonneg (x 0 - x 1)]

theorem covarianceExample_eigenvalues (i : Fin 2) :
    exampleSourceCovariance *ᵥ ⇑(covarianceExampleDirections i) =
      (covarianceExampleSpectrum i:ℝ) • ⇑(covarianceExampleDirections i) := by
  funext j
  fin_cases i <;> fin_cases j <;>
    norm_num [exampleSourceCovariance,covarianceExampleSpectrum,covarianceExampleDirections,
      Matrix.mulVec,dotProduct,Fin.sum_univ_two,Pi.smul_apply,smul_eq_mul] <;> ring

private theorem covarianceExample_noise_eigenvalues (i : Fin 2) :
    exampleNoiseCovariance *ᵥ ⇑(covarianceExampleDirections i) =
      ((min (covarianceExampleSpectrum i) 2 : ℝ≥0):ℝ) • ⇑(covarianceExampleDirections i) := by
  funext j
  fin_cases i <;> fin_cases j <;>
    norm_num [exampleNoiseCovariance,covarianceExampleSpectrum,covarianceExampleDirections,min_def,
      Matrix.mulVec,dotProduct,Fin.sum_univ_two,Pi.smul_apply,smul_eq_mul] <;> ring

private theorem covarianceExample_output_eigenvalues (i : Fin 2) :
    exampleOutputCovariance *ᵥ ⇑(covarianceExampleDirections i) =
      ((covarianceExampleSpectrum i - min (covarianceExampleSpectrum i) 2 : ℝ≥0):ℝ) •
        ⇑(covarianceExampleDirections i) := by
  funext j
  fin_cases i <;> fin_cases j <;>
    norm_num [exampleOutputCovariance,covarianceExampleSpectrum,covarianceExampleDirections,min_def,
      Matrix.mulVec,dotProduct,Fin.sum_univ_two,Pi.smul_apply,smul_eq_mul,NNReal.coe_sub] <;> ring

private theorem covarianceExample_spectrum_zero : covarianceExampleSpectrum 0 = 5 := rfl
private theorem covarianceExample_spectrum_one : covarianceExampleSpectrum 1 = 1 := rfl

private theorem covarianceExample_interior :
    (3:ℝ) ∈ Ioo 0 (totalVariance (fun i => (covarianceExampleSpectrum i:ℝ))) := by
  norm_num [totalVariance,Fin.sum_univ_two,covarianceExample_spectrum_zero,covarianceExample_spectrum_one]

theorem covarianceExample_waterLevel :
    waterLevel (fun i => (covarianceExampleSpectrum i:ℝ)) 3 = 2 := by
  apply waterLevel_eq_of_fill _ (fun i => NNReal.coe_nonneg (covarianceExampleSpectrum i))
    covarianceExample_interior (by norm_num)
  norm_num [waterFill,Fin.sum_univ_two,covarianceExample_spectrum_zero,covarianceExample_spectrum_one,min_def]

private theorem covarianceExample_levelRate :
    levelRate (fun i => (covarianceExampleSpectrum i:ℝ)) 2 = Real.log (5/2)/2 := by
  have hp : 0 ≤ Real.log (5/2:ℝ) := Real.log_nonneg (by norm_num)
  have hn : Real.log (1/2:ℝ) ≤ 0 := Real.log_nonpos (by norm_num) (by norm_num)
  norm_num [levelRate,Fin.sum_univ_two,covarianceExample_spectrum_zero,covarianceExample_spectrum_one,
    max_eq_right hp,max_eq_left hn]

private theorem covarianceExample_rate :
    vectorRateDistortion (gaussianVectorLaw exampleSourceCovariance) 3 =
      ENNReal.ofReal (Real.log (5/2)/2) := by
  rw [gaussianVectorRate_diagonalize_of_basis covarianceExample_source_psd covarianceExampleBasis
    covarianceExampleSpectrum (fun i => covarianceExampleBasis_apply i ▸ covarianceExample_eigenvalues i),
    show (3:ℝ≥0∞) = ((3:ℝ≥0):ℝ≥0∞) by norm_num,
    independentGaussian_rateDistortion_interior _ _ covarianceExample_interior,
    budgetRate]
  change ENNReal.ofReal (levelRate (fun i => (covarianceExampleSpectrum i:ℝ))
    (waterLevel (fun i => (covarianceExampleSpectrum i:ℝ)) 3)) = _
  rw [covarianceExample_waterLevel,covarianceExample_levelRate]

theorem gaussianVectorLaw_covariance {n : ℕ} {K : Matrix (Fin n) (Fin n) ℝ}
    (hK : K.PosSemidef) (i j : Fin n) :
    cov[fun x => x i,fun x => x j;gaussianVectorLaw K] = K i j := by
  rw [gaussianVectorLaw,covariance_map_equiv]
  exact covariance_eval_multivariateGaussian hK i j

def covarianceExampleJoint : VectorJoint 2 :=
  gaussianBackwardVector exampleNoiseCovariance exampleOutputCovariance

private theorem covarianceExampleJoint_rotated :
    covarianceExampleJoint.map ((orthogonalCoordinates covarianceExampleBasis).prodCongr
      (orthogonalCoordinates covarianceExampleBasis)) = waterTestJoint covarianceExampleSpectrum 2 := by
  apply gaussianBackwardVector_rotated covarianceExample_noise_psd covarianceExample_output_psd
  · intro i
    simpa only [covarianceExampleBasis_apply] using covarianceExample_noise_eigenvalues i
  · intro i
    simpa only [covarianceExampleBasis_apply] using covarianceExample_output_eigenvalues i

private theorem covarianceExampleJoint_fst : covarianceExampleJoint.fst = gaussianVectorLaw exampleSourceCovariance := by
  let e := orthogonalCoordinates covarianceExampleBasis
  have he := gaussianVectorLaw_diagonalize_of_basis covarianceExample_source_psd covarianceExampleBasis
    covarianceExampleSpectrum (fun i => by simpa only [covarianceExampleBasis_apply] using covarianceExample_eigenvalues i)
  have h := congrArg Measure.fst covarianceExampleJoint_rotated
  change (covarianceExampleJoint.map (e.prodCongr e)).map Prod.fst =
    (waterTestJoint covarianceExampleSpectrum 2).fst at h
  rw [Measure.map_map measurable_fst (e.prodCongr e).measurable,waterTestJoint_input,← he] at h
  apply e.map_measurableEquiv_injective
  change (covarianceExampleJoint.map Prod.fst).map e = _
  rw [Measure.map_map e.measurable measurable_fst]
  exact h

private theorem covarianceExampleJoint_loss : vectorSquareDistortion covarianceExampleJoint = 3 := by
  have h := congrArg vectorSquareDistortion covarianceExampleJoint_rotated
  rw [vectorSquareDistortion,lintegral_map_equiv _] at h
  have hFun : (fun a : RealVector 2 × RealVector 2 =>
      ENNReal.ofReal (vectorSquareLoss
        (((orthogonalCoordinates covarianceExampleBasis).prodCongr
          (orthogonalCoordinates covarianceExampleBasis)) a))) =
      fun a => ENNReal.ofReal (vectorSquareLoss a) := by
    funext a
    exact congrArg ENNReal.ofReal (orthogonalCoordinates_squareLoss covarianceExampleBasis a.1 a.2)
  rw [hFun,← vectorSquareDistortion,waterTestJoint_distortion] at h
  norm_num [Fin.sum_univ_two,covarianceExample_spectrum_zero,covarianceExample_spectrum_one,min_def] at h
  exact h

private theorem covarianceExampleJoint_information :
    jointInformation covarianceExampleJoint = ENNReal.ofReal (Real.log (5/2)/2) := by
  haveI : IsProbabilityMeasure covarianceExampleJoint := gaussianBackwardVector_probability _ _
  have h := jointInformation_coordinate_map covarianceExampleJoint
    (orthogonalCoordinates covarianceExampleBasis) (orthogonalCoordinates covarianceExampleBasis)
  rw [covarianceExampleJoint_rotated,waterTestJoint_information _ _ (by norm_num)] at h
  change ENNReal.ofReal (levelRate (fun i => (covarianceExampleSpectrum i:ℝ)) 2) = _ at h
  rw [covarianceExample_levelRate] at h
  exact h.symm

/-- Math Workspace anchor: #h-dcc45ba9b218360a

The exact rate and an attaining joint law for the source in Exercise 16.2.
Mapping to (source minus reproduction, reproduction) yields the product
of the stated centered Gaussian noises and reproductions. -/
theorem covarianceExample_exercise_16_2 :
    covarianceExampleJoint.fst = gaussianVectorLaw exampleSourceCovariance ∧
    (covarianceExampleJoint.map (vectorResidualShear 2).symm =
      (gaussianVectorLaw exampleNoiseCovariance).prod (gaussianVectorLaw exampleOutputCovariance)) ∧
    (∀ i j, cov[fun x => x i,fun x => x j;gaussianVectorLaw exampleOutputCovariance] =
      exampleOutputCovariance i j) ∧
    (∀ i j, cov[fun x => x i,fun x => x j;gaussianVectorLaw exampleNoiseCovariance] =
      exampleNoiseCovariance i j) ∧
    exampleOutputCovariance + exampleNoiseCovariance = exampleSourceCovariance ∧
    exampleNoiseCovariance.trace = 3 ∧
    vectorSquareDistortion covarianceExampleJoint = 3 ∧
    jointInformation covarianceExampleJoint = ENNReal.ofReal (Real.log (5/2)/2) ∧
    vectorRateDistortion (gaussianVectorLaw exampleSourceCovariance) 3 =
      ENNReal.ofReal (Real.log (5/2)/2) := by
  refine ⟨covarianceExampleJoint_fst,gaussianBackwardVector_independent ..,
    gaussianVectorLaw_covariance covarianceExample_output_psd,gaussianVectorLaw_covariance covarianceExample_noise_psd,
    ?_,?_,covarianceExampleJoint_loss,covarianceExampleJoint_information,covarianceExample_rate⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [exampleSourceCovariance,exampleOutputCovariance,exampleNoiseCovariance]
  · norm_num [Matrix.trace,Matrix.diag,Fin.sum_univ_two,exampleNoiseCovariance]

end

end MathLibrary.InformationTheory.RateDistortion.VectorGaussian
