import MathLibrary.InformationTheory.RateDistortion.VectorGaussian.DiagonalOptimum.DiagonalOptimum
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Analysis.Matrix.PosDef

/-!
# Orthogonal diagonalization of a possibly degenerate Gaussian vector
-/

open scoped BigOperators ENNReal NNReal RealInnerProductSpace
open Classical MeasureTheory ProbabilityTheory Matrix Set WithLp

namespace MathLibrary.InformationTheory.RateDistortion.VectorGaussian

noncomputable section

abbrev GaussianSpace (n : ℕ) := EuclideanSpace ℝ (Fin n)

def gaussianVectorLaw {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) : Measure (RealVector n) :=
  (multivariateGaussian 0 K).map (MeasurableEquiv.toLp 2 (RealVector n)).symm

instance gaussianVectorLaw_probability {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) :
    IsProbabilityMeasure (gaussianVectorLaw K) :=
  (multivariateGaussian 0 K).isProbabilityMeasure_map
    (MeasurableEquiv.toLp 2 (RealVector n)).symm.measurable.aemeasurable

def basisCoordinates {n : ℕ} (b : OrthonormalBasis (Fin n) ℝ (GaussianSpace n)) :
    GaussianSpace n →L[ℝ] RealVector n :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)).toContinuousLinearMap.comp
    b.repr.toContinuousLinearEquiv.toContinuousLinearMap

theorem basisCoordinates_apply {n : ℕ} (b : OrthonormalBasis (Fin n) ℝ (GaussianSpace n))
    (x : GaussianSpace n) (i : Fin n) : basisCoordinates b x i = ⟪b i,x⟫ :=
  b.repr_apply_apply x i

def orthogonalCoordinates {n : ℕ} (b : OrthonormalBasis (Fin n) ℝ (GaussianSpace n)) :
    RealVector n ≃ᵐ RealVector n :=
  ((MeasurableEquiv.toLp 2 (RealVector n)).trans
    b.repr.toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv).trans
    (MeasurableEquiv.toLp 2 (RealVector n)).symm

theorem orthogonalCoordinates_squareLoss {n : ℕ} (b : OrthonormalBasis (Fin n) ℝ (GaussianSpace n))
    (x y : RealVector n) :
    vectorSquareLoss (orthogonalCoordinates b x,orthogonalCoordinates b y) = vectorSquareLoss (x,y) := by
  have h₀ : vectorSquareLoss (x,y) = ‖(toLp 2 x : GaussianSpace n)-toLp 2 y‖^2 :=
    by rw [EuclideanSpace.real_norm_sq_eq]; rfl
  have h₁ : vectorSquareLoss (orthogonalCoordinates b x,orthogonalCoordinates b y) =
      ‖b.repr (toLp 2 x)-b.repr (toLp 2 y)‖^2 :=
    by rw [EuclideanSpace.real_norm_sq_eq]; rfl
  rw [h₁,h₀,← map_sub,b.repr.norm_map]

theorem basisCoordinates_gaussian_covariance {n : ℕ} {K : Matrix (Fin n) (Fin n) ℝ}
    (hK : K.PosSemidef) (b : OrthonormalBasis (Fin n) ℝ (GaussianSpace n)) (v : Fin n → ℝ≥0)
    (hEigen : ∀ j, K *ᵥ ⇑(b j) = (v j:ℝ) • ⇑(b j)) (i j : Fin n) :
    cov[fun x => basisCoordinates b x i, fun x => basisCoordinates b x j; multivariateGaussian 0 K] =
      if i = j then (v j:ℝ) else 0 := by
  simp_rw [basisCoordinates_apply]
  rw [← covarianceBilin_apply_eq_cov, covarianceBilin_multivariateGaussian hK, hEigen j]
  · rw [dotProduct_smul]
    have hij : ⇑(b i) ⬝ᵥ ⇑(b j) = if i=j then (1:ℝ) else 0 := by
      have h := orthonormal_iff_ite.mp b.orthonormal i j
      change ⟪b i,b j⟫ = _ at h
      have hInner (a c : ℝ) : ⟪a,c⟫ = a*c := by
        change c*a = a*c
        exact mul_comm c a
      simpa only [PiLp.inner_apply, hInner, dotProduct] using h
    rw [hij]
    split <;> simp [smul_eq_mul]
  · exact IsGaussian.memLp_two_id

theorem basisCoordinates_gaussian_marginal {n : ℕ} {K : Matrix (Fin n) (Fin n) ℝ}
    (hK : K.PosSemidef) (b : OrthonormalBasis (Fin n) ℝ (GaussianSpace n)) (v : Fin n → ℝ≥0)
    (hEigen : ∀ j, K *ᵥ ⇑(b j) = (v j:ℝ) • ⇑(b j)) (i : Fin n) :
    (multivariateGaussian 0 K).map (fun x => basisCoordinates b x i) = gaussianReal 0 (v i) := by
  let L : GaussianSpace n →L[ℝ] ℝ := (ContinuousLinearMap.proj i).comp (basisCoordinates b)
  have hv := basisCoordinates_gaussian_covariance hK b v hEigen i i
  change cov[L,L;multivariateGaussian 0 K] = _ at hv
  rw [if_pos rfl, covariance_self ((L.continuous.measurable).aemeasurable)] at hv
  change (multivariateGaussian 0 K).map L = _
  rw [IsGaussian.map_eq_gaussianReal, L.integral_comp_id_comm IsGaussian.integrable_id]
  change gaussianReal (L (∫ x, x ∂multivariateGaussian 0 K)) (variance L (multivariateGaussian 0 K)).toNNReal = _
  rw [integral_id_multivariateGaussian, map_zero, hv, Real.toNNReal_coe]

theorem gaussianVectorLaw_diagonalize_of_basis {n : ℕ} {K : Matrix (Fin n) (Fin n) ℝ}
    (hK : K.PosSemidef) (b : OrthonormalBasis (Fin n) ℝ (GaussianSpace n)) (v : Fin n → ℝ≥0)
    (hEigen : ∀ j, K *ᵥ ⇑(b j) = (v j:ℝ) • ⇑(b j)) :
    (gaussianVectorLaw K).map (orthogonalCoordinates b) = independentGaussian v := by
  let P := multivariateGaussian 0 K
  let X (i : Fin n) (w : GaussianSpace n) := basisCoordinates b w i
  have hm (i : Fin n) : Measurable (X i) := (measurable_pi_apply i).comp (basisCoordinates b).continuous.measurable
  have hg : HasGaussianLaw (fun w => (X · w)) P :=
    (IsGaussian.hasGaussianLaw_id (μ := P)).map_of_measurable (basisCoordinates b)
      (basisCoordinates b).continuous.measurable
  have hInd := hg.iIndepFun_of_covariance_eq_zero fun i j hij => by
    rw [basisCoordinates_gaussian_covariance hK b v hEigen, if_neg hij]
  have hProd := (iIndepFun_iff_map_fun_eq_pi_map (fun i => (hm i).aemeasurable)).mp hInd
  rw [gaussianVectorLaw, Measure.map_map (orthogonalCoordinates b).measurable
    (MeasurableEquiv.toLp 2 (RealVector n)).symm.measurable]
  change P.map (fun w i => X i w) = _
  rw [hProd,independentGaussian]
  congr 1
  funext i
  exact basisCoordinates_gaussian_marginal hK b v hEigen i

def eigenVariances {n : ℕ} {K : Matrix (Fin n) (Fin n) ℝ} (hK : K.PosSemidef) (i : Fin n) : ℝ≥0 :=
  ⟨hK.1.eigenvalues i,hK.eigenvalues_nonneg i⟩

theorem gaussianVectorLaw_diagonalize {n : ℕ} {K : Matrix (Fin n) (Fin n) ℝ} (hK : K.PosSemidef) :
    (gaussianVectorLaw K).map (orthogonalCoordinates hK.1.eigenvectorBasis) =
      independentGaussian (eigenVariances hK) :=
  gaussianVectorLaw_diagonalize_of_basis hK _ _ hK.1.mulVec_eigenvectorBasis

theorem gaussianVectorRate_diagonalize_of_basis {n : ℕ} {K : Matrix (Fin n) (Fin n) ℝ}
    (hK : K.PosSemidef) (b : OrthonormalBasis (Fin n) ℝ (GaussianSpace n)) (v : Fin n → ℝ≥0)
    (hEigen : ∀ j, K *ᵥ ⇑(b j) = (v j:ℝ) • ⇑(b j)) (D : ℝ≥0∞) :
    vectorRateDistortion (gaussianVectorLaw K) D = vectorRateDistortion (independentGaussian v) D := by
  rw [← gaussianVectorLaw_diagonalize_of_basis hK b v hEigen]
  exact (vectorRateDistortion_coordinate_equiv (gaussianVectorLaw K) D (orthogonalCoordinates b)
    (orthogonalCoordinates_squareLoss b)).symm

/-- Math Workspace anchor: #h-b551b68b59c2d348

The reverse-water-filling formula for an actual centered Gaussian with a
positive semidefinite covariance of positive trace. Each distortion is
the total over one vector sample. -/
theorem gaussianVector_reverseWaterFilling {n : ℕ} [NeZero n]
    {K : Matrix (Fin n) (Fin n) ℝ} (hK : K.PosSemidef) (hTrace : 0 < K.trace) (D : ℝ≥0) :
    vectorRateDistortion (gaussianVectorLaw K) (D:ℝ≥0∞) =
      if D = 0 then ⊤ else if (D:ℝ) < K.trace then
        ENNReal.ofReal (budgetRate (fun i => (eigenVariances hK i:ℝ)) D) else 0 := by
  have he : K.trace = totalVariance (fun i => (eigenVariances hK i:ℝ)) :=
    hK.1.trace_eq_sum_eigenvalues
  have hp : ∃ i, 0 < eigenVariances hK i := by
    by_contra hn
    have hSum : (0:ℝ) < totalVariance (fun i => (eigenVariances hK i:ℝ)) := he ▸ hTrace
    have hle : totalVariance (fun i => (eigenVariances hK i:ℝ)) ≤ 0 :=
      Finset.sum_nonpos fun i _ => le_of_not_gt fun hi => hn ⟨i,NNReal.coe_pos.mp hi⟩
    exact hSum.not_ge hle
  rw [gaussianVectorRate_diagonalize_of_basis hK hK.1.eigenvectorBasis
    (eigenVariances hK) hK.1.mulVec_eigenvectorBasis,
    independentGaussian_rateDistortion_curve (eigenVariances hK) hp, he]

end

end MathLibrary.InformationTheory.RateDistortion.VectorGaussian
