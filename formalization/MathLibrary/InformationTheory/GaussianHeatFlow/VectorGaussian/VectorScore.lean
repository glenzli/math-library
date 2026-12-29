import MathLibrary.InformationTheory.GaussianHeatFlow.VectorGaussian.VectorDensity
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Score and Fisher information of a nondegenerate multivariate Gaussian
-/

open scoped BigOperators Gradient ENNReal NNReal MeasureTheory ProbabilityTheory RealInnerProductSpace
open MeasureTheory ProbabilityTheory Matrix WithLp InnerProductSpace
open MathLibrary.InformationTheory.RateDistortion.VectorGaussian

namespace MathLibrary.InformationTheory.GaussianHeatFlow

noncomputable section

abbrev matrixAction {n : ℕ} :=
  Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)

theorem matrixAction_inv_mul {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    (x : GaussianSpace n) : matrixAction A⁻¹ (matrixAction A x) = x := by
  change (matrixAction A⁻¹ * matrixAction A) x = x
  rw [← map_mul, A.nonsing_inv_mul (isUnit_iff_ne_zero.mpr hA.det_pos.ne'), map_one]
  rfl

theorem matrixAction_inner_symmetric {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (x y : GaussianSpace n) :
    ⟪matrixAction A x, y⟫ = ⟪x, matrixAction A y⟫ := by
  have hStar := (matrixAction (n := n)).map_star' A
  change matrixAction Aᴴ = (matrixAction A).adjoint at hStar
  rw [hA.eq] at hStar
  exact congrArg (fun L : GaussianSpace n →L[ℝ] GaussianSpace n => ⟪L x, y⟫) hStar |>.trans
    ((matrixAction A).adjoint_inner_left y x)

private theorem matrixAction_inv_eigenvector {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) (i : Fin n) :
    matrixAction A⁻¹ (hA.1.eigenvectorBasis i) =
      (hA.1.eigenvalues i)⁻¹ • hA.1.eigenvectorBasis i := by
  have hVec : matrixAction A (hA.1.eigenvectorBasis i) =
      hA.1.eigenvalues i • hA.1.eigenvectorBasis i := by
    apply WithLp.ofLp_injective 2
    exact hA.1.mulVec_eigenvectorBasis i
  have h := matrixAction_inv_mul hA (hA.1.eigenvectorBasis i)
  rw [hVec, map_smul] at h
  have he := congrArg (fun y : GaussianSpace n => (hA.1.eigenvalues i)⁻¹ • y) h
  simpa only [smul_smul, inv_mul_cancel₀ (hA.eigenvalues_pos i).ne', one_smul] using he

theorem vectorNormal_quadratic_form {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    (w : GaussianSpace n) :
    ⟪w, matrixAction A⁻¹ w⟫ = ∑ i, (gaussianCoordinates hA.1.eigenvectorBasis w i)^2 /
      (eigenVariances hA.posSemidef i : ℝ) := by
  let b := hA.1.eigenvectorBasis
  rw [← b.repr.inner_map_map w (matrixAction A⁻¹ w), PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  change gaussianCoordinates b (matrixAction A⁻¹ w) i * gaussianCoordinates b w i = _
  have hEigen : matrixAction A⁻¹ (b i) = (hA.1.eigenvalues i)⁻¹ • b i :=
    matrixAction_inv_eigenvector hA i
  rw [gaussianCoordinates_apply b (matrixAction A⁻¹ w), ← matrixAction_inner_symmetric hA.1.inv]
  have hInner : ⟪matrixAction A⁻¹ (b i),w⟫ = ⟪(hA.1.eigenvalues i)⁻¹ • b i,w⟫ :=
    congrArg (fun u : GaussianSpace n => ⟪u,w⟫) hEigen
  calc
    _ = ⟪(hA.1.eigenvalues i)⁻¹ • b i,w⟫ * gaussianCoordinates b w i :=
      congrArg (fun z : ℝ => z * gaussianCoordinates b w i) hInner
    _ = _ := by
      rw [real_inner_smul_left]
      erw [← gaussianCoordinates_apply b w i]
      change (hA.1.eigenvalues i)⁻¹ * gaussianCoordinates b w i * gaussianCoordinates b w i =
        (gaussianCoordinates b w i)^2 / hA.1.eigenvalues i
      ring

def vectorNormalLogConstant {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) : ℝ :=
  ∑ i, -Real.log (2 * Real.pi * (eigenVariances hA.posSemidef i : ℝ))/2

theorem vectorNormal_log_density {n : ℕ} (m : GaussianSpace n) (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.PosDef) (x : GaussianSpace n) :
    Real.log (vectorNormalDensity m A hA x) =
      vectorNormalLogConstant hA - ⟪x - m, matrixAction A⁻¹ (x - m)⟫/2 := by
  let v := eigenVariances hA.posSemidef
  let e := gaussianCoordinates hA.1.eigenvectorBasis
  have hNonzero (i : Fin n) (_ : i ∈ Finset.univ) : normalDensity (e m i) (v i) (e x i) ≠ 0 :=
    (normalDensity_pos _ (NNReal.coe_pos.mpr (gaussianCoordinates_positiveVariances hA i)) _).ne'
  change Real.log (∏ i, normalDensity (e m i) (v i) (e x i)) = _
  rw [Real.log_prod hNonzero, vectorNormal_quadratic_form hA, vectorNormalLogConstant,
    Finset.sum_div, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [normalDensity_log _ (NNReal.coe_pos.mpr (gaussianCoordinates_positiveVariances hA i))]
  simp only [e, gaussianCoordinates_apply, inner_sub_right]
  ring

theorem vectorNormal_log_hasGradientAt {n : ℕ} (m : GaussianSpace n)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.PosDef) (x : GaussianSpace n) :
    HasGradientAt (fun y => Real.log (vectorNormalDensity m A hA y))
      (-(matrixAction A⁻¹ (x-m))) x := by
  simp_rw [vectorNormal_log_density]
  simp only [div_eq_mul_inv]
  rw [hasGradientAt_iff_hasFDerivAt]
  let L : GaussianSpace n →L[ℝ] GaussianSpace n := matrixAction A⁻¹
  have hShift := (hasFDerivAt_id (𝕜 := ℝ) x).sub_const m
  have hLinear := L.hasFDerivAt.comp x hShift
  have hQuadratic := hShift.inner ℝ hLinear
  have h := (hasFDerivAt_const (vectorNormalLogConstant hA) x).sub (hQuadratic.mul_const 2⁻¹)
  convert h using 1
  apply ContinuousLinearMap.ext
  intro y
  simp only [InnerProductSpace.toDual_apply_apply, Function.comp_apply, id_eq, inner_neg_left,
    zero_sub]
  change -⟪L (x-m),y⟫ = -((2 : ℝ)⁻¹ * (⟪x-m,L y⟫ + ⟪y,L (x-m)⟫))
  rw [← matrixAction_inner_symmetric hA.1.inv (x-m) y, real_inner_comm y (L (x-m))]
  ring

def vectorScore {n : ℕ} (f : GaussianSpace n → ℝ) (x : GaussianSpace n) : GaussianSpace n :=
  ∇ (fun y => Real.log (f y)) x

def vectorFisher {n : ℕ} (f : GaussianSpace n → ℝ) : ℝ :=
  ∫ x, f x * ‖vectorScore f x‖^2

theorem vectorNormal_score {n : ℕ} (m : GaussianSpace n) (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.PosDef) (x : GaussianSpace n) :
    vectorScore (vectorNormalDensity m A hA) x = -(matrixAction A⁻¹ (x-m)) :=
  congrFun (gradient_eq (vectorNormal_log_hasGradientAt m A hA)) x

theorem continuous_vectorNormalDensity {n : ℕ} (m : GaussianSpace n)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.PosDef) :
    Continuous (vectorNormalDensity m A hA) := by
  have h : Continuous (gaussianCoordinates hA.1.eigenvectorBasis) :=
    continuous_pi fun i => by
      simp only [gaussianCoordinates_apply]
      exact continuous_const.inner continuous_id
  exact (continuous_diagonalNormalDensity _ _).comp h

theorem integral_vectorNormalLaw_eq_density {n : ℕ} {m : GaussianSpace n}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) (g : GaussianSpace n → ℝ) :
    (∫ x, g x ∂multivariateGaussian m A) = ∫ x, vectorNormalDensity m A hA x * g x := by
  have hf : Measurable (fun x => ENNReal.ofReal (vectorNormalDensity m A hA x)) :=
    ENNReal.measurable_ofReal.comp (continuous_vectorNormalDensity m A hA).measurable
  rw [vectorNormalLaw_withDensity m A hA, integral_withDensity_eq_integral_toReal_smul hf
    (.of_forall fun _ => ENNReal.ofReal_lt_top) g]
  simp only [ENNReal.toReal_ofReal (vectorNormalDensity_pos m A hA _).le, smul_eq_mul]

theorem multivariateGaussian_inner_covariance {n : ℕ} (m : GaussianSpace n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef) (x y : GaussianSpace n) :
    cov[fun w => ⟪x,w⟫, fun w => ⟪y,w⟫; multivariateGaussian m A] = ⟪x, matrixAction A y⟫ := by
  rw [← covarianceBilin_apply_eq_cov IsGaussian.memLp_two_id,
    covarianceBilin_multivariateGaussian hA, inner_toEuclideanCLM]

theorem vectorNormal_fisher_trace {n : ℕ} (m : GaussianSpace n)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.PosDef) :
    vectorFisher (vectorNormalDensity m A hA) = Matrix.trace A⁻¹ := by
  let μ := multivariateGaussian m A
  let e (i : Fin n) : GaussianSpace n := EuclideanSpace.single i 1
  let F (i : Fin n) : GaussianSpace n →L[ℝ] ℝ := innerSL ℝ (matrixAction A⁻¹ (e i))
  have hMean (i : Fin n) : (∫ w, F i w ∂μ) = F i m := by
    rw [ContinuousLinearMap.integral_comp_comm (F i) IsGaussian.integrable_fun_id,
      integral_id_multivariateGaussian]
  have hCoord (i : Fin n) (x : GaussianSpace n) : (matrixAction A⁻¹ (x-m)) i = F i x - F i m := by
    rw [← map_sub]
    change (matrixAction A⁻¹ (x-m)) i = ⟪matrixAction A⁻¹ (e i), x-m⟫
    rw [matrixAction_inner_symmetric hA.1.inv]
    symm
    simpa only [map_one, one_mul] using
      EuclideanSpace.inner_single_left (𝕜 := ℝ) i 1 (matrixAction A⁻¹ (x-m))
  have hInt (i : Fin n) : Integrable (fun x => (F i x - F i m)^2) μ := by
    have hSecond := ((IsGaussian.hasGaussianLaw_id (μ := μ)).map (F i)).memLp_two
    exact ((hSecond.sub (memLp_const (F i m))).integrable_sq)
  unfold vectorFisher
  simp_rw [vectorNormal_score, norm_neg]
  rw [← integral_vectorNormalLaw_eq_density hA]
  change (∫ x, ‖matrixAction A⁻¹ (x-m)‖^2 ∂μ) = _
  simp_rw [EuclideanSpace.real_norm_sq_eq, hCoord]
  rw [integral_finset_sum _ (fun i _ => hInt i), Matrix.trace]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← hMean i, ← variance_eq_integral (F i).continuous.measurable.aemeasurable,
    ← covariance_self (F i).continuous.measurable.aemeasurable]
  change cov[fun x => ⟪matrixAction A⁻¹ (e i), x⟫,
    fun x => ⟪matrixAction A⁻¹ (e i), x⟫; multivariateGaussian m A] = A⁻¹ i i
  rw [multivariateGaussian_inner_covariance m hA.posSemidef, matrixAction_inner_symmetric hA.1.inv,
    matrixAction_inv_mul hA]
  have hSingle : ⟪e i, matrixAction A⁻¹ (e i)⟫ = (matrixAction A⁻¹ (e i)) i := by
    simpa only [map_one, one_mul] using EuclideanSpace.inner_single_left (𝕜 := ℝ) i 1
      (matrixAction A⁻¹ (e i))
  rw [hSingle]
  change (A⁻¹ *ᵥ Pi.single i 1) i = _
  rw [Matrix.mulVec_single_one]
  rfl

end

end MathLibrary.InformationTheory.GaussianHeatFlow
