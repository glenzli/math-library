import MathLibrary.InformationTheory.GaussianHeatFlow.VectorGaussian.Mixtures.VectorMixture

/-!
# Score moments and the Fisher lower bound in arbitrary finite dimension
-/

open scoped BigOperators ENNReal NNReal MeasureTheory ProbabilityTheory RealInnerProductSpace
open MeasureTheory ProbabilityTheory Matrix InnerProductSpace Filter
open MathLibrary.InformationTheory.RateDistortion.VectorGaussian

namespace MathLibrary.InformationTheory.GaussianHeatFlow

noncomputable section

private theorem integrable_real_inner_of_memLp {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {F G : Ω → E}
    (hF : MemLp F 2 μ) (hG : MemLp G 2 μ) : Integrable (fun x => ⟪F x,G x⟫) μ := by
  refine (hF.norm.integrable_mul hG.norm).mono' (hF.1.inner hG.1) (.of_forall fun x => ?_)
  exact abs_real_inner_le_norm _ _

private theorem integral_gaussian_centered_action {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (m : GaussianSpace n) (L : GaussianSpace n →L[ℝ] GaussianSpace n) :
    (∫ x, L (x-m) ∂multivariateGaussian m A) = 0 := by
  have h : Integrable (fun x => x-m) (multivariateGaussian m A) :=
    IsGaussian.integrable_fun_id.sub (integrable_const m)
  rw [L.integral_comp_comm h, integral_sub IsGaussian.integrable_fun_id (integrable_const m),
    integral_id_multivariateGaussian, integral_const]
  simp

private theorem normalAction_memLp {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (m c : GaussianSpace n) (L : GaussianSpace n →L[ℝ] GaussianSpace n) :
    MemLp (fun x => L (x-c)) 2 (multivariateGaussian m A) := by
  simp only [map_sub]
  exact ((IsGaussian.hasGaussianLaw_id (μ := multivariateGaussian m A)).map L).memLp_two.sub (memLp_const _)

private theorem gaussian_cross_coordinate {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) (m c u v : GaussianSpace n) :
    (∫ x, ⟪u,x-c⟫ * ⟪v,x-m⟫ ∂multivariateGaussian m A) = ⟪v,matrixAction A u⟫ := by
  let μ := multivariateGaussian m A
  let F := innerSL ℝ u
  let G := innerSL ℝ v
  have hF : MemLp (fun x => F x) 2 μ :=
    ((IsGaussian.hasGaussianLaw_id (μ := μ)).map F).memLp_two
  have hG : MemLp (fun x => G x) 2 μ :=
    ((IsGaussian.hasGaussianLaw_id (μ := μ)).map G).memLp_two
  have hf : MemLp (fun x => F x-F c) 2 μ := hF.sub (memLp_const (F c))
  have hg : MemLp (fun x => G x-G m) 2 μ := hG.sub (memLp_const (G m))
  simp only [inner_sub_right]
  change (∫ x, (F x-F c) * (G x-G m) ∂μ) = _
  have hMean : (∫ x, G x-G m ∂μ) = 0 := by
    rw [integral_sub (hG.integrable (by norm_num)) (integrable_const _), integral_const,
      G.integral_comp_comm IsGaussian.integrable_fun_id, integral_id_multivariateGaussian]
    simp
  have hCov := covariance_eq_sub hf hg
  simp only [Pi.mul_apply] at hCov
  rw [← sub_zero (∫ x, (F x-F c) * (G x-G m) ∂μ), ← mul_zero (∫ x, F x-F c ∂μ),
    ← hMean, ← hCov, covariance_sub_const_left (hF.integrable (by norm_num)),
    covariance_sub_const_right (hG.integrable (by norm_num)), covariance_comm]
  exact multivariateGaussian_inner_covariance m hA.posSemidef v u

private theorem gaussian_inverse_covariance_moment {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) (m c : GaussianSpace n) :
    (∫ x, ⟪x-c, matrixAction A⁻¹ (x-m)⟫ ∂multivariateGaussian m A) = (n : ℝ) := by
  let μ := multivariateGaussian m A
  let e (i : Fin n) : GaussianSpace n := EuclideanSpace.single i 1
  have hCoordinate (x : GaussianSpace n) (i : Fin n) : ⟪e i,x⟫ = x i := by
    simpa only [map_one, one_mul] using EuclideanSpace.inner_single_left (𝕜 := ℝ) i 1 x
  have hExpansion (x : GaussianSpace n) : ⟪x-c, matrixAction A⁻¹ (x-m)⟫ =
      ∑ i, ⟪e i,x-c⟫ * ⟪matrixAction A⁻¹ (e i),x-m⟫ := by
    simp_rw [matrixAction_inner_symmetric hA.1.inv, hCoordinate, PiLp.inner_apply]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hLp (u c : GaussianSpace n) : MemLp (fun x => ⟪u,x-c⟫) 2 μ :=
    ((normalAction_memLp (A := A) m c (ContinuousLinearMap.id ℝ _)).const_inner u)
  simp_rw [hExpansion]
  rw [integral_finset_sum _ (f := fun i x => ⟪e i,x-c⟫ * ⟪matrixAction A⁻¹ (e i),x-m⟫)
    (fun i _ => (hLp (e i) c).integrable_mul (hLp (matrixAction A⁻¹ (e i)) m))]
  have hUnit (i : Fin n) : ⟪e i,e i⟫ = 1 := by rw [hCoordinate]; simp [e]
  calc
    _ = ∑ i : Fin n, (1 : ℝ) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      calc
        _ = ⟪matrixAction A⁻¹ (e i), matrixAction A (e i)⟫ :=
          gaussian_cross_coordinate hA m c (e i) (matrixAction A⁻¹ (e i))
        _ = ⟪e i, e i⟫ := by rw [matrixAction_inner_symmetric hA.1.inv, matrixAction_inv_mul hA]
        _ = 1 := hUnit i
    _ = _ := by simp

namespace VectorGaussianMixture

variable {n : ℕ} {ι : Type*} [Fintype ι] (P : VectorGaussianMixture n ι)

private theorem weighted_density_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {i : ι} {g : GaussianSpace n → E} (hg : Integrable g (P.componentLaw i)) :
    Integrable (fun x => P.component i x • g x) ∧
    (∫ x, P.component i x • g x) = (P.weight i : ℝ) • ∫ x, g x ∂P.componentLaw i := by
  have hLaw : P.componentLaw i = (volume : Measure (GaussianSpace n)).withDensity
      (fun x => ENNReal.ofReal (P.normal i x)) := vectorNormalLaw_withDensity _ _ _
  have hf : Measurable (fun x => ENNReal.ofReal (P.normal i x)) :=
    ENNReal.measurable_ofReal.comp (continuous_vectorNormalDensity _ _ _).measurable
  have hTop : ∀ᵐ x ∂(volume : Measure (GaussianSpace n)), ENNReal.ofReal (P.normal i x) < ∞ :=
    .of_forall fun _ => ENNReal.ofReal_lt_top
  rw [hLaw, integrable_withDensity_iff_integrable_smul' hf hTop] at hg
  simp only [ENNReal.toReal_ofReal (vectorNormalDensity_pos _ _ _ _).le] at hg
  constructor
  · simpa only [component, SemigroupAction.mul_smul, Pi.smul_apply] using hg.smul (P.weight i : ℝ)
  · rw [hLaw, integral_withDensity_eq_integral_toReal_smul hf hTop g]
    simp only [ENNReal.toReal_ofReal (vectorNormalDensity_pos _ _ _ _).le, component, SemigroupAction.mul_smul,
      integral_smul]

theorem score_mean_zero : (∫ x, vectorScore P.density x ∂P.law) = 0 := by
  have hInt (i : ι) : Integrable (P.componentScore i) (P.componentLaw i) :=
    ((normalAction_memLp (P.mean i) (P.mean i) (matrixAction (P.covariance i)⁻¹)).neg).integrable (by norm_num)
  rw [P.integral_law_eq_density, integral_congr_ae (.of_forall P.density_smul_score),
    integral_finset_sum _ fun i _ => (P.weighted_density_integral (hInt i)).1]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [(P.weighted_density_integral (hInt i)).2]
  change (P.weight i : ℝ) • (∫ x, -(matrixAction (P.covariance i)⁻¹ (x-P.mean i)) ∂P.componentLaw i) = 0
  rw [integral_neg, integral_gaussian_centered_action, neg_zero, smul_zero]

theorem score_centered_moment (c : GaussianSpace n) :
    (∫ x, ⟪x-c, vectorScore P.density x⟫ ∂P.law) = -(n : ℝ) := by
  let G (i : ι) (x : GaussianSpace n) := ⟪x-c, P.componentScore i x⟫
  have hG (i : ι) : Integrable (G i) (P.componentLaw i) :=
    integrable_real_inner_of_memLp
      (normalAction_memLp (P.mean i) c (ContinuousLinearMap.id ℝ _))
      (normalAction_memLp (P.mean i) (P.mean i) (matrixAction (P.covariance i)⁻¹)).neg
  have hPoint (x : GaussianSpace n) : P.density x • ⟪x-c,vectorScore P.density x⟫ =
      ∑ i, P.component i x • G i x := by
    rw [smul_eq_mul, ← real_inner_smul_right, P.density_smul_score, inner_sum]
    exact Finset.sum_congr rfl fun i _ => real_inner_smul_right _ _ _
  rw [P.integral_law_eq_density, integral_congr_ae (.of_forall hPoint),
    integral_finset_sum _ fun i _ => (P.weighted_density_integral (hG i)).1]
  have h (i : ι) : (∫ x, P.component i x • G i x) = (P.weight i : ℝ) * (-(n : ℝ)) := by
    rw [(P.weighted_density_integral (hG i)).2]
    change (P.weight i : ℝ) * (∫ x, ⟪x-c,-(matrixAction (P.covariance i)⁻¹ (x-P.mean i))⟫
      ∂P.componentLaw i) = _
    simp_rw [inner_neg_right, integral_neg, gaussian_inverse_covariance_moment (P.covariance_pos i)]
  rw [Finset.sum_congr rfl (fun i _ => h i), ← Finset.sum_mul, ← NNReal.coe_sum, P.weight_sum,
    NNReal.coe_one, one_mul]

theorem fisher_eq_law : vectorFisher P.density = ∫ x, ‖vectorScore P.density x‖^2 ∂P.law :=
  (P.integral_law_eq_density _).symm

end VectorGaussianMixture

end

end MathLibrary.InformationTheory.GaussianHeatFlow
