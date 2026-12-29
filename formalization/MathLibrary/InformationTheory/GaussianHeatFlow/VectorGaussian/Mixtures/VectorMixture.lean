import MathLibrary.InformationTheory.GaussianHeatFlow.VectorGaussian.VectorScore

/-!
# Actual finite mixtures of nondegenerate multivariate Gaussians
-/

open scoped BigOperators ENNReal NNReal MeasureTheory RealInnerProductSpace
open MeasureTheory ProbabilityTheory Set Matrix InnerProductSpace
open MathLibrary.InformationTheory.RateDistortion.VectorGaussian

namespace MathLibrary.InformationTheory.GaussianHeatFlow

noncomputable section

structure VectorGaussianMixture (n : ℕ) (ι : Type*) [Fintype ι] where
  weight : ι → ℝ≥0
  mean : ι → GaussianSpace n
  covariance : ι → Matrix (Fin n) (Fin n) ℝ
  weight_pos : ∀ i, 0 < weight i
  weight_sum : ∑ i, weight i = 1
  covariance_pos : ∀ i, (covariance i).PosDef

namespace VectorGaussianMixture

variable {n : ℕ} {ι : Type*} [Fintype ι] (P : VectorGaussianMixture n ι)

abbrev componentLaw (i : ι) := multivariateGaussian (P.mean i) (P.covariance i)

abbrev normal (i : ι) := vectorNormalDensity (P.mean i) (P.covariance i) (P.covariance_pos i)

def component (i : ι) (x : GaussianSpace n) : ℝ := (P.weight i : ℝ) * P.normal i x

def componentScore (i : ι) (x : GaussianSpace n) : GaussianSpace n :=
  -(matrixAction (P.covariance i)⁻¹ (x-P.mean i))

def density (x : GaussianSpace n) : ℝ := ∑ i, P.component i x

def law : Measure (GaussianSpace n) := ∑ i, (P.weight i : ℝ≥0∞) • P.componentLaw i

theorem component_pos (i : ι) (x : GaussianSpace n) : 0 < P.component i x :=
  mul_pos (NNReal.coe_pos.mpr (P.weight_pos i)) (vectorNormalDensity_pos _ _ _ x)

include P in
theorem nonempty_components : Nonempty ι := by
  by_contra! h
  letI := h
  simpa using P.weight_sum

theorem density_pos (x : GaussianSpace n) : 0 < P.density x :=
  letI := P.nonempty_components
  Finset.sum_pos (fun i _ => P.component_pos i x) Finset.univ_nonempty

theorem continuous_component (i : ι) : Continuous (P.component i) :=
  (continuous_vectorNormalDensity _ _ _).const_mul _

theorem continuous_density : Continuous P.density :=
  continuous_finset_sum _ fun i _ => P.continuous_component i

theorem law_withDensity :
    P.law = (volume : Measure (GaussianSpace n)).withDensity (fun x => ENNReal.ofReal (P.density x)) := by
  refine Measure.ext fun s hs => ?_
  rw [law, Measure.finset_sum_apply _ _ s, withDensity_apply _ hs]
  simp_rw [Measure.smul_apply]
  have hi (i : ι) : P.componentLaw i s = ∫⁻ x in s, ENNReal.ofReal (P.normal i x) := by
    rw [componentLaw, vectorNormalLaw_withDensity _ _ (P.covariance_pos i), withDensity_apply _ hs]
  simp_rw [hi, smul_eq_mul]
  have hm (i : ι) : Measurable (fun x => ENNReal.ofReal (P.component i x)) :=
    ENNReal.measurable_ofReal.comp (P.continuous_component i).measurable
  simp_rw [density, ENNReal.ofReal_sum_of_nonneg (fun i _ => (P.component_pos i _).le),
    lintegral_finset_sum _ (fun i _ => hm i)]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hc (x : GaussianSpace n) : ENNReal.ofReal (P.component i x) =
      (P.weight i : ℝ≥0∞) * ENNReal.ofReal (P.normal i x) := by
    rw [component, ENNReal.ofReal_mul (NNReal.coe_nonneg _), ENNReal.ofReal_coe_nnreal]
  simp_rw [hc]
  have hf : Measurable (fun x => ENNReal.ofReal (P.normal i x)) :=
    ENNReal.measurable_ofReal.comp (continuous_vectorNormalDensity _ _ _).measurable
  exact (lintegral_const_mul (μ := volume.restrict s) (P.weight i : ℝ≥0∞) hf).symm

instance law_probability : IsProbabilityMeasure P.law where
  measure_univ := by
    rw [law, Measure.finset_sum_apply _ _ univ]
    simp only [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
    exact_mod_cast P.weight_sum

theorem integral_law_eq_density {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : GaussianSpace n → E) :
    (∫ x, g x ∂P.law) = ∫ x, P.density x • g x := by
  have hf : Measurable (fun x => ENNReal.ofReal (P.density x)) :=
    ENNReal.measurable_ofReal.comp P.continuous_density.measurable
  rw [P.law_withDensity, integral_withDensity_eq_integral_toReal_smul hf
    (.of_forall fun _ => ENNReal.ofReal_lt_top) g]
  simp only [ENNReal.toReal_ofReal (P.density_pos _).le]

theorem component_hasFDerivAt (i : ι) (x : GaussianSpace n) :
    HasFDerivAt (P.component i) (toDual ℝ (GaussianSpace n) (P.component i x • P.componentScore i x)) x := by
  have h := (vectorNormal_log_hasGradientAt (P.mean i) (P.covariance i) (P.covariance_pos i) x).hasFDerivAt.exp
  simp_rw [Real.exp_log (vectorNormalDensity_pos _ _ _ _)] at h
  simpa only [component, componentScore, ← map_smul, smul_smul, smul_eq_mul] using
    h.const_mul (P.weight i : ℝ)

theorem density_hasFDerivAt (x : GaussianSpace n) :
    HasFDerivAt P.density (toDual ℝ (GaussianSpace n) (∑ i, P.component i x • P.componentScore i x)) x := by
  rw [map_sum]
  have h := HasFDerivAt.sum (u := Finset.univ) fun i _ => P.component_hasFDerivAt i x
  simpa only [Finset.sum_apply, density] using
    (show HasFDerivAt (fun x => (∑ i, P.component i) x) _ x from h)

theorem density_smul_score (x : GaussianSpace n) :
    P.density x • vectorScore P.density x = ∑ i, P.component i x • P.componentScore i x := by
  have h := (P.density_hasFDerivAt x).log (P.density_pos x).ne'
  have hGrad : HasGradientAt (fun y => Real.log (P.density y))
      ((P.density x)⁻¹ • ∑ i, P.component i x • P.componentScore i x) x := by
    rw [hasGradientAt_iff_hasFDerivAt, map_smul]
    exact h
  have hScore : vectorScore P.density x =
      (P.density x)⁻¹ • ∑ i, P.component i x • P.componentScore i x :=
    hGrad.differentiableAt.hasGradientAt.unique hGrad
  rw [hScore, smul_smul, mul_inv_cancel₀ (P.density_pos x).ne', one_smul]

theorem continuous_score : Continuous (vectorScore P.density) := by
  have h (x : GaussianSpace n) : vectorScore P.density x =
      (P.density x)⁻¹ • ∑ i, P.component i x • P.componentScore i x := by
    rw [← P.density_smul_score, smul_smul, inv_mul_cancel₀ (P.density_pos x).ne', one_smul]
  rw [funext h]
  refine (P.continuous_density.inv₀ (fun x => (P.density_pos x).ne')).smul
    (continuous_finset_sum _ fun i _ => (P.continuous_component i).smul ?_)
  unfold componentScore
  fun_prop

theorem identity_memLp : MemLp (fun x : GaussianSpace n => x) 2 P.law := by
  rw [memLp_two_iff_integrable_sq_norm (by fun_prop), law]
  exact integrable_finset_sum_measure.mpr fun i _ =>
    ((memLp_two_iff_integrable_sq_norm (by fun_prop)).mp
      (IsGaussian.memLp_two_id (μ := P.componentLaw i))).smul_measure ENNReal.coe_ne_top

theorem score_memLp : MemLp (vectorScore P.density) 2 P.law := by
  classical
  let C := ∑ i, ‖matrixAction (P.covariance i)⁻¹‖ * (1+‖P.mean i‖)
  have hBound (i : ι) (x : GaussianSpace n) : ‖P.componentScore i x‖ ≤ C * (1+‖x‖) := by
    have hTerm : ‖matrixAction (P.covariance i)⁻¹‖ * (1+‖P.mean i‖) ≤ C :=
      Finset.single_le_sum (f := fun j => ‖matrixAction (P.covariance j)⁻¹‖ * (1+‖P.mean j‖))
        (fun j _ => by positivity) (Finset.mem_univ i)
    rw [componentScore, norm_neg]
    apply ((matrixAction (P.covariance i)⁻¹).le_opNorm (x-P.mean i)).trans
    have hApprox : ‖x-P.mean i‖ ≤ (1+‖P.mean i‖)*(1+‖x‖) :=
      (norm_sub_le _ _).trans (by nlinarith [mul_nonneg (norm_nonneg x) (norm_nonneg (P.mean i))])
    calc
      _ ≤ ‖matrixAction (P.covariance i)⁻¹‖ * ((1+‖P.mean i‖)*(1+‖x‖)) :=
        mul_le_mul_of_nonneg_left hApprox (norm_nonneg _)
      _ = (‖matrixAction (P.covariance i)⁻¹‖ * (1+‖P.mean i‖)) * (1+‖x‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hTerm (by positivity)
  have hG : MemLp (fun x : GaussianSpace n => C * (1+‖x‖)) 2 P.law :=
    ((memLp_const (1 : ℝ)).add P.identity_memLp.norm).const_mul C
  refine hG.mono' P.continuous_score.measurable.aestronglyMeasurable (.of_forall fun x => ?_)
  have hx : P.density x * ‖vectorScore P.density x‖ ≤ P.density x * (C*(1+‖x‖)) := calc
    _ = ‖P.density x • vectorScore P.density x‖ := by
      rw [norm_smul, Real.norm_of_nonneg (P.density_pos x).le]
    _ = ‖∑ i, P.component i x • P.componentScore i x‖ := by rw [P.density_smul_score]
    _ ≤ ∑ i, P.component i x * ‖P.componentScore i x‖ := by
      simpa only [norm_smul, Real.norm_of_nonneg (P.component_pos _ _).le] using
        norm_sum_le Finset.univ (fun i => P.component i x • P.componentScore i x)
    _ ≤ ∑ i, P.component i x * (C*(1+‖x‖)) :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hBound i x) (P.component_pos i x).le
    _ = _ := by
      change (∑ i, P.component i x * (C*(1+‖x‖))) = (∑ i, P.component i x) * (C*(1+‖x‖))
      exact (Finset.sum_mul Finset.univ (fun i => P.component i x) (C*(1+‖x‖))).symm
  exact (mul_le_mul_iff_right₀ (P.density_pos x)).mp (by simpa only [mul_comm (P.density x)] using hx)

end VectorGaussianMixture

end

end MathLibrary.InformationTheory.GaussianHeatFlow
