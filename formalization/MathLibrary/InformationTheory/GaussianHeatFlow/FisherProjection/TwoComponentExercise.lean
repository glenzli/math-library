import MathLibrary.InformationTheory.GaussianHeatFlow.FisherProjection.ScoreMoments

/-!
# A strictly smaller score norm after hiding a two-valued Gaussian label
-/

open scoped BigOperators ENNReal NNReal MeasureTheory
open Classical MeasureTheory ProbabilityTheory Set Filter
open MathLibrary.InformationTheory.RateDistortion.ScalarGaussian

namespace MathLibrary.InformationTheory.GaussianHeatFlow

noncomputable section

namespace RealGaussianMixture

variable {ι : Type*} [Fintype ι] (P : RealGaussianMixture ι)

theorem posterior_weight_test {t : ℝ} (ht : P.ValidAt t) (i : ι) {s : Set ℝ} (hs : MeasurableSet s) :
    (∫ x in s, P.component t i x / P.density t x ∂P.law t) =
      (P.weight i : ℝ) * (gaussianReal (P.mean i) (P.variance i+t).toNNReal).real s := by
  have hf : Measurable (fun x => ENNReal.ofReal (P.density t x)) :=
    ENNReal.measurable_ofReal.comp (P.continuous_density t).measurable
  have hv : (P.variance i+t).toNNReal = ⟨P.variance i+t,(ht i).le⟩ :=
    NNReal.eq (Real.coe_toNNReal _ (ht i).le)
  rw [P.law_withDensity ht, setIntegral_withDensity_eq_setIntegral_toReal_smul hf
    (.of_forall fun _ => ENNReal.ofReal_lt_top) _ hs, hv,
    normalDensity_gaussianLaw (P.mean i) (ht i)]
  have hN : IntegrableOn (normalDensity (P.mean i) (P.variance i+t)) s :=
    (integrable_gaussianPDFReal (P.mean i) ⟨P.variance i+t,(ht i).le⟩).integrableOn
  unfold Measure.real
  rw [withDensity_apply _ hs, ← ofReal_integral_eq_lintegral_ofReal hN
    (.of_forall fun x => (normalDensity_pos (P.mean i) (ht i) x).le),
    ENNReal.toReal_ofReal (integral_nonneg fun x => (normalDensity_pos (P.mean i) (ht i) x).le),
    ← integral_const_mul]
  refine setIntegral_congr_fun hs fun x _ => ?_
  change (ENNReal.ofReal (P.density t x)).toReal * (P.component t i x / P.density t x) = P.component t i x
  rw [ENNReal.toReal_ofReal (P.density_pos ht x).le, mul_div_cancel₀ _ (P.density_pos ht x).ne']

def completeScoreSquare (t x : ℝ) : ℝ :=
  ∑ i, P.component t i x * (P.componentScore t i x)^2

def posteriorScoreDeficit (t x : ℝ) : ℝ :=
  ∑ i, P.component t i x * (P.componentScore t i x - scalarScore (P.density t) x)^2

theorem posteriorScoreDeficit_eq {t : ℝ} (ht : P.ValidAt t) (x : ℝ) :
    P.posteriorScoreDeficit t x =
      P.completeScoreSquare t x - P.density t x * (scalarScore (P.density t) x)^2 := by
  let r := scalarScore (P.density t) x
  have he (i : ι) : P.component t i x * (P.componentScore t i x-r)^2 =
      P.component t i x*(P.componentScore t i x)^2 - (2*r)*(P.component t i x*P.componentScore t i x) +
        r^2*P.component t i x := by ring
  change (∑ i, P.component t i x * (P.componentScore t i x-r)^2) = _
  simp_rw [he]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  change P.completeScoreSquare t x - (2*r)*P.derivative t x + r^2*P.density t x = _
  have h : P.derivative t x = P.density t x * r := by
    unfold r
    rw [P.score_eq_derivative_div_density ht, mul_div_cancel₀ _ (P.density_pos ht x).ne']
  rw [h]
  change _ = P.completeScoreSquare t x - P.density t x * r^2
  ring

private theorem density_mul_componentScore_sq_integrable {t : ℝ} (ht : P.ValidAt t) (i : ι) :
    Integrable (fun x => normalDensity (P.mean i) (P.variance i+t) x * (P.componentScore t i x)^2) := by
  let σ := P.variance i+t
  have hv : 0 < σ := ht i
  have hg : Measurable (fun x => ENNReal.ofReal (normalDensity (P.mean i) σ x)) :=
    ENNReal.measurable_ofReal.comp (continuous_normalDensity _ _).measurable
  have h := (gaussian_integrable_sq_sub (P.mean i) ⟨σ,hv.le⟩ (P.mean i)).div_const (σ^2)
  have h₁ : Integrable (fun x => (P.componentScore t i x)^2)
      (gaussianReal (P.mean i) ⟨σ,hv.le⟩) := by
    simpa only [componentScore, div_pow, neg_sq] using h
  rw [normalDensity_gaussianLaw (P.mean i) hv,
    integrable_withDensity_iff_integrable_smul' hg (.of_forall fun _ => ENNReal.ofReal_lt_top)] at h₁
  have he (x : ℝ) : (ENNReal.ofReal (normalDensity (P.mean i) σ x)).toReal =
      normalDensity (P.mean i) σ x := ENNReal.toReal_ofReal (normalDensity_pos _ hv _).le
  simpa only [he, smul_eq_mul] using h₁

theorem completeScoreSquare_integrable {t : ℝ} (ht : P.ValidAt t) :
    Integrable (P.completeScoreSquare t) := by
  unfold completeScoreSquare
  refine integrable_finset_sum _ fun i _ => ?_
  simpa only [component, ← mul_assoc] using (P.density_mul_componentScore_sq_integrable ht i).const_mul
    (P.weight i : ℝ)

theorem integral_completeScoreSquare {t : ℝ} (ht : P.ValidAt t) :
    (∫ x, P.completeScoreSquare t x) = ∑ i, (P.weight i : ℝ)/(P.variance i+t) := by
  unfold completeScoreSquare
  rw [integral_finset_sum _ (fun i _ => by
    simpa only [component, ← mul_assoc] using (P.density_mul_componentScore_sq_integrable ht i).const_mul (P.weight i : ℝ))]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp_rw [component, mul_assoc (P.weight i : ℝ)]
  rw [integral_const_mul]
  simp_rw [componentScore, ← normalDensity_score (P.mean i) (ht i)]
  change (P.weight i : ℝ) * scalarFisher (normalDensity (P.mean i) (P.variance i+t)) = _
  rw [normalDensity_fisher _ (ht i), mul_one_div]

theorem integral_deficit_eq {t : ℝ} (ht : P.ValidAt t) :
    (∫ x, P.posteriorScoreDeficit t x) =
      (∑ i, (P.weight i : ℝ)/(P.variance i+t)) - scalarFisher (P.density t) := by
  simp_rw [P.posteriorScoreDeficit_eq ht]
  rw [integral_sub (P.completeScoreSquare_integrable ht) (P.fisher_integrand_integrable ht),
    P.integral_completeScoreSquare ht, scalarFisher]

theorem fisher_lt_complete_score_of_separated {t : ℝ} (ht : P.ValidAt t)
    (hsep : ∀ x, ∃ i j, P.componentScore t i x ≠ P.componentScore t j x) :
    scalarFisher (P.density t) < ∑ i, (P.weight i : ℝ)/(P.variance i+t) := by
  have hPos (x : ℝ) : 0 < P.posteriorScoreDeficit t x := by
    obtain ⟨i,j,hij⟩ := hsep x
    obtain ⟨k,hk⟩ : ∃ k, P.componentScore t k x ≠ scalarScore (P.density t) x := by
      by_cases hi : P.componentScore t i x = scalarScore (P.density t) x
      · exact ⟨j,fun hj => hij (hi.trans hj.symm)⟩
      · exact ⟨i,hi⟩
    unfold posteriorScoreDeficit
    exact (mul_pos (P.component_pos ht k x) (sq_pos_of_ne_zero (sub_ne_zero.mpr hk))).trans_le
      (Finset.single_le_sum
        (f := fun i => P.component t i x * (P.componentScore t i x - scalarScore (P.density t) x)^2)
        (fun i _ => mul_nonneg (P.component_pos ht i x).le (sq_nonneg _)) (Finset.mem_univ k))
  have hInt : Integrable (P.posteriorScoreDeficit t) :=
    ((P.completeScoreSquare_integrable ht).sub (P.fisher_integrand_integrable ht)).congr
      (.of_forall fun x => (P.posteriorScoreDeficit_eq ht x).symm)
  have hp : 0 < ∫ x, P.posteriorScoreDeficit t x := by
    rw [integral_pos_iff_support_of_nonneg (fun x => (hPos x).le) hInt]
    have hset : Function.support (P.posteriorScoreDeficit t) = univ :=
      Set.eq_univ_of_forall fun x => (hPos x).ne'
    rw [hset, Real.volume_univ]
    simp
  rwa [P.integral_deficit_eq ht, sub_pos] at hp

end RealGaussianMixture

def symmetricTwoGaussianMixture (m s : ℝ) (hs : 0 < s) : RealGaussianMixture (Fin 2) where
  weight := ![1/2, 1/2]
  mean := ![m, -m]
  variance := fun _ => s^2
  weight_pos := by intro i; fin_cases i <;> norm_num
  weight_sum := by norm_num [Fin.sum_univ_two]
  variance_pos := fun _ => sq_pos_of_pos hs

/-- Math Workspace anchor: #h-60a7b51cec2312e4

For the symmetric two-component law, the center moment is s²+m² and the
conditional score has a strictly smaller square norm than the latent
branch score. -/
theorem two_component_fisher_exercise_19_3 (m s : ℝ) (hm : 0 < m) (hs : 0 < s) :
    let P := symmetricTwoGaussianMixture m s hs
    1/(s^2+m^2) ≤ scalarFisher (P.density 0) ∧ scalarFisher (P.density 0) < 1/s^2 := by
  let P := symmetricTwoGaussianMixture m s hs
  have ht := P.validAt_of_nonneg (t := 0) le_rfl
  have hs2 : 0 < s^2 := sq_pos_of_pos hs
  change _ ≤ scalarFisher (P.density 0) ∧ scalarFisher (P.density 0) < _
  constructor
  · have h := P.scalar_fisher_lower_bound ht 0
    rw [P.law_centered_second 0 0] at h
    have hV : (∑ i, (P.weight i : ℝ) *
        (((P.variance i+0).toNNReal : ℝ) + (P.mean i-0)^2)) = s^2+m^2 := by
      norm_num [P, symmetricTwoGaussianMixture, Fin.sum_univ_two, Real.coe_toNNReal _ hs2.le]
      ring
    rwa [hV] at h
  · have h := P.fisher_lt_complete_score_of_separated ht
      (fun x => ⟨0,1,by
        change -(x-m)/(s^2+0) ≠ -(x-(-m))/(s^2+0)
        intro he
        rw [add_zero, div_left_inj' hs2.ne'] at he
        linarith⟩)
    have hV : (∑ i, (P.weight i : ℝ)/(P.variance i+0)) = 1/s^2 := by
      norm_num [P,symmetricTwoGaussianMixture,Fin.sum_univ_two]
      ring
    rwa [hV] at h

end

end MathLibrary.InformationTheory.GaussianHeatFlow
