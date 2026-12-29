import MathLibrary.InformationTheory.GaussianHeatFlow.FisherProjection.Sums.SumDensity
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Group.Prod

/-!
# The conditional score for the sum of two independent real mixtures
-/

open scoped ProbabilityTheory MeasureTheory ENNReal NNReal
open Classical MeasureTheory ProbabilityTheory Set Filter

namespace MathLibrary.InformationTheory.GaussianHeatFlow

noncomputable section

def observedSum (w : ℝ × ℝ) : ℝ := w.1 + w.2

theorem measurable_observedSum : Measurable observedSum := measurable_fst.add measurable_snd

abbrev observedSumSigmaField : MeasurableSpace (ℝ × ℝ) := (inferInstance : MeasurableSpace ℝ).comap observedSum

private def sumShear (w : ℝ × ℝ) : ℝ × ℝ := (w.1, w.2-w.1)

private theorem sumShear_measurePreserving :
    MeasurePreserving sumShear (volume : Measure (ℝ × ℝ)) volume := by
  simpa only [sumShear, sub_eq_add_neg, add_comm, Measure.volume_eq_prod] using measurePreserving_prod_neg_add
    (volume : Measure ℝ) (volume : Measure ℝ)

namespace RealGaussianMixture

variable {ι κ : Type*} [Fintype ι] [Fintype κ] (P : RealGaussianMixture ι) (Q : RealGaussianMixture κ)

def independentPairLaw : Measure (ℝ × ℝ) := (P.law 0).prod (Q.law 0)

instance independentPairLaw_probability : IsProbabilityMeasure (P.independentPairLaw Q) := by
  unfold independentPairLaw
  infer_instance

theorem independentPairLaw_withDensity :
    P.independentPairLaw Q = (volume : Measure (ℝ × ℝ)).withDensity
      (fun w : ℝ × ℝ => ENNReal.ofReal (P.density 0 w.1 * Q.density 0 w.2)) := by
  have hp := P.validAt_of_nonneg (t := 0) le_rfl
  have hq := Q.validAt_of_nonneg (t := 0) le_rfl
  have hf : Measurable (fun x => ENNReal.ofReal (P.density 0 x)) :=
    ENNReal.measurable_ofReal.comp (P.continuous_density 0).measurable
  have hg : Measurable (fun x => ENNReal.ofReal (Q.density 0 x)) :=
    ENNReal.measurable_ofReal.comp (Q.continuous_density 0).measurable
  rw [independentPairLaw, P.law_withDensity hp, Q.law_withDensity hq,
    prod_withDensity hf hg, Measure.volume_eq_prod ℝ ℝ]
  congr 1
  funext x
  exact (ENNReal.ofReal_mul (P.density_pos hp x.1).le).symm

theorem observedSumLaw_withDensity :
    (P.independentPairLaw Q).map observedSum =
      (volume : Measure ℝ).withDensity (fun z => ENNReal.ofReal (P.sumDensity Q z)) :=
  P.sumLaw_withDensity Q

private theorem shiftedDensityDerivative_integrable :
    Integrable (fun w : ℝ × ℝ => P.density 0 w.1 * Q.derivative 0 (w.2-w.1)) := by
  have hf := (P.density_and_derivatives_integrable (P.validAt_of_nonneg le_rfl)).1
  have hg := (Q.density_and_derivatives_integrable (Q.validAt_of_nonneg le_rfl)).2.1
  have hInt : Integrable (fun w : ℝ × ℝ => P.density 0 w.1 * Q.derivative 0 w.2)
      (volume : Measure (ℝ × ℝ)) := hf.mul_prod hg
  rw [← sumShear_measurePreserving.map_eq] at hInt
  exact hInt.comp_measurable sumShear_measurePreserving.measurable

theorem sumDensityDerivative_integrable : Integrable (P.sumDensityDerivative Q) :=
  (P.shiftedDensityDerivative_integrable Q).integral_prod_right

theorem observedSumScore_integrable :
    Integrable (scalarScore (P.sumDensity Q)) ((P.independentPairLaw Q).map observedSum) := by
  have hm : Measurable (fun z => ENNReal.ofReal (P.sumDensity Q z)) :=
    ENNReal.measurable_ofReal.comp (P.continuous_sumDensity Q).measurable
  rw [P.observedSumLaw_withDensity Q,
    integrable_withDensity_iff_integrable_smul' hm (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine (P.sumDensityDerivative_integrable Q).congr (.of_forall fun z => ?_)
  change P.sumDensityDerivative Q z = (ENNReal.ofReal (P.sumDensity Q z)).toReal *
    scalarScore (P.sumDensity Q) z
  rw [ENNReal.toReal_ofReal (P.sumDensity_pos Q z).le, P.sumDensity_score Q,
    mul_div_cancel₀ _ (P.sumDensity_pos Q z).ne']

theorem integral_sum_score_on_preimage {s : Set ℝ} (hs : MeasurableSet s) :
    (∫ w in observedSum ⁻¹' s, scalarScore (P.sumDensity Q) (observedSum w) ∂P.independentPairLaw Q) =
      ∫ z in s, P.sumDensityDerivative Q z := by
  have hM : AEStronglyMeasurable (scalarScore (P.sumDensity Q)) ((P.independentPairLaw Q).map observedSum) :=
    (P.measurable_sumDensityScore Q).aestronglyMeasurable
  have hmap := setIntegral_map hs hM measurable_observedSum.aemeasurable
  rw [← hmap, P.observedSumLaw_withDensity Q]
  have hD : Measurable (fun z => ENNReal.ofReal (P.sumDensity Q z)) :=
    ENNReal.measurable_ofReal.comp (P.continuous_sumDensity Q).measurable
  rw [setIntegral_withDensity_eq_setIntegral_toReal_smul hD (.of_forall fun _ => ENNReal.ofReal_lt_top) _ hs]
  apply setIntegral_congr_fun hs
  intro z _
  change (ENNReal.ofReal (P.sumDensity Q z)).toReal * scalarScore (P.sumDensity Q) z =
    P.sumDensityDerivative Q z
  rw [ENNReal.toReal_ofReal (P.sumDensity_pos Q z).le, P.sumDensity_score Q,
    mul_div_cancel₀ _ (P.sumDensity_pos Q z).ne']

set_option maxHeartbeats 2400000 in
theorem integral_right_score_on_sum_preimage {s : Set ℝ} (hs : MeasurableSet s) :
    (∫ w in observedSum ⁻¹' s, scalarScore (Q.density 0) w.2 ∂P.independentPairLaw Q) =
      ∫ z in s, P.sumDensityDerivative Q z := by
  let A := observedSum ⁻¹' s
  have hA : MeasurableSet A := measurable_observedSum hs
  have hp := P.validAt_of_nonneg (t := 0) le_rfl
  have hq := Q.validAt_of_nonneg (t := 0) le_rfl
  let F (w : ℝ × ℝ) := A.indicator (fun v => P.density 0 v.1 * Q.derivative 0 v.2) w
  let G (w : ℝ × ℝ) := (Prod.snd ⁻¹' s).indicator
    (fun v => P.density 0 v.1 * Q.derivative 0 (v.2-v.1)) w
  have hG : Integrable G (volume : Measure (ℝ × ℝ)) :=
    (P.shiftedDensityDerivative_integrable Q).indicator (measurable_snd hs)
  have hMeas : Measurable (fun w : ℝ × ℝ => ENNReal.ofReal (P.density 0 w.1 * Q.density 0 w.2)) :=
    ENNReal.measurable_ofReal.comp
      (((P.continuous_density 0).measurable.comp measurable_fst).mul
        ((Q.continuous_density 0).measurable.comp measurable_snd))
  have hDensity : (∫ w in A, scalarScore (Q.density 0) w.2 ∂P.independentPairLaw Q) = ∫ w, F w := by
    rw [← integral_indicator hA, P.independentPairLaw_withDensity Q,
      integral_withDensity_eq_integral_toReal_smul hMeas (.of_forall fun _ => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (.of_forall fun w => ?_)
    change (ENNReal.ofReal (P.density 0 w.1 * Q.density 0 w.2)).toReal *
      A.indicator (fun z : ℝ × ℝ => scalarScore (Q.density 0) z.2) w = F w
    rw [ENNReal.toReal_ofReal (mul_pos (P.density_pos hp w.1) (Q.density_pos hq w.2)).le]
    by_cases hw : w ∈ A
    · rw [Set.indicator_of_mem hw]
      change _ = A.indicator _ w
      rw [Set.indicator_of_mem hw, Q.score_eq_derivative_div_density hq]
      field_simp [(Q.density_pos hq w.2).ne']
    · rw [Set.indicator_of_notMem hw, mul_zero]
      change _ = A.indicator _ w
      rw [Set.indicator_of_notMem hw]
  have hF : Integrable F (volume : Measure (ℝ × ℝ)) := by
    have h₁ := (P.density_and_derivatives_integrable hp).1
    have h₂ := (Q.density_and_derivatives_integrable hq).2.1
    exact (h₁.mul_prod h₂).indicator hA
  have hShear : (∫ w, F w) = ∫ w, G w := by
    have hm : AEStronglyMeasurable F ((volume : Measure (ℝ × ℝ)).map sumShear) := by
      rw [sumShear_measurePreserving.map_eq]
      exact hF.aestronglyMeasurable
    have h := integral_map sumShear_measurePreserving.measurable.aemeasurable hm
    rw [sumShear_measurePreserving.map_eq] at h
    refine h.trans (integral_congr_ae (.of_forall fun w => ?_))
    have hh : sumShear w ∈ A ↔ w.2 ∈ s := by
      change w.1 + (w.2-w.1) ∈ s ↔ w.2 ∈ s
      rw [add_sub_cancel]
    by_cases hw : w.2 ∈ s
    · change A.indicator _ (sumShear w) = (Prod.snd ⁻¹' s).indicator _ w
      rw [Set.indicator_of_mem (hh.mpr hw), Set.indicator_of_mem (show w ∈ Prod.snd ⁻¹' s from hw)]
      rfl
    · change A.indicator _ (sumShear w) = (Prod.snd ⁻¹' s).indicator _ w
      rw [Set.indicator_of_notMem (fun h => hw (hh.mp h)),
        Set.indicator_of_notMem (show w ∉ Prod.snd ⁻¹' s from hw)]
  rw [hDensity, hShear, Measure.volume_eq_prod ℝ ℝ, integral_prod_symm G hG, ← integral_indicator hs]
  refine integral_congr_ae (.of_forall fun z => ?_)
  by_cases hz : z ∈ s
  · rw [Set.indicator_of_mem hz]
    change (∫ x, G (x,z)) = P.sumDensityDerivative Q z
    unfold sumDensityDerivative
    exact integral_congr_ae (.of_forall fun x => Set.indicator_of_mem
      (show (x,z) ∈ Prod.snd ⁻¹' s from hz) _)
  · rw [Set.indicator_of_notMem hz]
    have hzero (x : ℝ) : G (x,z) = 0 :=
      Set.indicator_of_notMem (show (x,z) ∉ Prod.snd ⁻¹' s from hz) _
    simp_rw [hzero, integral_zero]

/-- The score of the second variable projects onto the score of the actual
sum law under the sigma-field generated by its observation. -/
theorem conditional_right_score :
    (P.independentPairLaw Q)[fun w => scalarScore (Q.density 0) w.2 | observedSumSigmaField] =ᵐ[P.independentPairLaw Q]
      fun w => scalarScore (P.sumDensity Q) (observedSum w) := by
  have hm : observedSumSigmaField ≤ (inferInstance : MeasurableSpace (ℝ × ℝ)) :=
    measurable_observedSum.comap_le
  have hq := Q.validAt_of_nonneg (t := 0) le_rfl
  have hRight : Integrable (fun w => scalarScore (Q.density 0) w.2) (P.independentPairLaw Q) :=
    ((Q.score_memLp hq).integrable (by norm_num)).comp_snd (P.law 0)
  have hSum : Integrable (fun w => scalarScore (P.sumDensity Q) (observedSum w))
      (P.independentPairLaw Q) :=
    (integrable_map_measure (P.measurable_sumDensityScore Q).aestronglyMeasurable
      measurable_observedSum.aemeasurable).mp (P.observedSumScore_integrable Q)
  refine (ae_eq_condExp_of_forall_setIntegral_eq hm hRight
    (fun _ _ _ => hSum.integrableOn) (fun x hx _ => ?_) ?_).symm
  · obtain ⟨s,hs,rfl⟩ := MeasurableSpace.measurableSet_comap.mp hx
    rw [P.integral_sum_score_on_preimage Q hs, P.integral_right_score_on_sum_preimage Q hs]
  · have hObs : Measurable[observedSumSigmaField] observedSum := Measurable.of_comap_le le_rfl
    exact ((P.measurable_sumDensityScore Q).comp hObs).stronglyMeasurable.aestronglyMeasurable

theorem conditional_left_score :
    (P.independentPairLaw Q)[fun w => scalarScore (P.density 0) w.1 | observedSumSigmaField] =ᵐ[P.independentPairLaw Q]
      fun w => scalarScore (P.sumDensity Q) (observedSum w) := by
  have hm : observedSumSigmaField ≤ (inferInstance : MeasurableSpace (ℝ × ℝ)) :=
    measurable_observedSum.comap_le
  have hp := P.validAt_of_nonneg (t := 0) le_rfl
  have hLeft : Integrable (fun w => scalarScore (P.density 0) w.1) (P.independentPairLaw Q) :=
    ((P.score_memLp hp).integrable (by norm_num)).comp_fst (Q.law 0)
  have hSum : Integrable (fun w => scalarScore (P.sumDensity Q) (observedSum w))
      (P.independentPairLaw Q) :=
    (integrable_map_measure (P.measurable_sumDensityScore Q).aestronglyMeasurable
      measurable_observedSum.aemeasurable).mp (P.observedSumScore_integrable Q)
  refine (ae_eq_condExp_of_forall_setIntegral_eq hm hLeft
    (fun _ _ _ => hSum.integrableOn) (fun x hx _ => ?_) ?_).symm
  · obtain ⟨s,hs,rfl⟩ := MeasurableSpace.measurableSet_comap.mp hx
    let A := observedSum ⁻¹' s
    have hA : MeasurableSet A := measurable_observedSum hs
    have he (g : ℝ × ℝ → ℝ) (hg : Measurable g) :
        (∫ w in A, g w ∂Q.independentPairLaw P) =
          ∫ w in A, g w.swap ∂P.independentPairLaw Q := by
      have hm : AEStronglyMeasurable g ((P.independentPairLaw Q).map Prod.swap) := hg.aestronglyMeasurable
      have hM := setIntegral_map hA hm measurable_swap.aemeasurable
      have hw : Prod.swap ⁻¹' A = A := by
        ext w
        simp only [A, Set.mem_preimage, observedSum, Prod.fst_swap, Prod.snd_swap, add_comm]
      rw [hw] at hM
      have hh : (P.independentPairLaw Q).map Prod.swap = Q.independentPairLaw P :=
        Measure.prod_swap
      exact hh ▸ hM
    have hscore : P.sumDensity Q = Q.sumDensity P := P.sumDensity_comm Q
    rw [hscore]
    change (∫ w in A, scalarScore (Q.sumDensity P) (observedSum w) ∂P.independentPairLaw Q) =
      ∫ w in A, scalarScore (P.density 0) w.1 ∂P.independentPairLaw Q
    calc
      _ = ∫ w in A, scalarScore (Q.sumDensity P) (observedSum w) ∂Q.independentPairLaw P := by
        rw [he (fun w => scalarScore (Q.sumDensity P) (observedSum w))
          ((Q.measurable_sumDensityScore P).comp measurable_observedSum)]
        apply setIntegral_congr_fun hA
        intro w _
        change scalarScore (Q.sumDensity P) (observedSum w) =
          scalarScore (Q.sumDensity P) (observedSum w.swap)
        rw [show observedSum w.swap = observedSum w by simp [observedSum, add_comm]]
      _ = ∫ z in s, Q.sumDensityDerivative P z := Q.integral_sum_score_on_preimage P hs
      _ = ∫ w in A, scalarScore (P.density 0) w.2 ∂Q.independentPairLaw P :=
        (Q.integral_right_score_on_sum_preimage P hs).symm
      _ = _ := he _ ((P.measurable_score hp).comp measurable_snd)
  · have hObs : Measurable[observedSumSigmaField] observedSum := Measurable.of_comap_le le_rfl
    exact ((P.measurable_sumDensityScore Q).comp hObs).stronglyMeasurable.aestronglyMeasurable

end RealGaussianMixture

end

end MathLibrary.InformationTheory.GaussianHeatFlow
