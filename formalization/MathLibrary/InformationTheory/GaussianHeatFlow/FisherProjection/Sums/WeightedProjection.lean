import MathLibrary.InformationTheory.GaussianHeatFlow.FisherProjection.Sums.FisherConvolution

/-!
# Pulling the conditional sum score back through the actual gain map
-/

open scoped ProbabilityTheory MeasureTheory
open Classical MeasureTheory ProbabilityTheory Set Filter

namespace MathLibrary.InformationTheory.GaussianHeatFlow

noncomputable section

def coordinateScale (a b : ℝ) (w : ℝ × ℝ) : ℝ × ℝ := (a*w.1,b*w.2)

def weightedObservation (a b : ℝ) (w : ℝ × ℝ) : ℝ := a*w.1+b*w.2

abbrev weightedObservationSigmaField (a b : ℝ) : MeasurableSpace (ℝ × ℝ) :=
  (inferInstance : MeasurableSpace ℝ).comap (weightedObservation a b)

private theorem measurable_coordinateScale (a b : ℝ) : Measurable (coordinateScale a b) :=
  (measurable_const.mul measurable_fst).prodMk (measurable_const.mul measurable_snd)

private theorem measurable_weightedObservation (a b : ℝ) : Measurable (weightedObservation a b) :=
  (measurable_const.mul measurable_fst).add (measurable_const.mul measurable_snd)

private theorem transport_sum_condition {μ ν : Measure (ℝ × ℝ)}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {T : (ℝ × ℝ) → (ℝ × ℝ)} (hT : Measurable T)
    (hMap : μ.map T = ν) {f : (ℝ × ℝ) → ℝ} {g : ℝ → ℝ}
    (hf : Integrable f ν) (hg : Measurable g)
    (hProj : ν[f | observedSumSigmaField] =ᵐ[ν] g ∘ observedSum) :
    μ[f ∘ T | (inferInstance : MeasurableSpace ℝ).comap (observedSum ∘ T)] =ᵐ[μ]
      g ∘ (observedSum ∘ T) := by
  have hObs : Measurable (observedSum ∘ T) := measurable_observedSum.comp hT
  have ht : Integrable f (μ.map T) := hMap.symm ▸ hf
  have hFun : Integrable (f ∘ T) μ := ht.comp_measurable hT
  have hObsInt : Integrable (g ∘ observedSum) ν := integrable_condExp.congr hProj
  have hInt : Integrable (g ∘ (observedSum ∘ T)) μ := by
    have ht' : Integrable (g ∘ observedSum) (μ.map T) := hMap.symm ▸ hObsInt
    exact ht'.comp_measurable hT
  refine (ae_eq_condExp_of_forall_setIntegral_eq hObs.comap_le hFun
    (fun _ _ _ => hInt.integrableOn) (fun A hA _ => ?_) ?_).symm
  · obtain ⟨s,hs,rfl⟩ := MeasurableSpace.measurableSet_comap.mp hA
    have hs' := measurable_observedSum hs
    have hg' : AEStronglyMeasurable (g ∘ observedSum) (μ.map T) :=
      (hg.comp measurable_observedSum).aestronglyMeasurable
    have hLeft := setIntegral_map (g := T) hs' hg' hT.aemeasurable
    have hRight := setIntegral_map (g := T) hs' ht.aestronglyMeasurable hT.aemeasurable
    rw [hMap] at hLeft hRight
    have hEq : (∫ w in observedSum ⁻¹' s, (g ∘ observedSum) w ∂ν) =
        ∫ w in observedSum ⁻¹' s, f w ∂ν :=
      (integral_congr_ae (ae_restrict_of_ae hProj.symm)).trans
        (setIntegral_condExp measurable_observedSum.comap_le hf (MeasurableSpace.measurableSet_comap.mpr ⟨s,hs,rfl⟩))
    exact hLeft.symm.trans (hEq.trans hRight)
  · have h : Measurable[(inferInstance : MeasurableSpace ℝ).comap (observedSum ∘ T)]
        (observedSum ∘ T) := Measurable.of_comap_le le_rfl
    exact (hg.comp h).stronglyMeasurable.aestronglyMeasurable

namespace RealGaussianMixture

variable {ι κ : Type*} [Fintype ι] [Fintype κ] (P : RealGaussianMixture ι) (Q : RealGaussianMixture κ)

theorem independentPairLaw_scaled (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    (P.independentPairLaw Q).map (coordinateScale a b) =
      (P.scaled a ha).independentPairLaw (Q.scaled b hb) := by
  have hA : Measurable (fun x : ℝ => a*x) := measurable_const.mul measurable_id
  have hB : Measurable (fun x : ℝ => b*x) := measurable_const.mul measurable_id
  unfold independentPairLaw
  rw [P.scaled_law a ha, Q.scaled_law b hb, Measure.map_prod_map _ _ hA hB]
  rfl

/-- Math Workspace anchor: #h-ebc4720b7a632e9f

Both component scores project onto the score of the actual weighted sum
law, with their respective channel gains, for arbitrary real mixtures. -/
theorem scalar_weighted_score_projection (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    let μ := P.independentPairLaw Q
    let m := weightedObservationSigmaField a b
    let S := scalarScore (P.weightedSumDensity Q a b ha hb)
    (μ[fun w => scalarScore (P.density 0) w.1 | m] =ᵐ[μ] fun w => a*S (weightedObservation a b w)) ∧
    (μ[fun w => scalarScore (Q.density 0) w.2 | m] =ᵐ[μ] fun w => b*S (weightedObservation a b w)) := by
  let R := P.scaled a ha
  let S := Q.scaled b hb
  let μ := P.independentPairLaw Q
  let ν := R.independentPairLaw S
  let T := coordinateScale a b
  let f (w : ℝ × ℝ) := scalarScore (R.density 0) w.1
  let g (w : ℝ × ℝ) := scalarScore (S.density 0) w.2
  let ρ := scalarScore (R.sumDensity S)
  have hF : Integrable f ν :=
    ((R.score_memLp (R.validAt_of_nonneg le_rfl)).integrable (by norm_num)).comp_fst (S.law 0)
  have hG : Integrable g ν :=
    ((S.score_memLp (S.validAt_of_nonneg le_rfl)).integrable (by norm_num)).comp_snd (R.law 0)
  have hT : Measurable T := measurable_coordinateScale a b
  have hMap : μ.map T = ν := P.independentPairLaw_scaled Q a b ha hb
  have hρ : Measurable ρ := R.measurable_sumDensityScore S
  have pLeft : ν[f | observedSumSigmaField] =ᵐ[ν] ρ ∘ observedSum := R.conditional_left_score S
  have pRight : ν[g | observedSumSigmaField] =ᵐ[ν] ρ ∘ observedSum := R.conditional_right_score S
  have hLeft := transport_sum_condition hT hMap hF hρ pLeft
  have hRight := transport_sum_condition hT hMap hG hρ pRight
  have hX : (fun w : ℝ × ℝ => scalarScore (P.density 0) w.1) = a • (f ∘ T) := by
    funext w
    change scalarScore (P.density 0) w.1 = a * scalarScore (R.density 0) (a*w.1)
    rw [P.scaled_score a ha, mul_div_cancel₀ _ ha.ne']
  have hY : (fun w : ℝ × ℝ => scalarScore (Q.density 0) w.2) = b • (g ∘ T) := by
    funext w
    change scalarScore (Q.density 0) w.2 = b * scalarScore (S.density 0) (b*w.2)
    rw [Q.scaled_score b hb, mul_div_cancel₀ _ hb.ne']
  dsimp only
  rw [hX,hY]
  constructor
  · have hs := condExp_smul (μ := μ) a (f ∘ T) (weightedObservationSigmaField a b)
    filter_upwards [hs,hLeft] with w h₁ h₂
    change (μ[a • f ∘ T | weightedObservationSigmaField a b] w) = a * ρ (weightedObservation a b w)
    rw [h₁]
    change a * (μ[f ∘ T | weightedObservationSigmaField a b] w) = _
    exact congrArg (a * ·) h₂
  · have hs := condExp_smul (μ := μ) b (g ∘ T) (weightedObservationSigmaField a b)
    filter_upwards [hs,hRight] with w h₁ h₂
    change (μ[b • g ∘ T | weightedObservationSigmaField a b] w) = b * ρ (weightedObservation a b w)
    rw [h₁]
    change b * (μ[g ∘ T | weightedObservationSigmaField a b] w) = _
    exact congrArg (b * ·) h₂

end RealGaussianMixture

end

end MathLibrary.InformationTheory.GaussianHeatFlow
