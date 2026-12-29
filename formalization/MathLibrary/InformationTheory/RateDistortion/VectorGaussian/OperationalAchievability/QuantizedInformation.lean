import MathLibrary.InformationTheory.RateDistortion.VectorGaussian.JointInformation.DataProcessing
import MathLibrary.InformationTheory.BlockCoding.RandomCoding.Achievability

/-!
# Translating between a finite quantized joint law and the finite coding theorem
-/

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory

namespace MathLibrary.InformationTheory.RateDistortion.VectorGaussian

noncomputable section

private theorem pmf_klDiv_from_bits {α : Type*} [Fintype α] [m : MeasurableSpace α]
    [MeasurableSingletonClass α] (p q : PMF α) :
    (InformationTheory.klDiv p.toMeasure q.toMeasure).toReal =
      (klDivergence p q).toReal * Real.log 2 := by
  have h : m = ⊤ := by
    ext s
    exact ⟨fun _ => trivial, fun _ => (Set.to_countable s).measurableSet⟩
  subst m
  unfold klDivergence
  rw [ENNReal.toReal_div,ENNReal.toReal_ofReal (Real.log_nonneg (by norm_num)),
    div_mul_cancel₀ _ (Real.log_pos (by norm_num)).ne']

private theorem productLaw_toMeasure {α β : Type*} [Fintype α] [Fintype β]
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSingletonClass α] [MeasurableSingletonClass β]
    (p : PMF α) (q : PMF β) :
    (productLaw p q).toMeasure = p.toMeasure.prod q.toMeasure := by
  apply Measure.ext_of_singleton
  intro ab
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    ← Set.singleton_prod_singleton,Measure.prod_prod]
  simp [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]

theorem finiteJointInformation_toReal {α β : Type*} [Fintype α] [Fintype β]
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSingletonClass α] [MeasurableSingletonClass β]
    (J : PMF (α × β)) :
    (jointInformation J.toMeasure).toReal = mutualInformation J * Real.log 2 := by
  unfold jointInformation
  change (InformationTheory.klDiv J.toMeasure
    ((J.toMeasure.map Prod.fst).prod (J.toMeasure.map Prod.snd))).toReal = _
  rw [PMF.toMeasure_map _ J measurable_fst,PMF.toMeasure_map _ J measurable_snd,
    ← productLaw_toMeasure, pmf_klDiv_from_bits]
  rfl

theorem jointInformation_map_functions_le {α β γ δ : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSpace δ]
    [StandardBorelSpace (α × β)] [Nonempty (α × β)] [MeasurableEq (γ × δ)] (J : Measure (α × β)) [IsProbabilityMeasure J]
    {f : α → γ} {g : β → δ} (hf : Measurable f) (hg : Measurable g) :
    jointInformation (J.map (Prod.map f g)) ≤ jointInformation J := by
  have hs : (J.map (Prod.map f g)).fst = J.fst.map f := by
    change (J.map (Prod.map f g)).map Prod.fst = (J.map Prod.fst).map f
    rw [Measure.map_map measurable_fst (hf.prodMap hg),Measure.map_map hf measurable_fst]
    rfl
  have ht : (J.map (Prod.map f g)).snd = J.snd.map g := by
    change (J.map (Prod.map f g)).map Prod.snd = (J.map Prod.snd).map g
    rw [Measure.map_map measurable_snd (hf.prodMap hg),Measure.map_map hg measurable_snd]
    rfl
  rw [jointInformation,hs,ht,Measure.map_prod_map _ _ hf hg]
  exact klDiv_map_le J (J.fst.prod J.snd) (hf.prodMap hg)

theorem quantizedPMF_information_le {α β γ δ : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [StandardBorelSpace (α × β)] [Nonempty (α × β)]
    [Fintype γ] [Fintype δ]
    [MeasurableSpace γ] [MeasurableSpace δ] [MeasurableSingletonClass γ] [MeasurableSingletonClass δ]
    (J : Measure (α × β)) [IsProbabilityMeasure J] (hJ : jointInformation J ≠ ⊤)
    {f : α → γ} {g : β → δ} (hf : Measurable f) (hg : Measurable g) :
    let Q := J.map (Prod.map f g)
    letI := J.isProbabilityMeasure_map (hf.prodMap hg).aemeasurable
    mutualInformation Q.toPMF * Real.log 2 ≤ (jointInformation J).toReal := by
  dsimp only
  rw [← finiteJointInformation_toReal,Measure.toPMF_toMeasure]
  exact ENNReal.toReal_mono hJ (jointInformation_map_functions_le J hf hg)

end

end MathLibrary.InformationTheory.RateDistortion.VectorGaussian
