import MathLibrary.InformationTheory.RateDistortion.ScalarGaussian.CoordinateChanges.Transformations
import Mathlib.InformationTheory.KullbackLeibler.ChainRule
import Mathlib.Probability.Kernel.Disintegration.StandardBorel

/-!
# Relative entropy under projections, graphs and independent products
-/

open scoped ENNReal MeasureTheory
open Classical MeasureTheory InformationTheory ProbabilityTheory Set Filter

namespace MathLibrary.InformationTheory.RateDistortion.VectorGaussian

open ScalarGaussian

noncomputable section

theorem klDiv_map_embedding {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (P Q : Measure α) [IsFiniteMeasure P] [IsFiniteMeasure Q]
    {f : α → β} (hf : MeasurableEmbedding f) :
    klDiv (P.map f) (Q.map f) = klDiv P Q := by
  letI : IsFiniteMeasure (P.map f) := P.isFiniteMeasure_map f
  letI : IsFiniteMeasure (Q.map f) := Q.isFiniteMeasure_map f
  have hac : P.map f ≪ Q.map f ↔ P ≪ Q := by
    refine ⟨?_,hf.absolutelyContinuous_map⟩
    intro h s hs
    have hs' : Q.map f (f '' s) = 0 := by
      rw [hf.map_apply, hf.injective.preimage_image]
      exact hs
    have h' := h hs'
    rw [hf.map_apply, hf.injective.preimage_image] at h'
    exact h'
  by_cases h : P ≪ Q
  · rw [klDiv_eq_lintegral_klFun_of_ac (hac.mpr h), klDiv_eq_lintegral_klFun_of_ac h, hf.lintegral_map]
    refine lintegral_congr_ae ?_
    filter_upwards [hf.rnDeriv_map P Q] with x hx
    rw [hx]
  · rw [klDiv_of_not_ac (fun h' => h (hac.mp h')), klDiv_of_not_ac h]

theorem klDiv_fst_le {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [StandardBorelSpace β] [Nonempty β] (P Q : Measure (α × β))
    [IsFiniteMeasure P] [IsFiniteMeasure Q] : klDiv P.fst Q.fst ≤ klDiv P Q := by
  have h := klDiv_compProd_eq_add P.fst Q.fst P.condKernel Q.condKernel
  rw [show P.fst ⊗ₘ P.condKernel = P from Measure.IsCondKernel.disintegrate,
    show Q.fst ⊗ₘ Q.condKernel = Q from Measure.IsCondKernel.disintegrate] at h
  rw [h]
  exact le_self_add

theorem klDiv_map_le {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [StandardBorelSpace α] [Nonempty α] [MeasurableEq β]
    (P Q : Measure α) [IsFiniteMeasure P] [IsFiniteMeasure Q] {f : α → β} (hf : Measurable f) :
    klDiv (P.map f) (Q.map f) ≤ klDiv P Q := by
  let g : α → β × α := fun x => (f x,x)
  have hg : Measurable g := hf.prodMk measurable_id
  have hr : range g = {w | w.1 = f w.2} := by
    ext w
    constructor
    · rintro ⟨x,rfl⟩
      rfl
    · intro hw
      exact ⟨w.2, Prod.ext hw.symm rfl⟩
  have he := MeasurableEmbedding.of_measurable_inverse hg
    (hr ▸ (measurableSet_eq_fun measurable_fst (hf.comp measurable_snd) :
      MeasurableSet {w : β × α | w.1 = f w.2})) measurable_snd (fun _ => rfl)
  letI : IsFiniteMeasure (P.map g) := P.isFiniteMeasure_map g
  letI : IsFiniteMeasure (Q.map g) := Q.isFiniteMeasure_map g
  have hP : (P.map g).fst = P.map f := by
    change (P.map g).map Prod.fst = P.map f
    rw [Measure.map_map measurable_fst hg]
    rfl
  have hQ : (Q.map g).fst = Q.map f := by
    change (Q.map g).map Prod.fst = Q.map f
    rw [Measure.map_map measurable_fst hg]
    rfl
  have h := klDiv_fst_le (P.map g) (Q.map g)
  rwa [hP,hQ,klDiv_map_embedding P Q he] at h

theorem klDiv_against_product {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [StandardBorelSpace β] [Nonempty β]
    (P : Measure (α × β)) (A : Measure α) (B : Measure β)
    [IsFiniteMeasure P] [IsFiniteMeasure A] [IsProbabilityMeasure B] :
    klDiv P (A.prod B) = klDiv P.fst A + klDiv P (P.fst.prod B) := by
  have h := klDiv_compProd_eq_add P.fst A P.condKernel (Kernel.const α B)
  simpa only [Measure.IsCondKernel.disintegrate, Measure.compProd_const] using h

theorem klDiv_product_left_fixed {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (P : Measure α) (Q R : Measure β)
    [IsProbabilityMeasure P] [IsFiniteMeasure Q] [IsFiniteMeasure R] :
    klDiv (P.prod Q) (P.prod R) = klDiv Q R := by
  rw [← klDiv_map_measurableEquiv (P.prod Q) (P.prod R)
    (MeasurableEquiv.prodComm : α × β ≃ᵐ β × α)]
  change klDiv ((P.prod Q).map Prod.swap) ((P.prod R).map Prod.swap) = _
  rw [Measure.prod_swap,Measure.prod_swap, ← Measure.compProd_const, ← Measure.compProd_const,
    klDiv_compProd_left]

theorem klDiv_product {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (P Q : Measure α) (A B : Measure β)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] [IsProbabilityMeasure A] [IsProbabilityMeasure B] :
    klDiv (P.prod A) (Q.prod B) = klDiv P Q + klDiv A B := by
  rw [← Measure.compProd_const, ← Measure.compProd_const, klDiv_compProd_eq_add,
    Measure.compProd_const, Measure.compProd_const, klDiv_product_left_fixed]

def jointInformation {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure (α × β)) : ℝ≥0∞ :=
  klDiv μ (μ.fst.prod μ.snd)

theorem jointInformation_coordinate_map {α β γ δ : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSpace δ]
    (μ : Measure (α × β)) [IsProbabilityMeasure μ] (e : α ≃ᵐ γ) (f : β ≃ᵐ δ) :
    jointInformation (μ.map (e.prodCongr f)) = jointInformation μ := by
  have hF : (μ.map (e.prodCongr f)).fst = μ.fst.map e := by
    change (μ.map (e.prodCongr f)).map Prod.fst = (μ.map Prod.fst).map e
    rw [Measure.map_map measurable_fst (e.prodCongr f).measurable, Measure.map_map e.measurable measurable_fst]
    rfl
  have hS : (μ.map (e.prodCongr f)).snd = μ.snd.map f := by
    change (μ.map (e.prodCongr f)).map Prod.snd = (μ.map Prod.snd).map f
    rw [Measure.map_map measurable_snd (e.prodCongr f).measurable, Measure.map_map f.measurable measurable_snd]
    rfl
  rw [jointInformation, hF, hS, Measure.map_prod_map _ _ e.measurable f.measurable]
  exact klDiv_map_measurableEquiv μ (μ.fst.prod μ.snd) (e.prodCongr f)

end

end MathLibrary.InformationTheory.RateDistortion.VectorGaussian
