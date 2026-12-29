import MathLibrary.InformationTheory.RateDistortion.VectorGaussian.JointInformation.DataProcessing
import Mathlib.Probability.Distributions.Uniform

/-!
# Information in a finite deterministic reconstruction of a general source
-/

open scoped ENNReal
open Classical Filter MeasureTheory InformationTheory ProbabilityTheory Set
open MathLibrary.InformationTheory.RateDistortion.ScalarGaussian

namespace MathLibrary.InformationTheory.RateDistortion.VectorGaussian

noncomputable section

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

abbrev reconstructionLaw (P : Measure α) (f : α → β) : Measure (α × β) :=
  P.map (fun x => (x,f x))

theorem reconstructionLaw_fst (P : Measure α) {f : α → β} (hf : Measurable f) :
    (reconstructionLaw P f).fst = P := by
  change (reconstructionLaw P f).map Prod.fst = _
  have h : Measurable (fun x => (x,f x)) := measurable_id.prodMk hf
  rw [reconstructionLaw,Measure.map_map measurable_fst h]
  exact Measure.map_id

theorem reconstructionLaw_snd (P : Measure α) {f : α → β} (hf : Measurable f) :
    (reconstructionLaw P f).snd = P.map f := by
  change (reconstructionLaw P f).map Prod.snd = _
  have h : Measurable (fun x => (x,f x)) := measurable_id.prodMk hf
  rw [reconstructionLaw,Measure.map_map measurable_snd h]
  rfl

private def codeGraph {M : ℕ} (f : α → Fin M) : Set (α × Fin M) := {w | w.2 = f w.1}

private theorem measurableSet_codeGraph {M : ℕ} {f : α → Fin M} (hf : Measurable f) :
    MeasurableSet (codeGraph f) :=
  measurableSet_eq_fun measurable_snd (hf.comp measurable_fst)

private def uniformMessages (M : ℕ) [NeZero M] : Measure (Fin M) :=
  (PMF.uniformOfFintype (Fin M)).toMeasure

private instance uniformMessages_probability (M : ℕ) [NeZero M] :
    IsProbabilityMeasure (uniformMessages M) := by
  unfold uniformMessages
  infer_instance

private theorem uniformMessages_singleton {M : ℕ} [NeZero M] (i : Fin M) :
    uniformMessages M {i} = (M:ℝ≥0∞)⁻¹ := by
  rw [uniformMessages,PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),PMF.uniformOfFintype_apply]
  simp

private theorem reconstructionLaw_graph_density (P : Measure α) [IsProbabilityMeasure P]
    {M : ℕ} [NeZero M] {f : α → Fin M} (hf : Measurable f) :
    reconstructionLaw P f = (P.prod (uniformMessages M)).withDensity
      ((codeGraph f).indicator (fun _ => (M:ℝ≥0∞))) := by
  let F : α → α × Fin M := fun x => (x,f x)
  have hF : Measurable F := measurable_id.prodMk hf
  have hG := measurableSet_codeGraph hf
  ext s hs
  change P.map F s = _
  rw [Measure.map_apply hF hs,withDensity_indicator hG,withDensity_const,
    Measure.smul_apply,smul_eq_mul,Measure.restrict_apply hs,Measure.prod_apply (hs.inter hG)]
  have hfiber (x : α) : Prod.mk x ⁻¹' (s ∩ codeGraph f) = if F x ∈ s then {f x} else ∅ := by
    ext i
    by_cases h : i = f x
    · subst i
      simp [F,codeGraph]
    · simp [codeGraph,h]
  have hpieces (x : α) : uniformMessages M (Prod.mk x ⁻¹' (s ∩ codeGraph f)) =
      (F ⁻¹' s).indicator (fun _ => (M:ℝ≥0∞)⁻¹) x := by
    rw [hfiber]
    by_cases hx : F x ∈ s <;> simp [hx,uniformMessages_singleton]
  simp_rw [hpieces]
  rw [lintegral_indicator (hF hs),lintegral_const, ← mul_assoc,
    ENNReal.mul_inv_cancel (by exact_mod_cast NeZero.ne M) (ENNReal.natCast_ne_top M),one_mul]
  simp

private theorem finiteMessage_reference_information (P : Measure α) [IsProbabilityMeasure P]
    {M : ℕ} [NeZero M] {f : α → Fin M} (hf : Measurable f) :
    klDiv (reconstructionLaw P f) (P.prod (uniformMessages M)) =
      ENNReal.ofReal (Real.log M) := by
  let J := reconstructionLaw P f
  let U := P.prod (uniformMessages M)
  let g := (codeGraph f).indicator (fun _ => (M:ℝ≥0∞))
  have hm : Measurable g := measurable_const.indicator (measurableSet_codeGraph hf)
  have hF := measurable_id.prodMk hf
  letI : IsProbabilityMeasure J := P.isProbabilityMeasure_map hF.aemeasurable
  have hD : J = U.withDensity g := reconstructionLaw_graph_density P hf
  have ha : J ≪ U := by
    rw [hD]
    exact withDensity_absolutelyContinuous U g
  have hrn : J.rnDeriv U =ᵐ[U] g := by
    rw [hD]
    exact Measure.rnDeriv_withDensity U hm
  have hG : ∀ᵐ w ∂J, w ∈ codeGraph f :=
    (ae_map_iff hF.aemeasurable (measurableSet_codeGraph hf)).2 (ae_of_all _ fun _ => rfl)
  have hlog : llr J U =ᵐ[J] fun _ => Real.log M := by
    filter_upwards [ha.ae_le hrn,hG] with w hw hwG
    simp [llr,hw,g,hwG]
  rw [klDiv_of_ac_of_integrable ha ((integrable_congr hlog).2 (integrable_const _)),
    integral_congr_ae hlog]
  simp [Measure.real]

theorem finiteMessage_information_le (P : Measure α) [StandardBorelSpace α] [Nonempty α]
    [IsProbabilityMeasure P] {M : ℕ} [NeZero M] {f : α → Fin M} (hf : Measurable f) :
    jointInformation (reconstructionLaw P f) ≤ ENNReal.ofReal (Real.log M) := by
  let J := reconstructionLaw P f
  let U := uniformMessages M
  let e : (α × Fin M) ≃ᵐ (Fin M × α) := MeasurableEquiv.prodComm
  letI : IsProbabilityMeasure J := P.isProbabilityMeasure_map (measurable_id.prodMk hf).aemeasurable
  letI : IsProbabilityMeasure (J.map Prod.swap) := J.isProbabilityMeasure_map measurable_swap.aemeasurable
  have h := klDiv_map_measurableEquiv J (P.prod U) e
  change klDiv (J.map Prod.swap) ((P.prod U).map Prod.swap) = _ at h
  have hp : (J.map Prod.swap).fst = J.snd := by
    change (J.map Prod.swap).map Prod.fst = _
    rw [Measure.map_map measurable_fst measurable_swap]
    rfl
  have hswap := klDiv_map_measurableEquiv J (J.fst.prod J.snd) e
  change klDiv (J.map Prod.swap) ((J.fst.prod J.snd).map Prod.swap) = _ at hswap
  rw [Measure.prod_swap] at hswap
  have hf' : J.fst = P := reconstructionLaw_fst P hf
  have hcomp : klDiv (J.map Prod.swap) (U.prod P) = klDiv J.snd U + jointInformation J := by
    rw [klDiv_against_product,hp,← hf',hswap]
    rfl
  rw [Measure.prod_swap,hcomp] at h
  have hbound := finiteMessage_reference_information P hf
  exact (le_add_of_nonneg_left (zero_le (klDiv J.snd U))).trans (h.trans hbound).le

theorem finiteReconstruction_information_le (P : Measure α) [StandardBorelSpace α] [Nonempty α]
    [IsProbabilityMeasure P] [MeasurableEq (α × β)]
    {M : ℕ} [NeZero M] {f : α → Fin M} (hf : Measurable f)
    {g : Fin M → β} (hg : Measurable g) :
    jointInformation (reconstructionLaw P (g ∘ f)) ≤ ENNReal.ofReal (Real.log M) := by
  let J := reconstructionLaw P f
  letI : IsProbabilityMeasure J := P.isProbabilityMeasure_map (measurable_id.prodMk hf).aemeasurable
  have hm : Measurable (Prod.map id g : α × Fin M → α × β) := measurable_id.prodMap hg
  let C := reconstructionLaw P (g ∘ f)
  have hd : J.map (Prod.map id g) = C := by
    change (reconstructionLaw P f).map _ = _
    have h : Measurable (fun x => (x,f x)) := measurable_id.prodMk hf
    rw [reconstructionLaw,Measure.map_map hm h]
    rfl
  have hfst : J.fst = C.fst := (reconstructionLaw_fst P hf).trans (reconstructionLaw_fst P (hg.comp hf)).symm
  have hsnd : J.snd.map g = C.snd := by
    change (reconstructionLaw P f).snd.map g = (reconstructionLaw P (g ∘ f)).snd
    rw [reconstructionLaw_snd P hf,Measure.map_map hg hf,reconstructionLaw_snd P (hg.comp hf)]
  have href : (J.fst.prod J.snd).map (Prod.map id g) = C.fst.prod C.snd := by
    rw [← Measure.map_prod_map _ _ measurable_id hg,Measure.map_id,hfst,hsnd]
  have h := klDiv_map_le J (J.fst.prod J.snd) hm
  rw [hd,href] at h
  exact h.trans (finiteMessage_information_le P hf)

end

end MathLibrary.InformationTheory.RateDistortion.VectorGaussian
