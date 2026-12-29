import MathLibrary.InformationTheory.RateDistortion.VectorGaussian.JointInformation.DataProcessing

/-!
# Relative entropy of finite products and the independent-source information bound
-/

open scoped BigOperators ENNReal MeasureTheory
open Classical MeasureTheory InformationTheory ProbabilityTheory Set Filter

namespace MathLibrary.InformationTheory.RateDistortion.VectorGaussian

open ScalarGaussian

noncomputable section

theorem pi_split_first {α : Type*} [MeasurableSpace α] {n : ℕ}
    (P : Fin (n+1) → Measure α) [∀ i, IsProbabilityMeasure (P i)] :
    (Measure.pi P).map (MeasurableEquiv.piFinSuccAbove (fun _ => α) 0) =
      (P 0).prod (Measure.pi fun i : Fin n => P i.succ) := by
  simpa only [Fin.succAbove_zero] using (measurePreserving_piFinSuccAbove P 0).map_eq

theorem klDiv_pi_finite {α : Type*} [MeasurableSpace α] (n : ℕ)
    (P Q : Fin n → Measure α) [∀ i, IsProbabilityMeasure (P i)] [∀ i, IsProbabilityMeasure (Q i)] :
    klDiv (Measure.pi P) (Measure.pi Q) = ∑ i, klDiv (P i) (Q i) := by
  induction n with
  | zero =>
    have h : Measure.pi P = Measure.pi Q := by
      congr 1
      funext i
      exact Fin.elim0 i
    rw [h,klDiv_self,Finset.univ_eq_empty,Finset.sum_empty]
  | succ n ih =>
    rw [← klDiv_map_measurableEquiv _ _ (MeasurableEquiv.piFinSuccAbove (fun _ => α) 0),
      pi_split_first,pi_split_first,klDiv_product,Fin.sum_univ_succ]
    rw [ih]

private def peel {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] (n : ℕ) :
    ((Fin (n+1) → α) × β) ≃ᵐ (((Fin n → α) × β) × α) :=
  ((MeasurableEquiv.piFinSuccAbove (fun _ => α) 0).prodCongr (MeasurableEquiv.refl β)).trans
    (MeasurableEquiv.prodAssoc.trans MeasurableEquiv.prodComm)

private theorem peel_value {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {n : ℕ}
    (w : (Fin (n+1) → α) × β) : peel n w = ((fun i => w.1 i.succ,w.2),w.1 0) := rfl

private theorem peel_reference {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {n : ℕ}
    (P : Fin (n+1) → Measure α) [∀ i, IsProbabilityMeasure (P i)] (R : Measure β)
    [IsProbabilityMeasure R] :
    ((Measure.pi P).prod R).map (peel n) = ((Measure.pi fun i : Fin n => P i.succ).prod R).prod (P 0) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ => α) (0 : Fin (n+1))
  let g := e.prodCongr (MeasurableEquiv.refl β)
  change ((Measure.pi P).prod R).map (g.trans
    (MeasurableEquiv.prodAssoc.trans MeasurableEquiv.prodComm)) = _
  rw [MeasurableEquiv.coe_trans, ← Measure.map_map
    (MeasurableEquiv.prodAssoc.trans MeasurableEquiv.prodComm).measurable g.measurable]
  have hg : ((Measure.pi P).prod R).map g =
      ((P 0).prod (Measure.pi fun i : Fin n => P i.succ)).prod R := by
    change ((Measure.pi P).prod R).map (Prod.map e (@id β)) = _
    rw [← Measure.map_prod_map _ _ e.measurable measurable_id, Measure.map_id, pi_split_first]
  rw [hg,MeasurableEquiv.coe_trans,
    ← Measure.map_map MeasurableEquiv.prodComm.measurable MeasurableEquiv.prodAssoc.measurable]
  change ((((P 0).prod (Measure.pi fun i : Fin n => P i.succ)).prod R).map
    MeasurableEquiv.prodAssoc).map Prod.swap = _
  rw [(measurePreserving_prodAssoc (P 0) (Measure.pi fun i : Fin n => P i.succ) R).map_eq,Measure.prod_swap]

private theorem pi_tail {α : Type*} [MeasurableSpace α] {n : ℕ}
    (P : Fin (n+1) → Measure α) [∀ i, IsProbabilityMeasure (P i)] :
    (Measure.pi P).map (fun x (i : Fin n) => x i.succ) = Measure.pi (fun i => P i.succ) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ => α) (0 : Fin (n+1))
  change (Measure.pi P).map (Prod.snd ∘ e) = _
  rw [← Measure.map_map measurable_snd e.measurable,pi_split_first,Measure.map_snd_prod,measure_univ,one_smul]

/-- Math Workspace anchor: #h-6bec8b22e2591eb3

Independent source coordinates give a sum of coordinate mutual information
lower bounds under any measurable coordinate reproductions. -/
theorem independentSource_information_lower {α β γ : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSpace γ] [StandardBorelSpace α] [StandardBorelSpace β]
    [Nonempty α] [Nonempty β] [MeasurableEq (α × γ)] (n : ℕ)
    (P : Fin n → Measure α) [∀ i, IsProbabilityMeasure (P i)]
    (μ : Measure ((Fin n → α) × β)) [IsProbabilityMeasure μ] (hP : μ.fst = Measure.pi P)
    (f : Fin n → β → γ) (hf : ∀ i, Measurable (f i)) :
    (∑ i, klDiv (μ.map (fun w => (w.1 i, f i w.2))) ((P i).prod (μ.snd.map (f i)))) ≤
      jointInformation μ := by
  induction n with
  | zero =>
    rw [Finset.univ_eq_empty,Finset.sum_empty]
    exact zero_le _
  | succ n ih =>
    let W := μ.map (peel n)
    let T : Fin n → Measure α := fun i => P i.succ
    letI : IsProbabilityMeasure W := μ.isProbabilityMeasure_map (peel n).measurable.aemeasurable
    let rest : (Fin (n+1) → α) × β → (Fin n → α) × β := fun w => (fun i => w.1 i.succ,w.2)
    have hrest : Measurable rest := by fun_prop
    have hW : W.fst = μ.map rest := by
      change (μ.map (peel n)).map Prod.fst = μ.map rest
      rw [Measure.map_map measurable_fst (peel n).measurable]
      rfl
    have hWY : W.fst.snd = μ.snd := by
      rw [hW]
      change (μ.map rest).map Prod.snd = μ.map Prod.snd
      rw [Measure.map_map measurable_snd hrest]
      rfl
    have hWX : W.fst.fst = Measure.pi T := by
      rw [hW]
      change (μ.map rest).map Prod.fst = _
      rw [Measure.map_map measurable_fst hrest]
      have htail : Measurable (fun x : Fin (n+1) → α => fun i : Fin n => x i.succ) := by fun_prop
      change μ.map ((fun x : Fin (n+1) → α => fun i : Fin n => x i.succ) ∘ Prod.fst) = _
      rw [← Measure.map_map htail measurable_fst]
      change μ.fst.map (fun x (i : Fin n) => x i.succ) = _
      rw [hP,pi_tail]
    have hr := ih T W.fst hWX (fun i => f i.succ) (fun i => hf i.succ)
    rw [jointInformation,hWX,hWY] at hr
    have hrestLaw (i : Fin n) :
        W.fst.map (fun w => (w.1 i, f i.succ w.2)) =
          μ.map (fun w => (w.1 i.succ, f i.succ w.2)) := by
      rw [hW,Measure.map_map (by
        exact (measurable_pi_apply i).comp measurable_fst |>.prodMk ((hf i.succ).comp measurable_snd)) hrest]
      rfl
    simp_rw [hrestLaw] at hr
    let g : ((Fin n → α) × β) × α → α × γ := fun w => (w.2, f 0 w.1.2)
    have hg : Measurable g := measurable_snd.prodMk ((hf 0).comp (measurable_snd.comp measurable_fst))
    have hHead : W.map g = μ.map (fun w => (w.1 0, f 0 w.2)) := by
      change (μ.map (peel n)).map g = _
      rw [Measure.map_map hg (peel n).measurable]
      rfl
    have hHeadRef : (W.fst.prod (P 0)).map g = (P 0).prod (μ.snd.map (f 0)) := by
      let G : ((Fin n → α) × β) → γ := fun w => f 0 w.2
      have hG : Measurable G := (hf 0).comp measurable_snd
      have hGprod : Measurable (Prod.map G (@id α)) := (hG.comp measurable_fst).prodMk measurable_snd
      change (W.fst.prod (P 0)).map (Prod.swap ∘ Prod.map G (@id α)) = _
      rw [← Measure.map_map measurable_swap hGprod, ← Measure.map_prod_map _ _ hG measurable_id,
        Measure.map_id,Measure.prod_swap]
      change (P 0).prod (W.fst.map (f 0 ∘ Prod.snd)) = _
      rw [← Measure.map_map (hf 0) measurable_snd]
      change (P 0).prod (W.fst.snd.map (f 0)) = _
      rw [hWY]
    have hHeadDPI := klDiv_map_le W (W.fst.prod (P 0)) hg
    rw [hHead,hHeadRef] at hHeadDPI
    rw [Fin.sum_univ_succ]
    calc
      _ ≤ klDiv W (W.fst.prod (P 0)) + klDiv W.fst ((Measure.pi T).prod μ.snd) :=
        add_le_add hHeadDPI hr
      _ = klDiv W (((Measure.pi T).prod μ.snd).prod (P 0)) := by
        rw [klDiv_against_product W ((Measure.pi T).prod μ.snd) (P 0),add_comm]
      _ = jointInformation μ := by
        rw [jointInformation,hP,← peel_reference P μ.snd]
        exact klDiv_map_measurableEquiv μ ((Measure.pi P).prod μ.snd) (peel n)

end

end MathLibrary.InformationTheory.RateDistortion.VectorGaussian
