import MathLibrary.InformationTheory.RateDistortion.VectorGaussian.JointInformation.Tensorization

/-!
# Finite products of coordinate couplings
-/

open scoped BigOperators ENNReal MeasureTheory
open Classical Set Filter MeasureTheory InformationTheory ProbabilityTheory

namespace MathLibrary.InformationTheory.RateDistortion.VectorGaussian

open ScalarGaussian

noncomputable section

section PairProducts

variable {α β γ δ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSpace δ]

private def exchangeMiddle : ((α × β) × (γ × δ)) ≃ᵐ ((α × γ) × (β × δ)) :=
  MeasurableEquiv.prodAssoc.trans
    (((MeasurableEquiv.refl α).prodCongr
      ((MeasurableEquiv.prodAssoc.symm.trans
        ((MeasurableEquiv.prodComm : β × γ ≃ᵐ γ × β).prodCongr (MeasurableEquiv.refl δ))).trans
          MeasurableEquiv.prodAssoc)).trans MeasurableEquiv.prodAssoc.symm)

private theorem exchangeMiddle_apply (w : (α × β) × (γ × δ)) :
    exchangeMiddle w = ((w.1.1,w.2.1),(w.1.2,w.2.2)) := rfl

private theorem exchangeMiddle_measurePreserving (A : Measure α) (B : Measure β)
    (C : Measure γ) (D : Measure δ)
    [IsProbabilityMeasure A] [IsProbabilityMeasure B] [IsProbabilityMeasure C] [IsProbabilityMeasure D] :
    MeasurePreserving (exchangeMiddle : ((α × β) × (γ × δ)) ≃ᵐ ((α × γ) × (β × δ)))
      ((A.prod B).prod (C.prod D)) ((A.prod C).prod (B.prod D)) := by
  have hswap : MeasurePreserving (Prod.map (Prod.swap : β × γ → γ × β) (id : δ → δ))
      ((B.prod C).prod D) ((C.prod B).prod D) :=
    (Measure.measurePreserving_swap (μ := B) (ν := C)).prod (MeasurePreserving.id D)
  have hmid : MeasurePreserving
      ((MeasurableEquiv.prodAssoc.symm.trans
        ((MeasurableEquiv.prodComm : β × γ ≃ᵐ γ × β).prodCongr (MeasurableEquiv.refl δ))).trans
          MeasurableEquiv.prodAssoc)
      (B.prod (C.prod D)) (C.prod (B.prod D)) :=
    (measurePreserving_prodAssoc C B D).comp
      (hswap.comp ((measurePreserving_prodAssoc B C D).symm MeasurableEquiv.prodAssoc))
  exact ((measurePreserving_prodAssoc A C (B.prod D)).symm MeasurableEquiv.prodAssoc).comp
    (((MeasurePreserving.id A).prod hmid).comp (measurePreserving_prodAssoc A B (C.prod D)))

def combineCouplings (P : Measure (α × β)) (Q : Measure (γ × δ)) : Measure ((α × γ) × (β × δ)) :=
  (P.prod Q).map exchangeMiddle

instance combineCouplings_probability (P : Measure (α × β)) (Q : Measure (γ × δ))
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] : IsProbabilityMeasure (combineCouplings P Q) :=
  (P.prod Q).isProbabilityMeasure_map exchangeMiddle.measurable.aemeasurable

theorem combineCouplings_fst (P : Measure (α × β)) (Q : Measure (γ × δ))
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    (combineCouplings P Q).fst = P.fst.prod Q.fst := by
  change ((P.prod Q).map exchangeMiddle).map Prod.fst = _
  rw [Measure.map_map measurable_fst exchangeMiddle.measurable]
  exact (Measure.map_prod_map P Q measurable_fst measurable_fst).symm

theorem combineCouplings_snd (P : Measure (α × β)) (Q : Measure (γ × δ))
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    (combineCouplings P Q).snd = P.snd.prod Q.snd := by
  change ((P.prod Q).map exchangeMiddle).map Prod.snd = _
  rw [Measure.map_map measurable_snd exchangeMiddle.measurable]
  exact (Measure.map_prod_map P Q measurable_snd measurable_snd).symm

theorem combineCouplings_head (P : Measure (α × β)) (Q : Measure (γ × δ))
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    (combineCouplings P Q).map (fun w => (w.1.1,w.2.1)) = P := by
  rw [combineCouplings, Measure.map_map (by fun_prop) exchangeMiddle.measurable]
  change (P.prod Q).map Prod.fst = P
  simp

theorem combineCouplings_tail (P : Measure (α × β)) (Q : Measure (γ × δ))
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    (combineCouplings P Q).map (fun w => (w.1.2,w.2.2)) = Q := by
  rw [combineCouplings, Measure.map_map (by fun_prop) exchangeMiddle.measurable]
  change (P.prod Q).map Prod.snd = Q
  simp

theorem jointInformation_combineCouplings (P : Measure (α × β)) (Q : Measure (γ × δ))
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    jointInformation (combineCouplings P Q) = jointInformation P + jointInformation Q := by
  rw [jointInformation,combineCouplings_fst,combineCouplings_snd,
    ← (exchangeMiddle_measurePreserving P.fst P.snd Q.fst Q.snd).map_eq,combineCouplings,
    klDiv_map_measurableEquiv, klDiv_product]
  rfl

end PairProducts

section CoordinateProducts

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

private def prependCouplingEquiv (n : ℕ) :
    ((α × (Fin n → α)) × (β × (Fin n → β))) ≃ᵐ ((Fin (n+1) → α) × (Fin (n+1) → β)) :=
  (MeasurableEquiv.piFinSuccAbove (fun _ => α) 0).symm.prodCongr
    (MeasurableEquiv.piFinSuccAbove (fun _ => β) 0).symm

def coordinateCoupling : (n : ℕ) → (Fin n → Measure (α × β)) → Measure ((Fin n → α) × (Fin n → β))
  | 0, _ => Measure.dirac (Fin.elim0,Fin.elim0)
  | n+1, P => (combineCouplings (P 0) (coordinateCoupling n (fun i => P i.succ))).map (prependCouplingEquiv n)

instance coordinateCoupling_probability (n : ℕ) (P : Fin n → Measure (α × β))
    [∀ i, IsProbabilityMeasure (P i)] : IsProbabilityMeasure (coordinateCoupling n P) := by
  induction n with
  | zero =>
    unfold coordinateCoupling
    infer_instance
  | succ n ih =>
    have h : IsProbabilityMeasure (coordinateCoupling n (fun i => P i.succ)) := ih _
    exact (combineCouplings (P 0) (coordinateCoupling n (fun i => P i.succ))).isProbabilityMeasure_map
      (prependCouplingEquiv n).measurable.aemeasurable

private theorem splitFirst_symm_map {τ : Type*} [MeasurableSpace τ] {n : ℕ}
    (P : Fin (n+1) → Measure τ) [∀ i, IsProbabilityMeasure (P i)] :
    ((P 0).prod (Measure.pi fun i : Fin n => P i.succ)).map
      (MeasurableEquiv.piFinSuccAbove (fun _ => τ) 0).symm = Measure.pi P := by
  rw [← pi_split_first P]
  exact (MeasurableEquiv.piFinSuccAbove (fun _ => τ) 0).map_symm_map

theorem coordinateCoupling_fst (n : ℕ) (P : Fin n → Measure (α × β))
    [∀ i, IsProbabilityMeasure (P i)] :
    (coordinateCoupling n P).fst = Measure.pi (fun i => (P i).fst) := by
  induction n with
  | zero =>
    change (Measure.dirac ((Fin.elim0 : Fin 0 → α),(Fin.elim0 : Fin 0 → β))).map Prod.fst = _
    rw [Measure.map_dirac' measurable_fst,Measure.pi_of_empty]
    congr
  | succ n ih =>
    rw [coordinateCoupling]
    let Q := combineCouplings (P 0) (coordinateCoupling n (fun i => P i.succ))
    let e := (MeasurableEquiv.piFinSuccAbove (fun _ => α) (0 : Fin (n+1))).symm
    change (Q.map (prependCouplingEquiv n)).map Prod.fst = _
    rw [Measure.map_map measurable_fst (prependCouplingEquiv n).measurable]
    change Q.map (e ∘ Prod.fst) = _
    rw [← Measure.map_map e.measurable measurable_fst]
    change (combineCouplings (P 0) (coordinateCoupling n (fun i => P i.succ))).fst.map e = _
    rw [combineCouplings_fst, ih]
    exact splitFirst_symm_map (fun i => (P i).fst)

theorem coordinateCoupling_snd (n : ℕ) (P : Fin n → Measure (α × β))
    [∀ i, IsProbabilityMeasure (P i)] :
    (coordinateCoupling n P).snd = Measure.pi (fun i => (P i).snd) := by
  induction n with
  | zero =>
    change (Measure.dirac ((Fin.elim0 : Fin 0 → α),(Fin.elim0 : Fin 0 → β))).map Prod.snd = _
    rw [Measure.map_dirac' measurable_snd,Measure.pi_of_empty]
    congr
  | succ n ih =>
    rw [coordinateCoupling]
    let Q := combineCouplings (P 0) (coordinateCoupling n (fun i => P i.succ))
    let e := (MeasurableEquiv.piFinSuccAbove (fun _ => β) (0 : Fin (n+1))).symm
    change (Q.map (prependCouplingEquiv n)).map Prod.snd = _
    rw [Measure.map_map measurable_snd (prependCouplingEquiv n).measurable]
    change Q.map (e ∘ Prod.snd) = _
    rw [← Measure.map_map e.measurable measurable_snd]
    change (combineCouplings (P 0) (coordinateCoupling n (fun i => P i.succ))).snd.map e = _
    rw [combineCouplings_snd, ih]
    exact splitFirst_symm_map (fun i => (P i).snd)

theorem coordinateCoupling_coordinate (n : ℕ) (P : Fin n → Measure (α × β))
    [∀ i, IsProbabilityMeasure (P i)] (i : Fin n) :
    (coordinateCoupling n P).map (fun w => (w.1 i,w.2 i)) = P i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rw [coordinateCoupling]
    let Q := combineCouplings (P 0) (coordinateCoupling n (fun i => P i.succ))
    change (Q.map (prependCouplingEquiv n)).map (fun w => (w.1 i,w.2 i)) = _
    rw [Measure.map_map (by fun_prop) (prependCouplingEquiv n).measurable]
    refine Fin.cases ?_ (fun j => ?_) i
    · change Q.map (fun w => (w.1.1,w.2.1)) = _
      exact combineCouplings_head _ _
    · change Q.map (fun w => (w.1.2 j,w.2.2 j)) = _
      rw [show (fun w : (α × (Fin n → α)) × (β × (Fin n → β)) => (w.1.2 j,w.2.2 j)) =
          (fun v : (Fin n → α) × (Fin n → β) => (v.1 j,v.2 j)) ∘ (fun w => (w.1.2,w.2.2)) from rfl,
        ← Measure.map_map (by fun_prop) (by fun_prop)]
      change ((combineCouplings (P 0) (coordinateCoupling n (fun i => P i.succ))).map
        (fun w => (w.1.2,w.2.2))).map _ = _
      rw [combineCouplings_tail]
      exact ih _ j

theorem jointInformation_coordinateCoupling (n : ℕ) (P : Fin n → Measure (α × β))
    [∀ i, IsProbabilityMeasure (P i)] :
    jointInformation (coordinateCoupling n P) = ∑ i, jointInformation (P i) := by
  induction n with
  | zero =>
    rw [Finset.univ_eq_empty,Finset.sum_empty,coordinateCoupling,jointInformation]
    change klDiv (Measure.dirac _) ((Measure.dirac _).fst.prod (Measure.dirac _).snd) = 0
    simp [Measure.fst,Measure.snd,Measure.map_dirac',measurable_fst,measurable_snd,Measure.dirac_prod_dirac]
  | succ n ih =>
    rw [coordinateCoupling,prependCouplingEquiv,jointInformation_coordinate_map,
      jointInformation_combineCouplings, ih, Fin.sum_univ_succ]

end CoordinateProducts

end

end MathLibrary.InformationTheory.RateDistortion.VectorGaussian
