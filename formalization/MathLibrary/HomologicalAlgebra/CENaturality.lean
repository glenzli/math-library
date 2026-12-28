import MathLibrary.HomologicalAlgebra.CETripleAugmentation
import Mathlib.LinearAlgebra.Alternating.DomCoprod
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.Perm.Finite
import Mathlib.LinearAlgebra.Alternating.Curry

/-! The genuine natural map of the augmented Chevalley–Eilenberg
enveloping-algebra resolution. Signed shuffle representatives identify
the multiplication and bracket terms with the indexed formula. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 120000
open scoped TensorProduct BigOperators Matrix
open Equiv Equiv.Perm
namespace MathLibrary.HomologicalAlgebra.CENaturality
noncomputable section
open Classical

/-- Two permutations represent the same shuffle coset exactly when
the second one's selected left indices are among the first one's. -/
theorem shuffle_eq_iff {a b:Type*} [Fintype a] [Fintype b]
    (σ τ:Perm (a⊕b)) :
    ((Quotient.mk'' σ : Perm.ModSumCongr a b)=Quotient.mk'' τ) ↔
      ∀ i:a,∃ j:a,τ (Sum.inl i)=σ (Sum.inl j) := by
  change ((σ : Perm.ModSumCongr a b)=(τ : Perm.ModSumCongr a b)) ↔ _
  rw [QuotientGroup.eq]
  constructor
  · rintro ⟨⟨p,q⟩,h⟩ i
    refine ⟨p i,?_⟩
    have H:=congrArg (fun g:Perm (a⊕b)=>g (Sum.inl i)) h
    simp only [Perm.sumCongrHom_apply,Equiv.sumCongr_apply,Sum.map_inl,Perm.mul_apply] at H
    apply σ.symm.injective
    simpa using H.symm
  · intro h
    apply Perm.mem_sumCongrHom_range_of_perm_mapsTo_inl
    rintro _ ⟨i,rfl⟩
    obtain ⟨j,hj⟩ := h i
    exact ⟨j,by simp [Perm.mul_apply,hj]⟩

def split1 (n:ℕ) : Fin 1 ⊕ Fin n ≃ Fin (n+1) :=
  finSumFinEquiv.trans (finCongr (Nat.add_comm 1 n))
def split2 (n:ℕ) : Fin 2 ⊕ Fin n ≃ Fin (n+2) :=
  finSumFinEquiv.trans (finCongr (Nat.add_comm 2 n))
theorem split1_left (n:ℕ) : split1 n (Sum.inl 0)=0 := by
  apply Fin.ext
  simp [split1,finSumFinEquiv_apply_left]
theorem split1_right (n:ℕ) (j:Fin n) : split1 n (Sum.inr j)=j.succ := by
  apply Fin.ext
  simp [split1,finSumFinEquiv_apply_right,Fin.val_succ]
theorem split2_left0 (n:ℕ) : split2 n (Sum.inl 0)=0 := by
  apply Fin.ext
  simp [split2,finSumFinEquiv_apply_left]
theorem split2_left1 (n:ℕ) : split2 n (Sum.inl 1)=1 := by
  apply Fin.ext
  simp [split2,finSumFinEquiv_apply_left]
theorem split2_right (n:ℕ) (j:Fin n) : split2 n (Sum.inr j)=j.succ.succ := by
  apply Fin.ext
  simp [split2,finSumFinEquiv_apply_right,Fin.val_succ]

/-- The canonical (1,n) shuffle moves index i first, leaving all
remaining indices in their original order. -/
def pick1 (n:ℕ) (i:Fin (n+1)) : Perm (Fin 1⊕Fin n) :=
  (split1 n).symm.permCongr i.cycleRange.symm
theorem pick1_first (n:ℕ) (i:Fin (n+1)) :
    split1 n (pick1 n i (Sum.inl 0))=i := by
  simp [pick1,Equiv.permCongr_apply,split1_left]
theorem pick1_rest (n:ℕ) (i:Fin (n+1)) (j:Fin n) :
    split1 n (pick1 n i (Sum.inr j))=i.succAbove j := by
  simp [pick1,Equiv.permCongr_apply,split1_right]
theorem pick1_sign (n:ℕ) (i:Fin (n+1)) :
    Perm.sign (pick1 n i)=(-1:ℤˣ)^(i.val) := by
  rw [pick1,Perm.sign_permCongr,Perm.sign_symm]
  exact Fin.sign_cycleRange i
def pick1Equiv (n:ℕ) : Fin (n+1) ≃ Perm.ModSumCongr (Fin 1) (Fin n) :=
  Equiv.ofBijective (fun i=>Quotient.mk'' (pick1 n i)) (by
    constructor
    · intro i j hij
      obtain ⟨a,ha⟩:=(shuffle_eq_iff (pick1 n i) (pick1 n j)).mp hij 0
      have he:a=0:=Subsingleton.elim _ _
      subst a
      have H:=congrArg (split1 n) ha
      simpa [pick1_first] using H.symm
    · intro q
      induction q using Quotient.inductionOn' with
      | _ σ=>
        let i:=split1 n (σ (Sum.inl 0))
        refine ⟨i,(shuffle_eq_iff _ _).mpr ?_⟩
        intro a
        have ha:a=0:=Subsingleton.elim _ _
        subst a
        refine ⟨0,(split1 n).injective ?_⟩
        rw [pick1_first])

/-- A (2,n) shuffle chooses increasing indices i and j=i.succAbove r,
then leaves the complement in increasing order. -/
abbrev Pair (n:ℕ) := {p:Fin (n+2)×Fin (n+1) // p.1<p.1.succAbove p.2}
def pairFirst {n:ℕ} (p:Pair n) : Fin (n+2) := p.val.1
def pairRestIndex {n:ℕ} (p:Pair n) : Fin (n+1) := p.val.2
def pairSecond {n:ℕ} (p:Pair n) : Fin (n+2) := (pairFirst p).succAbove (pairRestIndex p)
theorem pair_order {n:ℕ} (p:Pair n) : pairFirst p<pairSecond p := p.property
theorem pair_second_val {n:ℕ} (p:Pair n) : (pairSecond p).val=(pairRestIndex p).val+1 := by
  unfold pairSecond
  have h: pairFirst p ≤ (pairRestIndex p).castSucc := by
    by_contra h
    have hlt : (pairRestIndex p).castSucc < pairFirst p := lt_of_not_ge h
    have he:=Fin.succAbove_of_castSucc_lt (pairFirst p) (pairRestIndex p) hlt
    have H:=pair_order p
    unfold pairSecond at H
    rw [he] at H
    exact (not_lt_of_ge hlt.le) H
  rw [Fin.succAbove_of_le_castSucc _ _ h]
  rfl
theorem pair_rest_monotone {n:ℕ} (p:Pair n) :
    StrictMono (fun j:Fin n=>(pairFirst p).succAbove ((pairRestIndex p).succAbove j)) :=
  (Fin.strictMono_succAbove (pairFirst p)).comp (Fin.strictMono_succAbove (pairRestIndex p))
theorem pair_rest_exact {n:ℕ} (p:Pair n) (i:Fin (n+2)) :
    (∃ j:Fin n,(pairFirst p).succAbove ((pairRestIndex p).succAbove j)=i) ↔
      i≠pairFirst p ∧ i≠pairSecond p := by
  constructor
  · rintro ⟨j,rfl⟩
    refine ⟨Fin.succAbove_ne _ _,?_⟩
    intro h
    exact (Fin.succAbove_ne (pairRestIndex p) j) (Fin.succAbove_right_injective h)
  · rintro ⟨h1,h2⟩
    obtain ⟨r,hr⟩:=Fin.exists_succAbove_eq h1
    have hne:r≠pairRestIndex p := by
      intro he
      apply h2
      rw [← hr,he]
      rfl
    obtain ⟨j,hj⟩:=Fin.exists_succAbove_eq hne
    exact ⟨j,by rw [hj,hr]⟩
def pairPerm (n:ℕ) (p:Pair n) : Perm (Fin (n+2)) :=
  (pairFirst p).cycleRange.symm *
    Perm.decomposeFin.symm (0,(pairRestIndex p).cycleRange.symm)
theorem pairPerm_zero (n:ℕ) (p:Pair n) : pairPerm n p 0=pairFirst p := by
  simp [pairPerm,Perm.mul_apply]
theorem pairPerm_one (n:ℕ) (p:Pair n) : pairPerm n p 1=pairSecond p := by
  simp [pairPerm,pairSecond,Perm.mul_apply]
theorem pairPerm_tail (n:ℕ) (p:Pair n) (j:Fin n) :
    pairPerm n p j.succ.succ=(pairFirst p).succAbove ((pairRestIndex p).succAbove j) := by
  simp [pairPerm,Perm.mul_apply]
theorem pairPerm_sign (n:ℕ) (p:Pair n) :
    Perm.sign (pairPerm n p)=(-1:ℤˣ)^((pairFirst p).val+(pairRestIndex p).val) := by
  rw [pairPerm,map_mul,Perm.sign_symm,Perm.decomposeFin.symm_sign,if_pos rfl,one_mul,Perm.sign_symm,Fin.sign_cycleRange,Fin.sign_cycleRange]
  exact (pow_add (-1:ℤˣ) (pairFirst p).val (pairRestIndex p).val).symm
def pick2 (n:ℕ) (p:Pair n) : Perm (Fin 2⊕Fin n) :=
  (split2 n).symm.permCongr (pairPerm n p)
theorem pick2_first (n:ℕ) (p:Pair n) :
    split2 n (pick2 n p (Sum.inl 0))=pairFirst p := by
  simp [pick2,Equiv.permCongr_apply,split2_left0,pairPerm_zero]
theorem pick2_second (n:ℕ) (p:Pair n) :
    split2 n (pick2 n p (Sum.inl 1))=pairSecond p := by
  simp [pick2,Equiv.permCongr_apply,split2_left1,pairPerm_one]
theorem pick2_rest (n:ℕ) (p:Pair n) (j:Fin n) :
    split2 n (pick2 n p (Sum.inr j))=(pairFirst p).succAbove ((pairRestIndex p).succAbove j) := by
  simp [pick2,Equiv.permCongr_apply,split2_right,pairPerm_tail]
theorem pick2_sign (n:ℕ) (p:Pair n) :
    Perm.sign (pick2 n p)=(-1:ℤˣ)^((pairFirst p).val+(pairRestIndex p).val) := by
  simp [pick2,Perm.sign_permCongr,pairPerm_sign]

theorem pick2_selected (n:ℕ) (p:Pair n) (a:Fin 2) :
    split2 n (pick2 n p (Sum.inl a))=pairFirst p ∨
      split2 n (pick2 n p (Sum.inl a))=pairSecond p := by
  fin_cases a
  · exact Or.inl (pick2_first n p)
  · exact Or.inr (pick2_second n p)
theorem pair_values_inj (n:ℕ) (p q:Pair n)
    (h1:pairFirst p=pairFirst q) (h2:pairSecond p=pairSecond q) : p=q := by
  apply Subtype.ext
  apply Prod.ext
  · exact h1
  · unfold pairSecond at h2
    rw [h1] at h2
    exact Fin.succAbove_right_injective h2

def pick2Equiv (n:ℕ) : Pair n ≃ Perm.ModSumCongr (Fin 2) (Fin n) :=
  Equiv.ofBijective (fun p=>Quotient.mk'' (pick2 n p)) (by
    constructor
    · intro p q hpq
      have H:=(shuffle_eq_iff (pick2 n p) (pick2 n q)).mp hpq
      obtain ⟨a,ha⟩:=H 0
      obtain ⟨b,hb⟩:=H 1
      have ha':pairFirst q=pairFirst p ∨ pairFirst q=pairSecond p := by
        have he:=congrArg (split2 n) ha
        rw [pick2_first] at he
        rw [he]
        exact pick2_selected n p a
      have hb':pairSecond q=pairFirst p ∨ pairSecond q=pairSecond p := by
        have he:=congrArg (split2 n) hb
        rw [pick2_second] at he
        rw [he]
        exact pick2_selected n p b
      have hpo:=pair_order p
      have hqo:=pair_order q
      rcases ha' with ha'|ha' <;> rcases hb' with hb'|hb'
      · omega
      · exact pair_values_inj n p q ha'.symm hb'.symm
      · omega
      · omega
    · intro q
      induction q using Quotient.inductionOn' with
      | _ σ=>
        let a:=split2 n (σ (Sum.inl 0))
        let b:=split2 n (σ (Sum.inl 1))
        have hab:a≠b:=by
          intro h
          have he:=σ.injective ((split2 n).injective h)
          exact (by decide : (0:Fin 2)≠1) (Sum.inl.inj he)
        rcases lt_or_gt_of_ne hab with hlt|hlt
        · obtain ⟨r,hr⟩:=Fin.exists_succAbove_eq hab.symm
          let p:Pair n:=⟨(a,r),by change a<a.succAbove r; rwa [hr]⟩
          refine ⟨p,(shuffle_eq_iff _ _).mpr ?_⟩
          intro t
          fin_cases t
          · refine ⟨0,(split2 n).injective ?_⟩
            rw [pick2_first]; rfl
          · refine ⟨1,(split2 n).injective ?_⟩
            rw [pick2_second]
            exact hr.symm
        · obtain ⟨r,hr⟩:=Fin.exists_succAbove_eq hab
          let p:Pair n:=⟨(b,r),by change b<b.succAbove r; rwa [hr]⟩
          refine ⟨p,(shuffle_eq_iff _ _).mpr ?_⟩
          intro t
          fin_cases t
          · refine ⟨1,(split2 n).injective ?_⟩
            rw [pick2_second]
            exact hr.symm
          · refine ⟨0,(split2 n).injective ?_⟩
            rw [pick2_first];rfl)

/-- This is the ordinary (1,n) signed shuffle sum, indexed exactly once
by the selected position. The complement is the ordered succAbove list. -/
theorem shuffle_one_formula {k G X Y:Type*} [Field k]
    [AddCommGroup G] [Module k G] [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
    (n:ℕ) (a:G [⋀^Fin 1]→ₗ[k] X) (b:G [⋀^Fin n]→ₗ[k] Y) (v:Fin (n+1)→G) :
    ((a.domCoprod b).domDomCongr (split1 n)) v =
      ∑ i:Fin (n+1), ((-1:ℤˣ)^i.val) •
        (a (fun _=>v i) ⊗ₜ[k] b (fun j=>v (i.succAbove j))) := by
  rw [AlternatingMap.domDomCongr_apply,AlternatingMap.domCoprod_apply,MultilinearMap.sum_apply]
  symm
  apply Fintype.sum_equiv (pick1Equiv n)
  intro i
  change _ = AlternatingMap.domCoprod.summand a b (Quotient.mk'' (pick1 n i)) (v ∘ split1 n)
  rw [AlternatingMap.domCoprod.summand_mk'',MultilinearMap.smul_apply,
    MultilinearMap.domDomCongr_apply,MultilinearMap.domCoprod_apply,pick1_sign]
  have ha : (fun _ : Fin 1=>v i) = (fun j=> (v ∘ split1 n) (pick1 n i (Sum.inl j))) := by
    funext j
    have hj:j=0:=Subsingleton.elim _ _
    subst j
    simp [pick1_first]
  have hb : (fun j:Fin n=>v (i.succAbove j))=(fun j=> (v ∘ split1 n) (pick1 n i (Sum.inr j))) := by
    funext j
    simp [pick1_rest]
  rw [← ha,← hb]
  rfl

/-- The (2,n) shuffle sum indexed by increasing selected pairs, with
each remaining position in the original order. The sign is the
product of moving i first and moving the second selected position
to the head of the remaining list. -/
theorem shuffle_two_formula {k G X Y:Type*} [Field k]
    [AddCommGroup G] [Module k G] [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
    (n:ℕ) (a:G [⋀^Fin 2]→ₗ[k] X) (b:G [⋀^Fin n]→ₗ[k] Y) (v:Fin (n+2)→G) :
    ((a.domCoprod b).domDomCongr (split2 n)) v =
      ∑ p:Pair n, ((-1:ℤˣ)^((pairFirst p).val+(pairRestIndex p).val)) •
        (a ![v (pairFirst p),v (pairSecond p)] ⊗ₜ[k]
          b (fun j=>v ((pairFirst p).succAbove ((pairRestIndex p).succAbove j)))) := by
  rw [AlternatingMap.domDomCongr_apply,AlternatingMap.domCoprod_apply,MultilinearMap.sum_apply]
  symm
  apply Fintype.sum_equiv (pick2Equiv n)
  intro p
  change _ = AlternatingMap.domCoprod.summand a b (Quotient.mk'' (pick2 n p)) (v ∘ split2 n)
  rw [AlternatingMap.domCoprod.summand_mk'',MultilinearMap.smul_apply,
    MultilinearMap.domDomCongr_apply,MultilinearMap.domCoprod_apply,pick2_sign]
  have ha : ![v (pairFirst p),v (pairSecond p)] = (fun j=> (v ∘ split2 n) (pick2 n p (Sum.inl j))) := by
    funext j
    fin_cases j <;> simp [pick2_first,pick2_second]
  have hb : (fun j:Fin n=>v ((pairFirst p).succAbove ((pairRestIndex p).succAbove j)))=
      (fun j=> (v ∘ split2 n) (pick2 n p (Sum.inr j))) := by
    funext j
    simp [pick2_rest]
  rw [← ha,← hb]
  rfl

/-- The selected pair is exactly an increasing pair of distinct original
positions. This validates the textbook i<j index set, not just coset size. -/
def orderedPairEquiv (n:ℕ) : Pair n ≃ {p:Fin (n+2)×Fin (n+2) // p.1<p.2} :=
  Equiv.ofBijective (fun p=>⟨(pairFirst p,pairSecond p),pair_order p⟩) (by
    constructor
    · intro p q h
      exact pair_values_inj n p q (congrArg (fun z=>z.val.1) h) (congrArg (fun z=>z.val.2) h)
    · rintro ⟨⟨i,j⟩,hij⟩
      obtain ⟨r,hr⟩:=Fin.exists_succAbove_eq (ne_of_gt hij)
      let p:Pair n:=⟨(i,r),by change i < i.succAbove r; rwa [hr]⟩
      refine ⟨p,Subtype.ext ?_⟩
      exact Prod.ext rfl hr)

/-- The bracket term carries an extra minus sign. With zero-based indices
this changes the shuffle sign (-1)^(i+r) into (-1)^(i+j). -/
theorem bracket_sign (n:ℕ) (p:Pair n) :
    (-1:ℤˣ)*(-1:ℤˣ)^((pairFirst p).val+(pairRestIndex p).val)=
      (-1:ℤˣ)^((pairFirst p).val+(pairSecond p).val) := by
  rw [pair_second_val,← Nat.add_assoc]
  exact (mul_comm _ _).trans (pow_succ (-1:ℤˣ) ((pairFirst p).val+(pairRestIndex p).val)).symm

open UniversalEnvelopingAlgebra
open MathLibrary.HomologicalAlgebra.CETripleAugmentation (U W K eps eps_ι mulTensor mulTensor_tmul mulTensor_add mulTensor_smul embedW embedW_apply bracketAlt)

section Differential
variable (k L:Type*) [Field k] [LieRing L] [LieAlgebra k L]

/-- Actual UEA generator as an alternating one-variable map. -/
def oneAlt : L [⋀^Fin 1]→ₗ[k] U k L :=
  (AlternatingMap.ofSubsingleton k L (U k L) 0) (ι k).toLinearMap
theorem oneAlt_apply (v:Fin 1→L) : oneAlt k L v=ι k (v 0) := rfl

/-- Wedge a genuine Lie algebra vector at the front of an exterior
power, using its universal alternating-map property. -/
def prependLinear (n:ℕ) : L →ₗ[k] W k L n →ₗ[k] W k L (n+1) :=
  (exteriorPower.alternatingMapLinearEquiv :
    (L [⋀^Fin n]→ₗ[k] W k L (n+1)) ≃ₗ[k] (W k L n →ₗ[k] W k L (n+1))).toLinearMap.comp
      (exteriorPower.ιMulti k (n+1)).curryLeft
def wedgePrepend (n:ℕ) : L⊗[k] W k L n →ₗ[k] W k L (n+1) :=
  TensorProduct.lift (prependLinear k L n)
theorem wedgePrepend_apply (n:ℕ) (x:L) (v:Fin n→L) :
    wedgePrepend k L n (x ⊗ₜ[k] exteriorPower.ιMulti k n v)=
      exteriorPower.ιMulti k (n+1) (Matrix.vecCons x v) := by
  rw [wedgePrepend,TensorProduct.lift.tmul]
  change exteriorPower.alternatingMapLinearEquiv ((exteriorPower.ιMulti k (n+1)).curryLeft x)
    (exteriorPower.ιMulti k n v)=_
  rw [exteriorPower.alternatingMapLinearEquiv_apply_ιMulti,AlternatingMap.curryLeft_apply_apply]

/-- Multiplication part: (1,n) shuffles on the actual tensor product. -/
def unitMul (n:ℕ) : L [⋀^Fin (n+1)]→ₗ[k] K k L n :=
  ((oneAlt k L).domCoprod (exteriorPower.ιMulti k n)).domDomCongr (split1 n)
theorem unitMul_formula (n:ℕ) (v:Fin (n+1)→L) :
    unitMul k L n v =
      ∑ i:Fin (n+1), ((-1:ℤˣ)^i.val) •
        (ι k (v i) ⊗ₜ[k] exteriorPower.ιMulti k n (fun j=>v (i.succAbove j))) := by
  rw [unitMul,shuffle_one_formula]
  simp only [oneAlt_apply]

/-- Bracket part, with the additional minus sign dictated by (28.1). -/
def unitBracket (n:ℕ) : L [⋀^Fin (n+2)]→ₗ[k] K k L (n+1) :=
  -((embedW k L (n+1)).comp (wedgePrepend k L n)).compAlternatingMap
    (((bracketAlt k L).domCoprod (exteriorPower.ιMulti k n)).domDomCongr (split2 n))
theorem unitBracket_formula (n:ℕ) (v:Fin (n+2)→L) :
    unitBracket k L n v =
      ∑ p:Pair n, ((-1:ℤˣ)^((pairFirst p).val+(pairSecond p).val)) •
        ((1:U k L) ⊗ₜ[k] exteriorPower.ιMulti k (n+1)
          (Matrix.vecCons ⁅v (pairFirst p),v (pairSecond p)⁆
            (fun j=>v ((pairFirst p).succAbove ((pairRestIndex p).succAbove j))))) := by
  rw [unitBracket,AlternatingMap.neg_apply,LinearMap.compAlternatingMap_apply,shuffle_two_formula,LinearMap.comp_apply]
  simp only [map_sum]
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro p _
  simp only [Units.smul_def,map_zsmul,CETripleAugmentation.bracketAlt,AlternatingMap.coe_mk,
    wedgePrepend_apply,embedW_apply]
  have H:=bracket_sign n p
  apply congrArg (fun r:ℤˣ=>r • ((1:U k L) ⊗ₜ[k] exteriorPower.ιMulti k (n+1)
     (Matrix.vecCons ⁅v (pairFirst p),v (pairSecond p)⁆
       (fun j=>v ((pairFirst p).succAbove ((pairRestIndex p).succAbove j)))))) at H
  simpa [mul_smul,Units.neg_smul,Units.smul_def] using H

/-- Alternating map at coefficient 1, including the q=1 case where
there are no bracket terms. -/
def unitDiff (n:ℕ) : L [⋀^Fin (n+1)]→ₗ[k] K k L n :=
  match n with
  | 0 => unitMul k L 0
  | m+1 => unitMul k L (m+1)+unitBracket k L m

def unitD (n:ℕ) : W k L (n+1) →ₗ[k] K k L n :=
  exteriorPower.alternatingMapLinearEquiv (unitDiff k L n)
theorem unitD_wedge (n:ℕ) (v:Fin (n+1)→L) :
    unitD k L n (exteriorPower.ιMulti k (n+1) v)=unitDiff k L n v :=
  exteriorPower.alternatingMapLinearEquiv_apply_ιMulti _ _

/-- The actual left-UEA-linear extension of the alternating map, on
the genuine tensor/exterior chain groups. -/
def dBilinear (n:ℕ) : U k L →ₗ[k] W k L (n+1) →ₗ[k] K k L n :=
  LinearMap.mk₂ k (fun a v=>mulTensor k L a n (unitD k L n v))
    (fun a b v=>by dsimp only;rw [mulTensor_add];rfl)
    (fun r a v=>by dsimp only;rw [mulTensor_smul];rfl)
    (fun a u v=>by dsimp only;rw [map_add,map_add])
    (fun a r v=>by dsimp only;rw [map_smul,map_smul])
def d (n:ℕ) : K k L (n+1) →ₗ[k] K k L n := TensorProduct.lift (dBilinear k L n)
theorem d_tmul (n:ℕ) (a:U k L) (v:W k L (n+1)) :
    d k L n (a ⊗ₜ[k] v)=mulTensor k L a n (unitD k L n v) := by
  exact TensorProduct.lift.tmul (f':=dBilinear k L n) a v
theorem d_wedge (n:ℕ) (a:U k L) (v:Fin (n+1)→L) :
    d k L n (a ⊗ₜ[k] exteriorPower.ιMulti k (n+1) v)=
      mulTensor k L a n (unitDiff k L n v) := by
  rw [d_tmul,unitD_wedge]
end Differential

section Naturality
variable (k G H : Type*) [Field k] [LieRing G] [LieAlgebra k G] [LieRing H] [LieAlgebra k H]
variable (F:G →ₗ⁅k⁆ H)

/-- The algebra map induced by an actual Lie homomorphism, by the
universal property of the actual UEA. -/
def Umap : U k G →ₐ[k] U k H :=
  UniversalEnvelopingAlgebra.lift k ((ι k).comp F)
theorem Umap_ι (x:G) : Umap k G H F (ι k x)=ι k (F x) := by
  exact UniversalEnvelopingAlgebra.lift_ι_apply k _ x

def exteriorMap (q:ℕ) : W k G q →ₗ[k] W k H q :=
  exteriorPower.map q F.toLinearMap
theorem exteriorMap_wedge (q:ℕ) (v:Fin q→G) :
    exteriorMap k G H F q (exteriorPower.ιMulti k q v)=
      exteriorPower.ιMulti k q (fun i=>F (v i)) :=
  exteriorPower.map_apply_ιMulti _ _

/-- The actual family U(F) tensor Λ^q(F) of linear maps. -/
def CEmap (q:ℕ) : K k G q →ₗ[k] K k H q :=
  TensorProduct.map (Umap k G H F).toLinearMap (exteriorMap k G H F q)
theorem CEmap_tmul (q:ℕ) (a:U k G) (u:W k G q) :
    CEmap k G H F q (a ⊗ₜ[k] u)=Umap k G H F a ⊗ₜ[k] exteriorMap k G H F q u :=
  TensorProduct.map_tmul _ _ _ _
theorem CEmap_wedge (q:ℕ) (a:U k G) (v:Fin q→G) :
    CEmap k G H F q (a ⊗ₜ[k] exteriorPower.ιMulti k q v)=
      Umap k G H F a ⊗ₜ[k] exteriorPower.ιMulti k q (fun i=>F (v i)) := by
  rw [CEmap_tmul,exteriorMap_wedge]

/-- Compatibility with restriction of left scalars along U(F), on
all actual tensors and not just generators. -/
theorem CEmap_action (q:ℕ) (a:U k G) :
    (CEmap k G H F q).comp (mulTensor k G a q)=
      (mulTensor k H (Umap k G H F a) q).comp (CEmap k G H F q) := by
  apply TensorProduct.ext'
  intro b u
  simp only [LinearMap.comp_apply,mulTensor_tmul,CEmap_tmul,map_mul]

theorem unitMul_natural (n:ℕ) (v:Fin (n+1)→G) :
    CEmap k G H F n (unitMul k G n v)=unitMul k H n (fun i=>F (v i)) := by
  rw [unitMul_formula,unitMul_formula,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Units.smul_def,map_zsmul,CEmap_wedge,Umap_ι]
theorem vecCons_natural (n:ℕ) (a:G) (v:Fin n→G) :
    (fun i=>F (Matrix.vecCons a v i))=Matrix.vecCons (F a) (fun i=>F (v i)) := by
  funext i
  cases i using Fin.cases <;> rfl

theorem unitBracket_natural (n:ℕ) (v:Fin (n+2)→G) :
    CEmap k G H F (n+1) (unitBracket k G n v)=unitBracket k H n (fun i=>F (v i)) := by
  rw [unitBracket_formula,unitBracket_formula,map_sum]
  apply Finset.sum_congr rfl
  intro p _
  simp only [Units.smul_def,map_zsmul,CEmap_wedge,map_one,vecCons_natural,LieHom.map_lie]

theorem unitDiff_natural (n:ℕ) (v:Fin (n+1)→G) :
    CEmap k G H F n (unitDiff k G n v)=unitDiff k H n (fun i=>F (v i)) := by
  cases n
  · exact unitMul_natural k G H F 0 v
  · rename_i n
    change CEmap k G H F (n+1) (unitMul k G (n+1) v+unitBracket k G n v)=_
    rw [map_add,unitMul_natural,unitBracket_natural]
    rfl

theorem unitD_natural (n:ℕ) :
    (CEmap k G H F n).comp (unitD k G n)=
      (unitD k H n).comp (exteriorMap k G H F (n+1)) := by
  apply exteriorPower.linearMap_ext
  ext v
  change CEmap k G H F n (unitD k G n (exteriorPower.ιMulti k (n+1) v))=
    unitD k H n (exteriorMap k G H F (n+1) (exteriorPower.ιMulti k (n+1) v))
  rw [unitD_wedge,exteriorMap_wedge,unitD_wedge,unitDiff_natural]

/-- The chain-naturality equation for actual UEA/exterior CE differentials
in every degree, not a conditional equality for a hypothetical map. -/
theorem differential_naturality (n:ℕ) :
    (CEmap k G H F n).comp (d k G n)=(d k H n).comp (CEmap k G H F (n+1)) := by
  apply TensorProduct.ext'
  intro a v
  simp only [LinearMap.comp_apply,d_tmul,CEmap_tmul]
  have H1:=LinearMap.congr_fun (CEmap_action k G H F n a) (unitD k G n v)
  change CEmap k G H F n (mulTensor k G a n (unitD k G n v))=
    mulTensor k H (Umap k G H F a) n (CEmap k G H F n (unitD k G n v)) at H1
  rw [H1]
  have H2:=LinearMap.congr_fun (unitD_natural k G H F n) v
  change CEmap k G H F n (unitD k G n v)=unitD k H n (exteriorMap k G H F (n+1) v) at H2
  rw [H2]

theorem eps_natural : (eps k H).comp (Umap k G H F)=eps k G := by
  apply UniversalEnvelopingAlgebra.hom_ext
  ext x
  change eps k H (Umap k G H F (ι k x))=eps k G (ι k x)
  rw [Umap_ι,eps_ι,eps_ι]

end Naturality

section FormulaAndAugmentation
variable (k L:Type*) [Field k] [LieRing L] [LieAlgebra k L]

/-- The whole signed textbook formula (28.1) on true decomposable
exterior powers with arbitrary UEA coefficient. -/
theorem d_succ_formula (n:ℕ) (a:U k L) (v:Fin (n+2)→L) :
    d k L (n+1) (a ⊗ₜ[k] exteriorPower.ιMulti k (n+2) v)=
      (∑ i:Fin (n+2), ((-1:ℤˣ)^i.val) •
        ((a*ι k (v i)) ⊗ₜ[k] exteriorPower.ιMulti k (n+1) (fun j=>v (i.succAbove j))))+
      (∑ p:Pair n, ((-1:ℤˣ)^((pairFirst p).val+(pairSecond p).val)) •
        (a ⊗ₜ[k] exteriorPower.ιMulti k (n+1)
          (Matrix.vecCons ⁅v (pairFirst p),v (pairSecond p)⁆
            (fun j=>v ((pairFirst p).succAbove ((pairRestIndex p).succAbove j)))))) := by
  rw [d_wedge]
  change mulTensor k L a (n+1) (unitMul k L (n+1) v+unitBracket k L n v)=_
  rw [unitMul_formula,unitBracket_formula,map_add,map_sum,map_sum]
  simp only [Units.smul_def,map_zsmul,mulTensor_tmul,mul_one]

theorem d_one_formula (a:U k L) (v:Fin 1→L) :
    d k L 0 (a ⊗ₜ[k] exteriorPower.ιMulti k 1 v)=
      (a*ι k (v 0)) ⊗ₜ[k] exteriorPower.ιMulti k 0 (fun j=>v ((0:Fin 1).succAbove j)) := by
  rw [d_wedge]
  change mulTensor k L a 0 (unitMul k L 0 v)=_
  rw [unitMul_formula,Fin.sum_univ_one]
  simp [mulTensor_tmul]

/-- Degree zero is really U⊗Λ⁰, identified with U by the scalar unit;
the augmentation is the genuine trivial-character algebra map. -/
def augmentation : K k L 0 →ₗ[k] k :=
  (exteriorPower.zeroEquiv k L).toLinearMap.comp
    (MathLibrary.HomologicalAlgebra.CETripleAugmentation.augEval k L 0)
theorem augmentation_tmul (a:U k L) (u:W k L 0) :
    augmentation k L (a ⊗ₜ[k] u)=eps k L a * exteriorPower.zeroEquiv k L u := by
  simp [augmentation,MathLibrary.HomologicalAlgebra.CETripleAugmentation.augEval_tmul,smul_eq_mul]
theorem augmentation_wedge (a:U k L) (v:Fin 0→L) :
    augmentation k L (a ⊗ₜ[k] exteriorPower.ιMulti k 0 v)=eps k L a := by
  rw [augmentation_tmul,exteriorPower.zeroEquiv_ιMulti,mul_one]
theorem augmentation_after_d : (augmentation k L).comp (d k L 0)=0 := by
  apply TensorProduct.ext'
  intro a u
  have He :
      ((((augmentation k L).comp (d k L 0))).comp (TensorProduct.mk k (U k L) (W k L 1) a))=0 := by
    apply exteriorPower.linearMap_ext
    ext v
    change augmentation k L (d k L 0 (a ⊗ₜ[k] exteriorPower.ιMulti k 1 v))=0
    rw [d_one_formula,augmentation_wedge,map_mul,eps_ι,mul_zero]
  exact LinearMap.congr_fun He u
theorem augmentation_surj : Function.Surjective (augmentation k L) := by
  intro r
  refine ⟨algebraMap k (U k L) r ⊗ₜ[k] exteriorPower.ιMulti k 0 (fun i=>Fin.elim0 i),?_⟩
  rw [augmentation_wedge,AlgHom.commutes]
  rfl

end FormulaAndAugmentation

section AugmentedNaturality
variable (k G H:Type*) [Field k] [LieRing G] [LieAlgebra k G] [LieRing H] [LieAlgebra k H]
variable (F:G →ₗ⁅k⁆ H)

theorem zeroEquiv_natural :
    (exteriorPower.zeroEquiv k H).toLinearMap.comp (exteriorMap k G H F 0)=
      (exteriorPower.zeroEquiv k G).toLinearMap := by
  apply exteriorPower.linearMap_ext
  ext v
  change exteriorPower.zeroEquiv k H (exteriorMap k G H F 0 (exteriorPower.ιMulti k 0 v))=
    exteriorPower.zeroEquiv k G (exteriorPower.ιMulti k 0 v)
  rw [exteriorMap_wedge,exteriorPower.zeroEquiv_ιMulti,exteriorPower.zeroEquiv_ιMulti]
theorem augmentation_natural :
    (augmentation k H).comp (CEmap k G H F 0)=augmentation k G := by
  apply TensorProduct.ext'
  intro a u
  simp only [LinearMap.comp_apply,CEmap_tmul,augmentation_tmul]
  have he:=congrArg (fun g:U k G→ₐ[k] k=>g a) (eps_natural k G H F)
  change eps k H (Umap k G H F a)=eps k G a at he
  have hw:=LinearMap.congr_fun (zeroEquiv_natural k G H F) u
  change exteriorPower.zeroEquiv k H (exteriorMap k G H F 0 u)=exteriorPower.zeroEquiv k G u at hw
  rw [he,hw]

variable (J:Type*) [LieRing J] [LieAlgebra k J] (P:H→ₗ⁅k⁆ J)
theorem Umap_comp :
    (Umap k H J P).comp (Umap k G H F)=Umap k G J (P.comp F) := by
  apply UniversalEnvelopingAlgebra.hom_ext
  ext x
  change Umap k H J P (Umap k G H F (ι k x))=Umap k G J (P.comp F) (ι k x)
  rw [Umap_ι,Umap_ι,Umap_ι]
  rfl
theorem exteriorMap_comp (q:ℕ) :
    (exteriorMap k H J P q).comp (exteriorMap k G H F q)=exteriorMap k G J (P.comp F) q :=
  (exteriorPower.map_comp (n:=q) F.toLinearMap P.toLinearMap).symm

theorem CEmap_comp (q:ℕ) :
    (CEmap k H J P q).comp (CEmap k G H F q)=CEmap k G J (P.comp F) q := by
  apply TensorProduct.ext'
  intro a u
  simp only [LinearMap.comp_apply,CEmap_tmul]
  have ha:=congrArg (fun g:U k G→ₐ[k] U k J=>g a) (Umap_comp k G H F J P)
  change Umap k H J P (Umap k G H F a)=Umap k G J (P.comp F) a at ha
  have hu:=LinearMap.congr_fun (exteriorMap_comp k G H F J P q) u
  change exteriorMap k H J P q (exteriorMap k G H F q u)=exteriorMap k G J (P.comp F) q u at hu
  rw [ha,hu]

/-- All of the exact requested naturality properties are unconditional
theorems about the actually constructed differentials. No invertibility
hypothesis on F is used. -/
theorem full_naturality :
    (∀ n:ℕ,(CEmap k G H F n).comp (d k G n)=(d k H n).comp (CEmap k G H F (n+1))) ∧
    (augmentation k H).comp (CEmap k G H F 0)=augmentation k G ∧
    (∀ (n:ℕ) (a:U k G),(CEmap k G H F n).comp (mulTensor k G a n)=
       (mulTensor k H (Umap k G H F a) n).comp (CEmap k G H F n)) :=
  ⟨differential_naturality k G H F,augmentation_natural k G H F,CEmap_action k G H F⟩

end AugmentedNaturality
section Compatibility
/-- Exactly the three increasing pairs of a three-entry tuple. -/
def triplePairFn : Fin 3 → Pair 1 := ![⟨(0,0),by decide⟩,⟨(0,1),by decide⟩,⟨(1,1),by decide⟩]
def triplePairs : Fin 3 ≃ Pair 1 := Equiv.ofBijective triplePairFn (by decide)

variable (k L:Type*) [Field k] [LieRing L] [LieAlgebra k L]
open MathLibrary.HomologicalAlgebra.CETripleAugmentation (wedge)

theorem triple_mul_formula (a:U k L) (x y z:L) :
    (∑ i:Fin 3, ((-1:ℤˣ)^i.val) •
      ((a*ι k (![x,y,z] i)) ⊗ₜ[k] exteriorPower.ιMulti k 2
        (fun j=> ![x,y,z] (i.succAbove j)))) =
      ((a*ι k x) ⊗ₜ[k] wedge k L y z) -
      ((a*ι k y) ⊗ₜ[k] wedge k L x z) +
      ((a*ι k z) ⊗ₜ[k] wedge k L x y) := by
  let f : Fin 3 → K k L 2 := fun i=>((-1:ℤˣ)^i.val) •
    ((a*ι k (![x,y,z] i)) ⊗ₜ[k] exteriorPower.ιMulti k 2
      (fun j=> ![x,y,z] (i.succAbove j)))
  change (∑ i,f i)=_
  have hv0 : (fun j:Fin 2=> ![x,y,z] ((0:Fin 3).succAbove j))=![y,z] := by funext j; fin_cases j <;> rfl
  have hv1 : (fun j:Fin 2=> ![x,y,z] ((1:Fin 3).succAbove j))=![x,z] := by funext j; fin_cases j <;> rfl
  have hv2 : (fun j:Fin 2=> ![x,y,z] ((2:Fin 3).succAbove j))=![x,y] := by funext j; fin_cases j <;> rfl
  have h0 : f 0=((a*ι k x) ⊗ₜ[k] wedge k L y z) := by
    change ((-1:ℤˣ)^(0:ℕ)) • ((a*ι k x) ⊗ₜ[k] exteriorPower.ιMulti k 2
      (fun j=> ![x,y,z] ((0:Fin 3).succAbove j)))=_
    rw [hv0,show (-1:ℤˣ)^(0:ℕ)=1 by decide,one_smul]
    rfl
  have h1 : f 1= -((a*ι k y) ⊗ₜ[k] wedge k L x z) := by
    change ((-1:ℤˣ)^(1:ℕ)) • ((a*ι k y) ⊗ₜ[k] exteriorPower.ιMulti k 2
      (fun j=> ![x,y,z] ((1:Fin 3).succAbove j)))=_
    rw [hv1,show (-1:ℤˣ)^(1:ℕ)= -1 by decide,Units.neg_smul,one_smul]
    rfl
  have h2 : f 2=((a*ι k z) ⊗ₜ[k] wedge k L x y) := by
    change ((-1:ℤˣ)^(2:ℕ)) • ((a*ι k z) ⊗ₜ[k] exteriorPower.ιMulti k 2
      (fun j=> ![x,y,z] ((2:Fin 3).succAbove j)))=_
    rw [hv2,show (-1:ℤˣ)^(2:ℕ)=1 by decide,one_smul]
    rfl
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_one]
  change f 0+(f 1+f 2)=_
  rw [h0,h1,h2]
  abel

theorem triple_bracket_formula (a:U k L) (x y z:L) :
    (∑ p:Pair 1, ((-1:ℤˣ)^((pairFirst p).val+(pairSecond p).val)) •
      (a ⊗ₜ[k] exteriorPower.ιMulti k 2
        (Matrix.vecCons ⁅![x,y,z] (pairFirst p),![x,y,z] (pairSecond p)⁆
          (fun j=> ![x,y,z] ((pairFirst p).succAbove ((pairRestIndex p).succAbove j)))))) =
      -(a ⊗ₜ[k] wedge k L ⁅x,y⁆ z) +
      (a ⊗ₜ[k] wedge k L ⁅x,z⁆ y) -
      (a ⊗ₜ[k] wedge k L ⁅y,z⁆ x) := by
  let f : Pair 1 → K k L 2 := fun p=> ((-1:ℤˣ)^((pairFirst p).val+(pairSecond p).val)) •
      (a ⊗ₜ[k] exteriorPower.ιMulti k 2
        (Matrix.vecCons ⁅![x,y,z] (pairFirst p),![x,y,z] (pairSecond p)⁆
          (fun j=> ![x,y,z] ((pairFirst p).succAbove ((pairRestIndex p).succAbove j)))))
  change (∑ p,f p)=_
  rw [← Fintype.sum_equiv triplePairs (fun i=>f (triplePairs i)) f (fun _=>rfl)]
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_one]
  change ((-1:ℤˣ)^(1:ℕ)) • (a ⊗ₜ[k] exteriorPower.ιMulti k 2 ![⁅x,y⁆,z])+
    (((-1:ℤˣ)^(2:ℕ)) • (a ⊗ₜ[k] exteriorPower.ιMulti k 2 ![⁅x,z⁆,y])+
      ((-1:ℤˣ)^(3:ℕ)) • (a ⊗ₜ[k] exteriorPower.ιMulti k 2 ![⁅y,z⁆,x])) =_
  rw [show (-1:ℤˣ)^(1:ℕ)= -1 by decide,show (-1:ℤˣ)^(2:ℕ)=1 by decide,show (-1:ℤˣ)^(3:ℕ)= -1 by decide,
    Units.neg_smul,one_smul,one_smul,Units.neg_smul,one_smul]
  simp only [wedge,sub_eq_add_neg,add_assoc]

/-- Exact compatibility with the already released degree-three differential
on all tensor products of the exterior generators, which span the chain group. -/
theorem degree_three_compatible (a:U k L) (x y z:L) :
    d k L 2 (a ⊗ₜ[k] exteriorPower.ιMulti k 3 ![x,y,z])=
      MathLibrary.HomologicalAlgebra.CETripleAugmentation.d3 k L (a ⊗ₜ[k] exteriorPower.ιMulti k 3 ![x,y,z]) := by
  rw [d_succ_formula,triple_mul_formula,triple_bracket_formula,
    MathLibrary.HomologicalAlgebra.CETripleAugmentation.d3_six_terms]
  abel

end Compatibility

end
end MathLibrary.HomologicalAlgebra.CENaturality
