import MathLibrary.AnalyticCombinatorics.FourLabelCycleDeletion
import Mathlib.GroupTheory.Perm.Centralizer
import Mathlib.Data.Fintype.Powerset

namespace MathLibrary.AnalyticCombinatorics
open Finset Set Equiv
open scoped Classical
noncomputable section

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Actual orbit of the distinguished label, including a singleton when fixed. Math Workspace anchor: h-4e2edda24686b944 -/
def readCycleSet (σ : Perm α) (a : α) : Finset α :=
  univ.filter (σ.SameCycle a)

/-- Math Workspace anchor: h-4e2edda24686b944 -/
def readCycleLength (σ : Perm α) (a : α) : ℕ :=
  (readCycleSet σ a).card

/-- Math Workspace anchor: h-4e2edda24686b944 -/
theorem readCycleSet_mem (σ : Perm α) (a b : α) :
    b∈readCycleSet σ a ↔ σ.SameCycle a b := by
  simp [readCycleSet]

/-- Math Workspace anchor: h-4e2edda24686b944 -/
theorem readCycleSet_self (σ : Perm α) (a : α) : a∈readCycleSet σ a :=
  (readCycleSet_mem σ a a).mpr (Perm.SameCycle.refl σ a)

/-- Math Workspace anchor: h-4e2edda24686b944 -/
theorem readCycleLength_pos (σ : Perm α) (a : α) : 0<readCycleLength σ a :=
  card_pos.mpr ⟨a,readCycleSet_self σ a⟩

/-- Math Workspace anchor: h-4e2edda24686b944 -/
theorem readCycleLength_le (σ : Perm α) (a : α) : readCycleLength σ a≤Fintype.card α :=
  card_le_univ _

/-- Math Workspace anchor: h-4e2edda24686b944 -/
theorem readCycleSet_invariant (σ : Perm α) (a b : α) :
    σ b∈readCycleSet σ a ↔ b∈readCycleSet σ a := by
  simp only [readCycleSet_mem,Perm.sameCycle_apply_right]

/-- A true cycle on its full finite label type, rooted at a given label.
This definition includes the one-label identity cycle. Math Workspace anchor: h-4e2edda24686b944 -/
abbrev FullRootCycle (a : α) := {c : Perm α // ∀ b, c.SameCycle a b}

/-- Math Workspace anchor: h-4e2edda24686b944 -/
theorem fullRootCycle_type (a : α) (σ : Perm α) (hm : 2≤Fintype.card α) :
    (∀ b,σ.SameCycle a b) ↔ σ.cycleType={(Fintype.card α)} := by
  constructor
  · intro h
    have hna : σ a≠a := by
      intro ha
      have hsub : Subsingleton α := ⟨fun x y=>
        ((h x).eq_of_left ha).symm.trans ((h y).eq_of_left ha)⟩
      have hle:=Fintype.card_le_one_iff_subsingleton.mpr hsub
      omega
    have hcy : σ.IsCycle := ⟨a,hna,fun b _=>h b⟩
    have hs : σ.support=Finset.univ := by
      apply Finset.eq_univ_of_forall
      intro b
      exact Perm.mem_support.mpr (fun hb=>hna ((h b).apply_eq_self_iff.mpr hb))
    rw [hcy.cycleType,hs,card_univ]
  · intro h b
    have hcy : σ.IsCycle := Perm.card_cycleType_eq_one.mp (by rw [h]; simp)
    have hc : σ.support.card=Fintype.card α := by
      rw [←Perm.sum_cycleType,h,Multiset.sum_singleton]
    have hs := eq_univ_of_card _ hc
    apply hcy.sameCycle
    · exact Perm.mem_support.mp (by rw [hs]; simp)
    · exact Perm.mem_support.mp (by rw [hs]; simp)

/-- Math Workspace anchor: h-4e2edda24686b944 -/
theorem fullRootCycle_card (a : α) :
    Fintype.card (FullRootCycle a)=(Fintype.card α-1).factorial := by
  have hpos : 0<Fintype.card α := Fintype.card_pos_iff.mpr ⟨a⟩
  by_cases h1 : Fintype.card α=1
  · have hs : Subsingleton α := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    let c : FullRootCycle a := ⟨1,fun b=>Perm.sameCycle_one.mpr (hs.elim a b)⟩
    have hu : ∀ x : FullRootCycle a,x=c := by
      intro x
      apply Subtype.ext
      apply Equiv.ext
      intro b
      exact hs.elim _ _
    rw [Fintype.card_eq_one_iff.mpr ⟨c,hu⟩,h1]
    norm_num
  · have hm : 2≤Fintype.card α := by omega
    calc
      _ = (univ.filter (fun σ : Perm α=>σ.cycleType={(Fintype.card α)})).card := by
        rw [Fintype.card_subtype]
        congr 1
        ext σ
        simp [fullRootCycle_type a σ hm]
      _ = _ := by
        rw [Perm.card_of_cycleType_singleton hm le_rfl,Nat.choose_self,mul_one]

/-- Actual possible orbit label sets of the stipulated length. Math Workspace anchor: h-4e2edda24686b944 -/
abbrev ReadCycleSubset (a : α) (l : ℕ) :=
  {S : Finset α // a∈S ∧ S.card=l}

/-- Math Workspace anchor: h-4e2edda24686b944 -/
abbrev ReadCycleOtherSubset (a : α) (l : ℕ) :=
  {S : Finset α // S∈(univ.erase a).powersetCard (l-1)}

/-- Math Workspace anchor: h-4e2edda24686b944 -/
def readCycleSubsetEquiv (a : α) (l : ℕ) (hl : 0<l) :
    ReadCycleSubset a l ≃ ReadCycleOtherSubset a l where
  toFun S:=⟨S.val.erase a,by
    rw [mem_powersetCard]
    constructor
    · intro x hx
      exact mem_erase.mpr ⟨(mem_erase.mp hx).1,mem_univ x⟩
    · rw [card_erase_of_mem S.prop.1,S.prop.2]⟩
  invFun T:=⟨insert a T.val,by
    obtain ⟨hsub,hcard⟩:=mem_powersetCard.mp T.prop
    have hna : a∉T.val := fun h=>(mem_erase.mp (hsub h)).1 rfl
    exact ⟨mem_insert_self _ _,by rw [card_insert_of_notMem hna,hcard]; omega⟩⟩
  left_inv S:=by apply Subtype.ext; exact insert_erase S.prop.1
  right_inv T:=by
    apply Subtype.ext
    have hna : a∉T.val := fun h=>(mem_erase.mp ((mem_powersetCard.mp T.prop).1 h)).1 rfl
    exact erase_insert hna

/-- Math Workspace anchor: h-4e2edda24686b944 -/
theorem readCycleSubset_card (a : α) (l : ℕ) (hl : 0<l) :
    Fintype.card (ReadCycleSubset a l)=Nat.choose (Fintype.card α-1) (l-1) := by
  rw [Fintype.card_congr (readCycleSubsetEquiv a l hl)]
  change Fintype.card (((univ.erase a).powersetCard (l-1)):Finset (Finset α))=_
  rw [Fintype.card_coe,card_powersetCard,card_erase_of_mem (mem_univ a),card_univ]

/-- Math Workspace anchor: h-4e2edda24686b944 -/
abbrev ReadCycleFiber (a : α) (l : ℕ) := {σ : Perm α // readCycleLength σ a=l}

/-- Math Workspace anchor: h-4e2edda24686b944 -/
abbrev ReadCycleData (a : α) (l : ℕ) :=
  Σ S : ReadCycleSubset a l,
    FullRootCycle (⟨a,S.prop.1⟩ : S.val) × Perm {x // x∉S.val}

/-- Actual restoration of a cycle and any permutation of its complement. Math Workspace anchor: h-4e2edda24686b944 -/
def assembleReadCycle {a : α} {l : ℕ} (d : ReadCycleData a l) : Perm α :=
  d.2.1.val.subtypeCongr d.2.2

omit [Fintype α] in
/-- Math Workspace anchor: h-4e2edda24686b944 -/
theorem assembleReadCycle_invariant {a : α} {l : ℕ} (d : ReadCycleData a l) (x : α) :
    assembleReadCycle d x∈d.1.val ↔ x∈d.1.val := by
  exact cycleCompletion_invariant (fun x=>x∈d.1.val) d.2.1.val
    ⟨assembleReadCycle d,fun y=>Perm.subtypeCongr.left_apply_subtype _ _ y⟩ x

omit [Fintype α] in
/-- Math Workspace anchor: h-4e2edda24686b944 -/
theorem assembleReadCycle_restriction {a : α} {l : ℕ} (d : ReadCycleData a l) :
    (assembleReadCycle d).subtypePerm (assembleReadCycle_invariant d)=d.2.1.val := by
  apply Equiv.ext
  intro x
  apply Subtype.ext
  exact Perm.subtypeCongr.left_apply_subtype _ _ x

/-- Math Workspace anchor: h-4e2edda24686b944 -/
theorem assembleReadCycle_orbit {a : α} {l : ℕ} (d : ReadCycleData a l) :
    readCycleSet (assembleReadCycle d) a=d.1.val := by
  ext b
  rw [readCycleSet_mem]
  constructor
  · rintro ⟨i,hi⟩
    have he : ((((assembleReadCycle d).subtypePerm (assembleReadCycle_invariant d))^i)
        (⟨a,d.1.prop.1⟩ : d.1.val) : α)=((assembleReadCycle d)^i) a := by
      simp only [Perm.subtypePerm_zpow,Perm.subtypePerm_apply]
    rw [hi] at he
    exact he ▸ (((assembleReadCycle d).subtypePerm (assembleReadCycle_invariant d)^i)
      (⟨a,d.1.prop.1⟩ : d.1.val)).prop
  · intro hb
    have hh := d.2.1.prop (⟨b,hb⟩ : d.1.val)
    rw [←assembleReadCycle_restriction d] at hh
    exact Perm.sameCycle_subtypePerm.mp hh

/-- Math Workspace anchor: h-4e2edda24686b944 -/
def assembleReadCycleFiber {a : α} {l : ℕ} (d : ReadCycleData a l) : ReadCycleFiber a l :=
  ⟨assembleReadCycle d,by rw [readCycleLength,assembleReadCycle_orbit]; exact d.1.prop.2⟩

/-- Math Workspace anchor: h-4e2edda24686b944 -/
theorem assembleReadCycle_injective (a : α) (l : ℕ) :
    Function.Injective (assembleReadCycleFiber (a:=a) (l:=l)) := by
  rintro ⟨S,c,d⟩ ⟨T,c',d'⟩ h
  have he : assembleReadCycle (⟨S,c,d⟩ : ReadCycleData a l)=
      assembleReadCycle (⟨T,c',d'⟩ : ReadCycleData a l) := congrArg Subtype.val h
  have hST : S.val=T.val := by
    rw [←assembleReadCycle_orbit (⟨S,c,d⟩ : ReadCycleData a l),
      ←assembleReadCycle_orbit (⟨T,c',d'⟩ : ReadCycleData a l),he]
  have hS : S=T := Subtype.ext hST
  subst T
  have hc : c=c' := by
    apply Subtype.ext
    apply Equiv.ext
    intro x
    apply Subtype.ext
    have hx:=congrArg (fun f : Perm α=>f x.val) he
    simpa [assembleReadCycle] using hx
  have hd : d=d' := by
    apply Equiv.ext
    intro x
    apply Subtype.ext
    have hx:=congrArg (fun f : Perm α=>f x.val) he
    simpa [assembleReadCycle] using hx
  subst c'
  subst d'
  rfl

/-- Math Workspace anchor: h-4e2edda24686b944 -/
theorem assembleReadCycle_surjective (a : α) (l : ℕ) :
    Function.Surjective (assembleReadCycleFiber (a:=a) (l:=l)) := by
  intro σ
  let S : ReadCycleSubset a l := ⟨readCycleSet σ.val a,readCycleSet_self σ.val a,σ.prop⟩
  let c : Perm S.val := σ.val.subtypePerm (readCycleSet_invariant σ.val a)
  let d : Perm {x // x∉S.val} := σ.val.subtypePerm
    (fun x=>not_congr (readCycleSet_invariant σ.val a x))
  have hc : ∀ b : S.val,c.SameCycle (⟨a,S.prop.1⟩ : S.val) b := by
    intro b
    apply Perm.sameCycle_subtypePerm.mpr
    exact (readCycleSet_mem σ.val a b.val).mp b.prop
  refine ⟨⟨S,⟨c,hc⟩,d⟩,?_⟩
  apply Subtype.ext
  apply Equiv.ext
  intro x
  change c.subtypeCongr d x=σ.val x
  by_cases hx : x∈S.val
  · rw [Perm.subtypeCongr.left_apply c d hx]
    rfl
  · rw [Perm.subtypeCongr.right_apply c d hx]
    rfl

/-- Math Workspace anchor: h-4e2edda24686b944 -/
def readCycleFiberEquiv (a : α) (l : ℕ) :
    ReadCycleData a l ≃ ReadCycleFiber a l :=
  Equiv.ofBijective _ ⟨assembleReadCycle_injective a l,assembleReadCycle_surjective a l⟩

/-- Math Workspace anchor: h-4e2edda24686b944 -/
theorem readCycleData_card (a : α) (l : ℕ) (hl : 0<l) :
    Fintype.card (ReadCycleData a l)=Nat.choose (Fintype.card α-1) (l-1)*
      (l-1).factorial*(Fintype.card α-l).factorial := by
  rw [Fintype.card_sigma]
  calc
    _ = ∑ _ : ReadCycleSubset a l,(l-1).factorial*(Fintype.card α-l).factorial := by
      apply sum_congr rfl
      intro S _
      rw [Fintype.card_prod,fullRootCycle_card,Fintype.card_coe,S.prop.2,
        Fintype.card_perm,Fintype.card_subtype_compl]
      rw [show Fintype.card {x : α//x∈S.val}=S.val.card by exact Fintype.card_coe _,
        S.prop.2]
    _ = _ := by simp [readCycleSubset_card a l hl,mul_assoc]

/-- Math Workspace anchor: h-4e2edda24686b944 -/
theorem readCycleFiber_card (a : α) (l : ℕ) (hl : 0<l) (hm : l≤Fintype.card α) :
    Fintype.card (ReadCycleFiber a l)=(Fintype.card α-1).factorial := by
  rw [←Fintype.card_congr (readCycleFiberEquiv a l),readCycleData_card a l hl]
  have h := Nat.choose_mul_factorial_mul_factorial (show l-1≤Fintype.card α-1 by omega)
  rw [show Fintype.card α-1-(l-1)=Fintype.card α-l by omega] at h
  exact h

/-- Actual uniform cycle length for any distinguished label in any nonempty finite label set. Math Workspace anchor: h-4e2edda24686b944 -/
theorem readCycleLength_probability (a : α) (l : ℕ) (hl : 0<l) (hm : l≤Fintype.card α) :
    deletionUniformEvent (fun σ : Perm α=>readCycleLength σ a=l)=1/(Fintype.card α:ℝ) := by
  rw [deletionUniformEvent_card]
  change (Fintype.card (ReadCycleFiber a l):ℝ)/(Fintype.card (Perm α):ℝ)=_
  rw [readCycleFiber_card a l hl hm,Fintype.card_perm]
  have hp : 0<Fintype.card α := by omega
  rw [←Nat.mul_factorial_pred hp.ne']
  push_cast
  have hfac : (((Fintype.card α-1).factorial:ℕ):ℝ)≠0 := by positivity
  have hc : (Fintype.card α:ℝ)≠0 := by exact_mod_cast hp.ne'
  field_simp [hfac,hc]

/-- Every revealed portion (including a union of several complete cycles)
has a genuine nonempty completion fiber. Math Workspace anchor: h-4e2edda24686b944 -/
abbrev readCycleCompletionNonempty (p : α→Prop) [DecidablePred p] (c : Perm {x//p x}) :
    Nonempty (CycleCompletionFiber p c) :=
  ⟨cycleCompletionEquiv p c (1 : Perm {x//¬p x})⟩

/-- Under the exact uniform conditional law on completions, the actual
remaining permutation is uniform: a singleton completion is one of
precisely (remaining-cardinality)! possibilities. Math Workspace anchor: h-4e2edda24686b944 -/
theorem readCycleRemaining_atom_uniform (p : α→Prop) [DecidablePred p] (c : Perm {x//p x})
    (d : Perm {x//¬p x}) :
    letI := readCycleCompletionNonempty p c
    deletionUniformEvent (fun σ : CycleCompletionFiber p c=>cycleCompletionComplement p c σ=d)=
      1/(Fintype.card (Perm {x//¬p x}):ℝ) := by
  letI := readCycleCompletionNonempty p c
  rw [deletionUniformEvent_card,←Fintype.card_congr (cycleCompletionEquiv p c)]
  have hcard : Fintype.card {σ : CycleCompletionFiber p c//cycleCompletionComplement p c σ=d}=1 := by
    apply Fintype.card_eq_one_iff.mpr
    refine ⟨⟨cycleCompletionEquiv p c d,(cycleCompletionEquiv p c).left_inv d⟩,?_⟩
    intro σ
    apply Subtype.ext
    apply (cycleCompletionEquiv p c).symm.injective
    change cycleCompletionComplement p c σ.val = (cycleCompletionEquiv p c).symm (cycleCompletionEquiv p c d)
    rw [Equiv.symm_apply_apply]
    exact σ.prop
  rw [hcard,Nat.cast_one]

/-- The actual next orbit-length law after specifying arbitrary previously
revealed cycles. The remaining nonempty label type and any distinguished
label (in particular its minimum) are genuine, not an assumed count. Math Workspace anchor: h-4e2edda24686b944 -/
theorem readCycleNext_given_revealed (p : α→Prop) [DecidablePred p] (c : Perm {x//p x})
    (a : {x//¬p x}) (l : ℕ) (hl : 0<l) (hm : l≤Fintype.card {x//¬p x}) :
    letI := readCycleCompletionNonempty p c
    deletionUniformEvent (fun σ : CycleCompletionFiber p c=>
      readCycleLength (cycleCompletionComplement p c σ) a=l)=1/(Fintype.card {x//¬p x}:ℝ) := by
  letI := readCycleCompletionNonempty p c
  let e := cycleCompletionEquiv p c
  let ef : {σ : CycleCompletionFiber p c//readCycleLength (cycleCompletionComplement p c σ) a=l}
      ≃ ReadCycleFiber a l := {
    toFun:=fun σ=>⟨e.symm σ.val,σ.prop⟩
    invFun:=fun τ=>⟨e τ.val,by
      change readCycleLength (e.symm (e τ.val)) a = l
      rw [Equiv.symm_apply_apply]
      exact τ.prop⟩
    left_inv:=by intro σ; apply Subtype.ext; exact e.right_inv σ.val
    right_inv:=by intro τ; apply Subtype.ext; exact e.left_inv τ.val }
  rw [deletionUniformEvent_card,Fintype.card_congr ef,←Fintype.card_congr e]
  have hprob:=readCycleLength_probability a l hl hm
  rw [deletionUniformEvent_card] at hprob
  exact hprob

/-- The same law expressed as the actual event-probability ratio in the
original uniform permutation space. Math Workspace anchor: h-4e2edda24686b944 -/
theorem readCycleNext_given_revealed_ratio (p : α→Prop) [DecidablePred p]
    (c : Perm {x//p x}) (a : {x//¬p x}) (l : ℕ) (hl : 0<l)
    (hm : l≤Fintype.card {x//¬p x}) :
    let P : Perm α→Prop := fun σ=>∀ x : {x//p x},σ x.val=(c x).val
    let Q : Perm α→Prop := fun σ=>∃ h : P σ,
      readCycleLength (cycleCompletionComplement p c ⟨σ,h⟩) a=l
    deletionUniformEvent (fun σ=>P σ ∧ Q σ)/deletionUniformEvent P=
      1/(Fintype.card {x//¬p x}:ℝ) := by
  let P : Perm α→Prop := fun σ=>∀ x : {x//p x},σ x.val=(c x).val
  let Q : Perm α→Prop := fun σ=>∃ h : P σ,
    readCycleLength (cycleCompletionComplement p c ⟨σ,h⟩) a=l
  letI : Nonempty {σ//P σ} := readCycleCompletionNonempty p c
  change deletionUniformEvent (fun σ=>P σ ∧ Q σ)/deletionUniformEvent P=_
  rw [deletionUniformConditional_eq_fiber P Q]
  have he : (fun σ : {σ//P σ}=>Q σ.val)=
      (fun σ : CycleCompletionFiber p c=>readCycleLength (cycleCompletionComplement p c σ) a=l) := by
    funext σ
    apply propext
    constructor
    · rintro ⟨h,hh⟩
      exact hh
    · intro h
      exact ⟨σ.prop,h⟩
  rw [he]
  exact readCycleNext_given_revealed p c a l hl hm

end
end MathLibrary.AnalyticCombinatorics
