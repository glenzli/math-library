import MathLibrary.AnalyticCombinatorics.InvolutionSixLabelExercise
import Mathlib.Data.Fintype.BigOperators

namespace MathLibrary.AnalyticCombinatorics
open Finset Equiv
open scoped Classical
noncomputable section

/-- Actual involutions on an arbitrary finite label type. Math Workspace anchor: h-cae73f50706cc9a7 -/
abbrev WeightedInvolution (α : Type*) := {σ : Perm α // σ^2=1}

/-- The true positive real weight is one factor of u for every actual fixed label. Math Workspace anchor: h-cae73f50706cc9a7 -/
def involutionWeight {α : Type} [Fintype α] [DecidableEq α] (u : ℝ)
    (σ : WeightedInvolution α) : ℝ :=
  u ^ Fintype.card (Function.fixedPoints σ.val)

/-- The normalizing sum is over actual involutions, not possible fixed counts. Math Workspace anchor: h-cae73f50706cc9a7 -/
def involutionWeightSum (α : Type) [Fintype α] [DecidableEq α] (u : ℝ) : ℝ :=
  ∑ σ : WeightedInvolution α,involutionWeight u σ

/-- True unnormalized event weight, preserving individual configurations. Math Workspace anchor: h-cae73f50706cc9a7 -/
def involutionEventWeight {α : Type} [Fintype α] [DecidableEq α]
    (u : ℝ) (P : WeightedInvolution α→Prop) [DecidablePred P] : ℝ :=
  ∑ σ : {σ : WeightedInvolution α//P σ},involutionWeight u σ.val

/-- Math Workspace anchor: h-cae73f50706cc9a7 -/
def involutionProbability {α : Type} [Fintype α] [DecidableEq α]
    (u : ℝ) (P : WeightedInvolution α→Prop) [DecidablePred P] : ℝ :=
  involutionEventWeight u P / involutionWeightSum α u

/-- Math Workspace anchor: h-cae73f50706cc9a7 -/
def involutionZreal (n : ℕ) (u : ℝ) : ℝ :=
  (involutionZ n).eval₂ (algebraMap ℚ ℝ) u

/-- Math Workspace anchor: h-cae73f50706cc9a7 -/
theorem involutionWeightSum_pos (α : Type) [Fintype α] [DecidableEq α]
    (u : ℝ) (hu : 0<u) : 0 < involutionWeightSum α u := by
  unfold involutionWeightSum
  exact Finset.sum_pos' (fun σ _=>pow_nonneg hu.le _) ⟨
    (⟨1,by simp⟩ : WeightedInvolution α),Finset.mem_univ _,pow_pos hu _⟩

/-- Relabelling conjugates actual square-one permutations. Math Workspace anchor: h-cae73f50706cc9a7 -/
theorem involution_relabel_square_iff {α β : Type} (e : α≃β) (σ : Perm α) :
    (e.permCongr σ)^2=1 ↔ σ^2=1 := by
  constructor
  · intro h
    apply Equiv.ext
    intro a
    have ha:=congrArg (fun τ : Perm β=>τ (e a)) h
    change e.permCongr σ (e.permCongr σ (e a))=e a at ha
    simpa only [Equiv.permCongr_apply,e.symm_apply_apply,e.apply_eq_iff_eq] using ha
  · intro h
    apply Equiv.ext
    intro b
    let a:=e.symm b
    have hb : b=e a := (e.apply_symm_apply b).symm
    have ha:=congrArg (fun τ : Perm α=>τ a) h
    change σ (σ a)=a at ha
    change e.permCongr σ (e.permCongr σ b)=b
    rw [hb]
    simp only [Equiv.permCongr_apply,e.symm_apply_apply,ha]

/-- Math Workspace anchor: h-cae73f50706cc9a7 -/
def involutionRelabel {α β : Type} (e : α≃β) :
    WeightedInvolution α ≃ WeightedInvolution β :=
  e.permCongr.subtypeEquiv (fun σ=>(involution_relabel_square_iff e σ).symm)

/-- The relabelled fixed points are actually bijective. Math Workspace anchor: h-cae73f50706cc9a7 -/
theorem involution_relabel_fixedCard {α β : Type}
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (e : α≃β) (σ : Perm α) :
    Fintype.card (Function.fixedPoints (e.permCongr σ)) =
      Fintype.card (Function.fixedPoints σ) := by
  symm
  apply Fintype.card_congr
  refine e.subtypeEquiv ?_
  intro x
  change σ x=x ↔ e.permCongr σ (e x)=e x
  simp [Equiv.permCongr_apply]

/-- Math Workspace anchor: h-cae73f50706cc9a7 -/
theorem involution_relabel_weight {α β : Type}
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (e : α≃β) (u : ℝ) (σ : WeightedInvolution α) :
    involutionWeight u (involutionRelabel e σ)=involutionWeight u σ := by
  unfold involutionWeight
  congr 1
  exact involution_relabel_fixedCard e σ.val

/-- Math Workspace anchor: h-cae73f50706cc9a7 -/
theorem involutionWeightSum_fin (n : ℕ) (u : ℝ) :
    involutionWeightSum (Fin n) u=involutionZreal n u := by
  unfold involutionWeightSum involutionZreal involutionZ
  rw [Polynomial.eval₂_finset_sum]
  simp_rw [Polynomial.eval₂_X_pow,cycleProfile_fixedPoints]
  rw [Finset.sum_subtype (p:=fun σ : Perm (Fin n)=>σ^2=1)
    (s:=involutionPerms n) (by intro σ; simp [involutionPerms])]
  rfl

/-- Math Workspace anchor: h-cae73f50706cc9a7 -/
theorem involutionWeightSum_card (α : Type) [Fintype α] [DecidableEq α] (u : ℝ) :
    involutionWeightSum α u=involutionZreal (Fintype.card α) u := by
  rw [←involutionWeightSum_fin]
  unfold involutionWeightSum
  apply Fintype.sum_equiv (involutionRelabel (Fintype.equivFin α))
  intro σ
  exact (involution_relabel_weight (Fintype.equivFin α) u σ).symm

/-- A selected disjoint involution c extends to a square-one permutation
exactly when the actual complement also squares to identity. Math Workspace anchor: h-cae73f50706cc9a7 -/
theorem involution_completion_square {α : Type} (p : α→Prop) [DecidablePred p]
    (c : Perm {x//p x}) (hc : c^2=1) (d : Perm {x//¬p x}) :
    (c.subtypeCongr d)^2=1 ↔ d^2=1 := by
  let e:=c.subtypeCongr d
  have hl (x : {x//p x}) : e x.val=(c x).val :=
    Perm.subtypeCongr.left_apply_subtype c d x
  have hr (x : {x//¬p x}) : e x.val=(d x).val :=
    Perm.subtypeCongr.right_apply_subtype c d x
  change e^2=1 ↔ d^2=1
  constructor
  · intro he
    apply Equiv.ext
    intro x
    have hx:=congrArg (fun σ : Perm α=>σ x.val) he
    change e (e x.val)=x.val at hx
    rw [hr x,hr (d x)] at hx
    exact Subtype.ext hx
  · intro hd
    apply Equiv.ext
    intro x
    change e (e x)=x
    by_cases h : p x
    · let y : {x//p x}:=⟨x,h⟩
      have hy:=congrArg (fun σ : Perm {x//p x}=>σ y) hc
      change c (c y)=y at hy
      change e (e y.val)=y.val
      rw [hl y,hl (c y),hy]
    · let y : {x//¬p x}:=⟨x,h⟩
      have hy:=congrArg (fun σ : Perm {x//¬p x}=>σ y) hd
      change d (d y)=y at hy
      change e (e y.val)=y.val
      rw [hr y,hr (d y),hy]

/-- The deletion/completion is a genuine bijection of involutions with a
prescribed entire selected cycle. Math Workspace anchor: h-cae73f50706cc9a7 -/
def involutionCompletionEquiv {α : Type} (p : α→Prop) [DecidablePred p]
    (c : Perm {x//p x}) (hc : c^2=1) :
    WeightedInvolution {x//¬p x} ≃
      {σ : WeightedInvolution α//∀ x : {x//p x},σ.val x.val=(c x).val} := by
  let e:=cycleCompletionEquiv p c
  have he (d : Perm {x//¬p x}) :
      d^2=1 ↔ (e d).val^2=1 := (involution_completion_square p c hc d).symm
  refine (e.subtypeEquiv (q:=fun d : CycleCompletionFiber p c=>d.val^2=1) he).trans ?_
  exact
    { toFun:=fun s=>⟨⟨s.val.val,s.prop⟩,s.val.prop⟩
      invFun:=fun s=>⟨⟨s.val.val,s.prop⟩,s.val.prop⟩
      left_inv:=fun _=>rfl
      right_inv:=fun _=>rfl }

/-- Every fixed point of the actual extension comes from one of the two
disjoint label subtypes; the inverse explicitly restores the same label. Math Workspace anchor: h-cae73f50706cc9a7 -/
def involutionCompletionFixedEquiv {α : Type} [DecidableEq α]
    (p : α→Prop) [DecidablePred p] (c : Perm {x//p x}) (d : Perm {x//¬p x}) :
    Function.fixedPoints (c.subtypeCongr d) ≃
      Function.fixedPoints c ⊕ Function.fixedPoints d := by
  let e:=c.subtypeCongr d
  have hl (x : {x//p x}) : e x.val=(c x).val :=
    Perm.subtypeCongr.left_apply_subtype c d x
  have hr (x : {x//¬p x}) : e x.val=(d x).val :=
    Perm.subtypeCongr.right_apply_subtype c d x
  exact {
    toFun:=fun x=> if h : p x.val then
      Sum.inl ⟨⟨x.val,h⟩,by
        change c ⟨x.val,h⟩=⟨x.val,h⟩
        apply Subtype.ext
        exact (hl ⟨x.val,h⟩).symm.trans x.prop⟩
      else Sum.inr ⟨⟨x.val,h⟩,by
        change d ⟨x.val,h⟩=⟨x.val,h⟩
        apply Subtype.ext
        exact (hr ⟨x.val,h⟩).symm.trans x.prop⟩
    invFun:=fun y=>match y with
      | Sum.inl x=>⟨x.val.val,(hl x.val).trans (congrArg Subtype.val x.prop)⟩
      | Sum.inr x=>⟨x.val.val,(hr x.val).trans (congrArg Subtype.val x.prop)⟩
    left_inv:=by
      intro x
      by_cases h : p x.val <;> simp [h]
    right_inv:=by
      intro y
      cases y with
      | inl x=>simp [x.val.prop]
      | inr x=>simp [x.val.prop] }

/-- Math Workspace anchor: h-cae73f50706cc9a7 -/
theorem involutionCompletion_weight {α : Type} [Fintype α] [DecidableEq α]
    (p : α→Prop) [DecidablePred p] (c : Perm {x//p x}) (hc : c^2=1)
    (u : ℝ) (d : WeightedInvolution {x//¬p x}) :
    involutionWeight u ((involutionCompletionEquiv p c hc d).val)=
      u^Fintype.card (Function.fixedPoints c)*involutionWeight u d := by
  have he:=Fintype.card_congr (involutionCompletionFixedEquiv p c d.val)
  rw [Fintype.card_sum] at he
  change u^Fintype.card (Function.fixedPoints (c.subtypeCongr d.val))=_
  rw [he,pow_add]
  rfl

/-- Actual fixed-label deletion on the singleton subset. Math Workspace anchor: h-cae73f50706cc9a7 -/
def involutionFixedEquiv {α : Type} [DecidableEq α] (a : α) :
    WeightedInvolution {x : α//x≠a} ≃
      {σ : WeightedInvolution α//σ.val a=a} := by
  refine (involutionCompletionEquiv (fun x=>x=a) 1 (by simp)).trans ?_
  apply Equiv.subtypeEquivRight
  intro σ
  constructor
  · intro h
    simpa using h ⟨a,rfl⟩
  · intro h x
    have hx : x.val=a:=x.prop
    simp [hx,h]

/-- Math Workspace anchor: h-cae73f50706cc9a7 -/
theorem involutionFixed_weight {α : Type} [Fintype α] [DecidableEq α]
    (a : α) (u : ℝ) (d : WeightedInvolution {x : α//x≠a}) :
    involutionWeight u (involutionFixedEquiv a d).val=u*involutionWeight u d := by
  have h := involutionCompletion_weight (fun x : α=>x=a)
    (1:Perm {x : α//x=a}) (by simp) u d
  have hc : Fintype.card (Function.fixedPoints (1 : Perm {x : α//x=a}))=1 := by
    calc
      _ = Fintype.card {x : α//x=a} := Fintype.card_congr
        { toFun:=Subtype.val
          invFun:=fun x=>⟨x,rfl⟩
          left_inv:=fun _=>rfl
          right_inv:=fun _=>rfl }
      _ = 1 := Fintype.card_subtype_eq a
  simp only [←Nat.card_eq_fintype_card] at h hc
  rw [hc,pow_one] at h
  exact h

/-- The actual specified two-element subset, and the transposition of its
two labels as a permutation of that subset. Math Workspace anchor: h-cae73f50706cc9a7 -/
def involutionPairSubset {α : Type} (a b x : α) : Prop := x=a∨x=b

/-- Math Workspace anchor: h-cae73f50706cc9a7 -/
def involutionPairCycle {α : Type} [DecidableEq α] (a b : α) :
    Perm {x//involutionPairSubset a b x} :=
  Equiv.swap ⟨a,Or.inl rfl⟩ ⟨b,Or.inr rfl⟩

/-- Math Workspace anchor: h-cae73f50706cc9a7 -/
theorem involutionPairCycle_square {α : Type} [DecidableEq α] (a b : α) :
    (involutionPairCycle a b)^2=1 := by
  rw [involutionPairCycle,pow_two,Equiv.swap_mul_self]

/-- Math Workspace anchor: h-cae73f50706cc9a7 -/
theorem involutionPairCycle_noFixed {α : Type} [DecidableEq α] (a b : α) (hab : a≠b)
    (x : {x//involutionPairSubset a b x}) : involutionPairCycle a b x≠x := by
  rcases x.prop with h|h
  · have hx : x=⟨a,Or.inl rfl⟩:=Subtype.ext h
    rw [hx,involutionPairCycle,Equiv.swap_apply_left]
    intro he
    exact hab (congrArg Subtype.val he).symm
  · have hx : x=⟨b,Or.inr rfl⟩:=Subtype.ext h
    rw [hx,involutionPairCycle,Equiv.swap_apply_right]
    intro he
    exact hab (congrArg Subtype.val he)

/-- Math Workspace anchor: h-cae73f50706cc9a7 -/
theorem involutionPair_completion_iff {α : Type} [DecidableEq α]
    (a b : α) (σ : WeightedInvolution α) :
    (∀ x : {x//involutionPairSubset a b x},σ.val x.val=(involutionPairCycle a b x).val)
      ↔ σ.val a=b := by
  constructor
  · intro h
    simpa [involutionPairCycle] using h ⟨a,Or.inl rfl⟩
  · intro h x
    have hb:=congrArg (fun τ : Perm α=>τ a) σ.prop
    change σ.val (σ.val a)=a at hb
    rw [h] at hb
    rcases x.prop with hx|hx
    · have hx' : x=⟨a,Or.inl rfl⟩:=Subtype.ext hx
      rw [hx',involutionPairCycle,Equiv.swap_apply_left]
      exact h
    · have hx' : x=⟨b,Or.inr rfl⟩:=Subtype.ext hx
      rw [hx',involutionPairCycle,Equiv.swap_apply_right]
      exact hb

/-- Deleting the whole selected transposition is bijective, including
for any designated second label, not just a particular pair. Math Workspace anchor: h-cae73f50706cc9a7 -/
def involutionPairEquiv {α : Type} [DecidableEq α] (a b : α) :
    WeightedInvolution {x//¬involutionPairSubset a b x} ≃
      {σ : WeightedInvolution α//σ.val a=b} :=
  (involutionCompletionEquiv (involutionPairSubset a b) (involutionPairCycle a b)
    (involutionPairCycle_square a b)).trans
    (Equiv.subtypeEquivRight (involutionPair_completion_iff a b))

/-- Math Workspace anchor: h-cae73f50706cc9a7 -/
theorem involutionPair_weight {α : Type} [Fintype α] [DecidableEq α]
    (a b : α) (hab : a≠b) (u : ℝ)
    (d : WeightedInvolution {x//¬involutionPairSubset a b x}) :
    involutionWeight u (involutionPairEquiv a b d).val=involutionWeight u d := by
  have h:=involutionCompletion_weight (involutionPairSubset a b)
    (involutionPairCycle a b) (involutionPairCycle_square a b) u d
  letI : IsEmpty (Function.fixedPoints (involutionPairCycle a b)):=
    ⟨fun x=>involutionPairCycle_noFixed a b hab x.val x.prop⟩
  rw [Fintype.card_eq_zero,pow_zero,one_mul] at h
  exact h

/-- Math Workspace anchor: h-cae73f50706cc9a7 -/
theorem involutionFixed_mass {α : Type} [Fintype α] [DecidableEq α]
    (a : α) (u : ℝ) :
    involutionEventWeight u (fun σ=>σ.val a=a)=
      u*involutionZreal (Fintype.card α-1) u := by
  have hc : Fintype.card {x : α//x≠a}=Fintype.card α-1 := by
    rw [Fintype.card_subtype_compl,Fintype.card_subtype_eq]
  rw [←hc,←involutionWeightSum_card]
  unfold involutionEventWeight involutionWeightSum
  rw [Finset.mul_sum]
  symm
  apply Fintype.sum_equiv (involutionFixedEquiv a)
  intro d
  exact (involutionFixed_weight a u d).symm

/-- Math Workspace anchor: h-cae73f50706cc9a7 -/
theorem involutionPair_mass {α : Type} [Fintype α] [DecidableEq α]
    (a b : α) (hab : a≠b) (u : ℝ) :
    involutionEventWeight u (fun σ=>σ.val a=b)=
      involutionZreal (Fintype.card α-2) u := by
  have hc : Fintype.card {x//¬involutionPairSubset a b x}=Fintype.card α-2 := by
    rw [Fintype.card_subtype_compl]
    congr 1
    rw [Fintype.card_subtype]
    have hh : (univ.filter (involutionPairSubset a b) : Finset α)={a,b} := by
      ext x
      simp [involutionPairSubset]
    rw [hh,Finset.card_pair hab]
  rw [←hc,←involutionWeightSum_card]
  unfold involutionEventWeight involutionWeightSum
  symm
  apply Fintype.sum_equiv (involutionPairEquiv a b)
  intro d
  exact (involutionPair_weight a b hab u d).symm

/-- The positive weighted fixed-label probability is the ratio in the
textbook; this holds for every actual finite label type. Math Workspace anchor: h-cae73f50706cc9a7 -/
theorem involutionFixed_probability {α : Type} [Fintype α] [DecidableEq α]
    (a : α) (u : ℝ) :
    involutionProbability u (fun σ=>σ.val a=a)=
      u*involutionZreal (Fintype.card α-1) u/involutionZreal (Fintype.card α) u := by
  rw [involutionProbability,involutionFixed_mass,involutionWeightSum_card]

/-- A specified transposition contributes no singleton weight. Math Workspace anchor: h-cae73f50706cc9a7 -/
theorem involutionPair_probability {α : Type} [Fintype α] [DecidableEq α]
    (a b : α) (hab : a≠b) (u : ℝ) :
    involutionProbability u (fun σ=>σ.val a=b)=
      involutionZreal (Fintype.card α-2) u/involutionZreal (Fintype.card α) u := by
  rw [involutionProbability,involutionPair_mass a b hab,involutionWeightSum_card]

/-- True finite conditional probability for an arbitrary event on the
actual remaining labels: numerator sums the weights of the full
involutions in the prescribed transposition event and whose deleted
complement lies in P. The denominator is its total event weight. Math Workspace anchor: h-cae73f50706cc9a7 -/
def involutionPairConditional {α : Type} [Fintype α] [DecidableEq α]
    (a b : α) (u : ℝ) (P : WeightedInvolution {x//¬involutionPairSubset a b x}→Prop) : ℝ :=
  (∑ σ : {σ : {σ : WeightedInvolution α//σ.val a=b}//
      P ((involutionPairEquiv a b).symm σ)},involutionWeight u σ.val.val) /
    involutionEventWeight u (fun σ=>σ.val a=b)

/-- Every complement has exactly one actual preimage, of unchanged weight.
Consequently the genuine conditional distribution on the remaining
labels agrees on every event with the positive weighted smaller model. Math Workspace anchor: h-cae73f50706cc9a7 -/
theorem involutionPair_conditional {α : Type} [Fintype α] [DecidableEq α]
    (a b : α) (hab : a≠b) (u : ℝ) (hu : 0<u)
    (P : WeightedInvolution {x//¬involutionPairSubset a b x}→Prop) :
    0 < involutionEventWeight u (fun σ=>σ.val a=b) ∧
      involutionPairConditional a b u P=involutionProbability u P := by
  let e:=involutionPairEquiv a b
  have hsum : involutionEventWeight u (fun σ=>σ.val a=b)=
      involutionWeightSum {x//¬involutionPairSubset a b x} u := by
    unfold involutionEventWeight involutionWeightSum
    symm
    apply Fintype.sum_equiv e
    intro d
    exact (involutionPair_weight a b hab u d).symm
  refine ⟨by rw [hsum]; exact involutionWeightSum_pos _ u hu,?_⟩
  unfold involutionPairConditional involutionProbability
  rw [hsum]
  congr 1
  unfold involutionEventWeight
  symm
  apply Fintype.sum_equiv (e.subtypeEquiv (fun d=>by
    change P d ↔ P (e.symm (e d))
    rw [e.symm_apply_apply]))
  intro d
  exact (involutionPair_weight a b hab u d.val).symm

/-- Sum over the true disjoint exhaustive partner-event partition
(induced by the image of the designated label), not an assumed recurrence. Math Workspace anchor: h-cae73f50706cc9a7 -/
theorem involutionPartner_event_partition {α : Type} [Fintype α] [DecidableEq α]
    (a : α) (u : ℝ) :
    involutionWeightSum α u=∑ b : α,involutionEventWeight u (fun σ=>σ.val a=b) := by
  unfold involutionWeightSum involutionEventWeight
  calc
    _ = ∑ s : (Σ b : α,{σ : WeightedInvolution α//σ.val a=b}),
          involutionWeight u s.2.val := by
      symm
      apply Fintype.sum_equiv (Equiv.sigmaFiberEquiv (fun σ : WeightedInvolution α=>σ.val a))
      intro s
      rfl
    _ = _ := by rw [Fintype.sum_sigma]

/-- Re-derive the recurrence for every positive real u by the probability
sum: the designated label is either fixed or has one of n−1 partners. Math Workspace anchor: h-cae73f50706cc9a7 -/
theorem involutionRecurrence_from_partner_partition (n : ℕ) (hn : 2≤n)
    (u : ℝ) (hu : 0<u) :
    involutionZreal n u =
      u*involutionZreal (n-1) u+(n-1:ℕ)*involutionZreal (n-2) u ∧
    (u*involutionZreal (n-1) u+(n-1:ℕ)*involutionZreal (n-2) u)/
      involutionZreal n u=1 := by
  let a : Fin n:=⟨0,by omega⟩
  have h:=involutionPartner_event_partition a u
  rw [involutionWeightSum_fin] at h
  have he : (∑ b : Fin n,involutionEventWeight u (fun σ=>σ.val a=b))=
      u*involutionZreal (n-1) u+(n-1:ℕ)*involutionZreal (n-2) u := by
    rw [←Finset.add_sum_erase _ _ (Finset.mem_univ a),involutionFixed_mass]
    simp only [Fintype.card_fin]
    rw [show (∑ b∈(univ : Finset (Fin n)).erase a,
      involutionEventWeight u (fun σ=>σ.val a=b))=
      ∑ _b∈(univ : Finset (Fin n)).erase a,involutionZreal (n-2) u by
      apply Finset.sum_congr rfl
      intro b hb
      rw [involutionPair_mass a b (Finset.mem_erase.mp hb).1.symm,Fintype.card_fin]]
    rw [Finset.sum_const,nsmul_eq_mul,Finset.card_erase_of_mem (Finset.mem_univ a),
      Finset.card_univ,Fintype.card_fin]
  rw [he] at h
  refine ⟨h,?_⟩
  rw [←h]
  apply div_self
  have hp:=involutionWeightSum_pos (Fin n) u hu
  rw [involutionWeightSum_fin] at hp
  exact hp.ne'

end
end MathLibrary.AnalyticCombinatorics
