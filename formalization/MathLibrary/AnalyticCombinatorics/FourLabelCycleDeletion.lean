import Mathlib.Probability.Distributions.Uniform
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

namespace MathLibrary.AnalyticCombinatorics
open Finset Set Equiv
open scoped Classical
noncomputable section

/-- The actual completions of a specified permutation on a distinguished
subset of labels. In the application this is the entire first two-cycle. Math Workspace anchor: h-2dcce90f33484b56 -/
abbrev CycleCompletionFiber {α : Type*} (p : α→Prop) (c : Perm {a//p a}) :=
  {σ : Perm α // ∀ a : {a//p a}, σ a.val=(c a).val}

/-- Math Workspace anchor: h-2dcce90f33484b56 -/
theorem cycleCompletion_invariant {α : Type*} (p : α→Prop) (c : Perm {a//p a})
    (σ : CycleCompletionFiber p c) (a : α) : p (σ.val a) ↔ p a := by
  constructor
  · intro h
    let x:=c.symm ⟨σ.val a,h⟩
    have hx : σ.val x.val=σ.val a := by
      rw [σ.prop x]
      exact congrArg Subtype.val (c.apply_symm_apply ⟨σ.val a,h⟩)
    have he:=σ.val.injective hx
    exact he ▸ x.prop
  · intro h
    rw [σ.prop ⟨a,h⟩]
    exact (c ⟨a,h⟩).prop

/-- Math Workspace anchor: h-2dcce90f33484b56 -/
def cycleCompletionComplement {α : Type*} (p : α→Prop) (c : Perm {a//p a})
    (σ : CycleCompletionFiber p c) : Perm {a//¬p a} :=
  σ.val.subtypePerm (fun a=>not_congr (cycleCompletion_invariant p c σ a))

/-- Every actual permutation on the remaining labels has exactly one
completion once the complete first cycle is specified. Math Workspace anchor: h-2dcce90f33484b56 -/
def cycleCompletionEquiv {α : Type*} (p : α→Prop) [DecidablePred p] (c : Perm {a//p a}) :
    Perm {a//¬p a} ≃ CycleCompletionFiber p c where
  toFun d:=⟨c.subtypeCongr d,fun a=>Perm.subtypeCongr.left_apply_subtype c d a⟩
  invFun:=cycleCompletionComplement p c
  left_inv d:=by
    apply Equiv.ext
    intro a
    apply Subtype.ext
    change c.subtypeCongr d a.val=(d a).val
    exact Perm.subtypeCongr.right_apply_subtype c d a
  right_inv σ:=by
    apply Subtype.ext
    apply Equiv.ext
    intro a
    by_cases h : p a
    · rw [Perm.subtypeCongr.left_apply c _ h]
      exact (σ.prop ⟨a,h⟩).symm
    · rw [Perm.subtypeCongr.right_apply c _ h]
      rfl

/-- Math Workspace anchor: h-2dcce90f33484b56 -/
def fourFirstPair (b : Fin 4) (σ : Perm (Fin 4)) : Prop :=
  σ 0=b ∧ σ b=0

/-- Math Workspace anchor: h-2dcce90f33484b56 -/
def fourFirstLengthTwo (σ : Perm (Fin 4)) : Prop :=
  σ 0≠0 ∧ σ (σ 0)=0

/-- Exact least positive return period two of the actual first label. Math Workspace anchor: h-2dcce90f33484b56 -/
theorem fourFirstLengthTwo_period (σ : Perm (Fin 4)) :
    fourFirstLengthTwo σ ↔ (σ^2) 0=0 ∧ ∀ j : ℕ,0<j → j<2 → (σ^j) 0≠0 := by
  rw [pow_two,Perm.mul_apply]
  constructor
  · rintro ⟨hn,hret⟩
    refine ⟨hret,?_⟩
    intro j hj hj'
    have he : j=1 := by omega
    simpa [he] using hn
  · rintro ⟨hret,hmin⟩
    exact ⟨by simpa using hmin 1 (by omega) (by omega),hret⟩

/-- Math Workspace anchor: h-2dcce90f33484b56 -/
def fourPairSubset (b : Fin 4) (x : Fin 4) : Prop := x=0 ∨ x=b

/-- Math Workspace anchor: h-2dcce90f33484b56 -/
def fourPairCycle (b : Fin 4) : Perm {x // fourPairSubset b x} :=
  Equiv.swap ⟨0,Or.inl rfl⟩ ⟨b,Or.inr rfl⟩

/-- Math Workspace anchor: h-2dcce90f33484b56 -/
theorem fourFirstPair_completion (b : Fin 4) (σ : Perm (Fin 4)) :
    fourFirstPair b σ ↔ ∀ a : {x//fourPairSubset b x},σ a.val=(fourPairCycle b a).val := by
  constructor
  · rintro ⟨h0,hb⟩ a
    rcases a.prop with h|h
    · have ha : a=⟨0,Or.inl rfl⟩ := Subtype.ext h
      rw [ha,fourPairCycle,Equiv.swap_apply_left]
      exact h0
    · have ha : a=⟨b,Or.inr rfl⟩ := Subtype.ext h
      rw [ha,fourPairCycle,Equiv.swap_apply_right]
      exact hb
  · intro h
    exact ⟨by simpa [fourPairCycle] using h ⟨0,Or.inl rfl⟩,
      by simpa [fourPairCycle] using h ⟨b,Or.inr rfl⟩⟩

/-- Math Workspace anchor: h-2dcce90f33484b56 -/
abbrev FourPairFiber (b : Fin 4) := {σ : Perm (Fin 4)//fourFirstPair b σ}

/-- Math Workspace anchor: h-2dcce90f33484b56 -/
def fourPairCompletionEquiv (b : Fin 4) :
    Perm {x//¬fourPairSubset b x} ≃ FourPairFiber b :=
  (cycleCompletionEquiv (fourPairSubset b) (fourPairCycle b)).trans
    (Equiv.subtypeEquivRight fun σ=>(fourFirstPair_completion b σ).symm)

/-- Math Workspace anchor: h-2dcce90f33484b56 -/
theorem fourPairSubset_card (b : Fin 4) (hb : b≠0) :
    Fintype.card {x//fourPairSubset b x}=2 := by
  have he : (univ.filter (fourPairSubset b) : Finset (Fin 4))={0,b} := by
    ext x
    simp [fourPairSubset]
  rw [Fintype.card_subtype,he,Finset.card_pair hb.symm]

/-- Math Workspace anchor: h-2dcce90f33484b56 -/
theorem fourPairComplement_card (b : Fin 4) (hb : b≠0) :
    Fintype.card {x//¬fourPairSubset b x}=2 := by
  rw [Fintype.card_subtype_compl,fourPairSubset_card b hb,Fintype.card_fin]

/-- Math Workspace anchor: h-2dcce90f33484b56 -/
theorem fourPairFiber_card (b : Fin 4) (hb : b≠0) :
    Fintype.card (FourPairFiber b)=2 := by
  rw [←Fintype.card_congr (fourPairCompletionEquiv b),Fintype.card_perm,
    fourPairComplement_card b hb]
  norm_num [Nat.factorial]

/-- Math Workspace anchor: h-2dcce90f33484b56 -/
abbrev FourOtherLabel := {b : Fin 4//b≠0}
/-- Math Workspace anchor: h-2dcce90f33484b56 -/
abbrev FourFirstTwoFiber := {σ : Perm (Fin 4)//fourFirstLengthTwo σ}

/-- Math Workspace anchor: h-2dcce90f33484b56 -/
def fourFirstTwoEquiv : FourFirstTwoFiber ≃ Σ b : FourOtherLabel,FourPairFiber b.val where
  toFun σ:=⟨⟨σ.val 0,σ.prop.1⟩,⟨σ.val,rfl,σ.prop.2⟩⟩
  invFun b:=⟨b.2.val,by rw [b.2.prop.1]; exact b.1.prop,
    by rw [b.2.prop.1,b.2.prop.2]⟩
  left_inv σ:=by cases σ; rfl
  right_inv b:=by
    rcases b with ⟨⟨b,hb⟩,⟨σ,h0,h1⟩⟩
    change σ 0=b at h0
    subst b
    rfl

/-- Math Workspace anchor: h-2dcce90f33484b56 -/
theorem fourOtherLabel_card : Fintype.card FourOtherLabel=3 := by
  change Fintype.card {x : Fin 4//¬x=0}=3
  rw [Fintype.card_subtype_compl,Fintype.card_subtype_eq,Fintype.card_fin]

/-- Math Workspace anchor: h-2dcce90f33484b56 -/
theorem fourFirstTwo_card : Fintype.card FourFirstTwoFiber=6 := by
  rw [Fintype.card_congr fourFirstTwoEquiv,Fintype.card_sigma]
  calc
    _ = ∑ b : FourOtherLabel, (2:ℕ) := by
      apply sum_congr rfl
      intro b _
      exact fourPairFiber_card b.val b.prop
    _ = _ := by simp

/-- The remaining labels are actual labels, and the second read starts at
their least element (not an arbitrarily chosen cycle). Math Workspace anchor: h-2dcce90f33484b56 -/
def fourRemaining (σ : Perm (Fin 4)) : Finset (Fin 4) :=
  (univ.erase 0).erase (σ 0)

/-- Math Workspace anchor: h-2dcce90f33484b56 -/
theorem fourRemaining_card (σ : Perm (Fin 4)) (h : fourFirstLengthTwo σ) :
    (fourRemaining σ).card=2 := by
  unfold fourRemaining
  rw [card_erase_of_mem (by simpa using h.1),card_erase_of_mem (by simp)]
  norm_num

/-- Math Workspace anchor: h-2dcce90f33484b56 -/
theorem fourRemaining_nonempty (σ : Perm (Fin 4)) (h : fourFirstLengthTwo σ) :
    (fourRemaining σ).Nonempty := by
  rw [←card_pos,fourRemaining_card σ h]
  norm_num

/-- Math Workspace anchor: h-2dcce90f33484b56 -/
def fourNextLabel (σ : Perm (Fin 4)) : Fin 4 :=
  if h : (fourRemaining σ).Nonempty then (fourRemaining σ).min' h else 0

/-- Math Workspace anchor: h-2dcce90f33484b56 -/
theorem fourNextLabel_remaining (σ : Perm (Fin 4)) (h : fourFirstLengthTwo σ) :
    fourNextLabel σ≠0 ∧ fourNextLabel σ≠σ 0 := by
  have hne := fourRemaining_nonempty σ h
  have hm : fourNextLabel σ∈fourRemaining σ := by
    rw [fourNextLabel,dif_pos hne]
    exact min'_mem _ _
  simpa [fourRemaining,and_comm] using hm

/-- Math Workspace anchor: h-2dcce90f33484b56 -/
theorem fourNextLabel_le (σ : Perm (Fin 4)) (h : fourFirstLengthTwo σ)
    (x : Fin 4) (hx : x≠0) (hx' : x≠σ 0) : fourNextLabel σ≤x := by
  have hne := fourRemaining_nonempty σ h
  rw [fourNextLabel,dif_pos hne]
  exact min'_le _ _ (by simp [fourRemaining,hx,hx'])

/-- Math Workspace anchor: h-2dcce90f33484b56 -/
def fourSecondLengthOne (σ : Perm (Fin 4)) : Prop :=
  σ (fourNextLabel σ)=fourNextLabel σ

/-- Math Workspace anchor: h-2dcce90f33484b56 -/
def fourSecondLengthTwo (σ : Perm (Fin 4)) : Prop :=
  σ (fourNextLabel σ)≠fourNextLabel σ ∧ σ (σ (fourNextLabel σ))=fourNextLabel σ

/-- Math Workspace anchor: h-2dcce90f33484b56 -/
theorem fourLabel_exhaustion (a b c d e : Fin 4) (hab : a≠b) (hac : a≠c) (had : a≠d)
    (hbc : b≠c) (hbd : b≠d) (hcd : c≠d) : e=a ∨ e=b ∨ e=c ∨ e=d := by
  by_contra! h
  have hv {x y : Fin 4} (hxy : x≠y) : x.val≠y.val :=
    fun he=>hxy (Fin.ext he)
  have h1:=hv hab; have h2:=hv hac; have h3:=hv had
  have h4:=hv hbc; have h5:=hv hbd; have h6:=hv hcd
  have h7:=hv h.1; have h8:=hv h.2.1; have h9:=hv h.2.2.1; have h10:=hv h.2.2.2
  omega

/-- Math Workspace anchor: h-2dcce90f33484b56 -/
theorem fourComplement_fixed (σ : Perm (Fin 4)) (h : fourFirstLengthTwo σ)
    (hx : fourSecondLengthOne σ) (y : Fin 4) (hy0 : y≠0) (hyb : y≠σ 0) : σ y=y := by
  let x:=fourNextLabel σ
  have hxf : σ x=x := hx
  have hxrem:=fourNextLabel_remaining σ h
  have hx0 : x≠0 := hxrem.1
  have hxb : x≠σ 0 := hxrem.2
  by_cases hyx : y=x
  · simpa [hyx] using hxf
  · have hh:=fourLabel_exhaustion 0 (σ 0) x y (σ y) (Ne.symm h.1) (Ne.symm hx0) (Ne.symm hy0)
      (Ne.symm hxb) (Ne.symm hyb) (Ne.symm hyx)
    rcases hh with ha|ha|ha|ha
    · exact False.elim (hyb (σ.injective (ha.trans h.2.symm)))
    · exact False.elim (hy0 (σ.injective ha))
    · exact False.elim (hyx (σ.injective (ha.trans hxf.symm)))
    · exact ha

/-- Math Workspace anchor: h-2dcce90f33484b56 -/
theorem fourSecond_dichotomy (σ : Perm (Fin 4)) (h : fourFirstLengthTwo σ) :
    fourSecondLengthOne σ ∨ fourSecondLengthTwo σ := by
  let x:=fourNextLabel σ
  have hxrem:=fourNextLabel_remaining σ h
  have hx0 : x≠0 := hxrem.1
  have hxb : x≠σ 0 := hxrem.2
  by_cases hx : σ x=x
  · exact Or.inl hx
  · have h0 : σ x≠0 := fun hh=>hxb (σ.injective (hh.trans h.2.symm))
    have hb : σ x≠σ 0 := fun hh=>hx0 (σ.injective hh)
    refine Or.inr ⟨hx,?_⟩
    have hh:=fourLabel_exhaustion 0 (σ 0) x (σ x) (σ (σ x)) (Ne.symm h.1) (Ne.symm hx0)
      (Ne.symm h0) (Ne.symm hxb) (Ne.symm hb) (Ne.symm hx)
    rcases hh with ha|ha|ha|ha
    · exact False.elim (hb (σ.injective (ha.trans h.2.symm)))
    · exact False.elim (h0 (σ.injective ha))
    · exact ha
    · exact False.elim (hx (σ.injective ha))

/-- Math Workspace anchor: h-2dcce90f33484b56 -/
theorem fourSecondTwo_iff_not_one (σ : Perm (Fin 4)) (h : fourFirstLengthTwo σ) :
    fourSecondLengthTwo σ ↔ ¬fourSecondLengthOne σ := by
  constructor
  · intro h2
    exact h2.1
  · intro h1
    exact (fourSecond_dichotomy σ h).resolve_left h1

/-- Math Workspace anchor: h-2dcce90f33484b56 -/
theorem fourFirstTwo_swap (b : FourOtherLabel) :
    fourFirstLengthTwo (Equiv.swap 0 b.val) := by
  constructor
  · simpa using b.prop
  · simp

/-- Math Workspace anchor: h-2dcce90f33484b56 -/
theorem fourFirstTwoSecondOne_swap (b : FourOtherLabel) :
    fourSecondLengthOne (Equiv.swap 0 b.val) := by
  have h:=fourNextLabel_remaining (Equiv.swap 0 b.val) (fourFirstTwo_swap b)
  have hb : fourNextLabel (Equiv.swap 0 b.val)≠b.val := by simpa using h.2
  unfold fourSecondLengthOne
  exact Equiv.swap_apply_of_ne_of_ne h.1 hb

/-- Math Workspace anchor: h-2dcce90f33484b56 -/
theorem fourFirstTwoSecondOne_eq_swap (σ : Perm (Fin 4)) (h : fourFirstLengthTwo σ)
    (h1 : fourSecondLengthOne σ) : σ=Equiv.swap 0 (σ 0) := by
  apply Equiv.ext
  intro y
  by_cases hy0 : y=0
  · subst y
    simp
  · by_cases hyb : y=σ 0
    · subst y
      simpa using h.2
    · rw [Equiv.swap_apply_of_ne_of_ne hy0 hyb]
      exact fourComplement_fixed σ h h1 y hy0 hyb

/-- Math Workspace anchor: h-2dcce90f33484b56 -/
abbrev FourJointFiber := {σ : Perm (Fin 4)//fourFirstLengthTwo σ ∧ fourSecondLengthOne σ}

/-- Math Workspace anchor: h-2dcce90f33484b56 -/
def fourJointEquiv : FourOtherLabel ≃ FourJointFiber where
  toFun b:=⟨Equiv.swap 0 b.val,fourFirstTwo_swap b,fourFirstTwoSecondOne_swap b⟩
  invFun σ:=⟨σ.val 0,σ.prop.1.1⟩
  left_inv b:=by apply Subtype.ext; simp
  right_inv σ:=by
    apply Subtype.ext
    exact (fourFirstTwoSecondOne_eq_swap σ.val σ.prop.1 σ.prop.2).symm

/-- Math Workspace anchor: h-2dcce90f33484b56 -/
theorem fourJoint_card : Fintype.card FourJointFiber=3 := by
  rw [← Fintype.card_congr fourJointEquiv,fourOtherLabel_card]

/-- A full first two-cycle with second length one has exactly one completion. Math Workspace anchor: h-2dcce90f33484b56 -/
theorem fourPairSecondOne_card (b : FourOtherLabel) :
    Fintype.card {σ : FourPairFiber b.val//fourSecondLengthOne σ.val}=1 := by
  let sw : {σ : FourPairFiber b.val//fourSecondLengthOne σ.val} :=
    ⟨⟨Equiv.swap 0 b.val,by simp [fourFirstPair]⟩,fourFirstTwoSecondOne_swap b⟩
  have hunique : ∀ x : {σ : FourPairFiber b.val//fourSecondLengthOne σ.val}, x=sw := by
    intro x
    have hFirst : fourFirstLengthTwo x.val.val := by
      rw [fourFirstLengthTwo,x.val.prop.1]
      exact ⟨b.prop,x.val.prop.2⟩
    apply Subtype.ext
    apply Subtype.ext
    change x.val.val=Equiv.swap 0 b.val
    rw [fourFirstTwoSecondOne_eq_swap _ hFirst x.prop,x.val.prop.1]
  exact Fintype.card_eq_one_iff.mpr ⟨sw,hunique⟩

/-- Math Workspace anchor: h-2dcce90f33484b56 -/
theorem fourPairSecondTwo_card (b : FourOtherLabel) :
    Fintype.card {σ : FourPairFiber b.val//fourSecondLengthTwo σ.val}=1 := by
  have hh (σ : FourPairFiber b.val) : fourSecondLengthTwo σ.val ↔ ¬fourSecondLengthOne σ.val := by
    apply fourSecondTwo_iff_not_one
    rw [fourFirstLengthTwo,σ.prop.1]
    exact ⟨b.prop,σ.prop.2⟩
  rw [Fintype.card_congr (Equiv.subtypeEquivRight hh),Fintype.card_subtype_compl,
    fourPairFiber_card b.val b.prop,fourPairSecondOne_card b]

/-- Real probability of an actual event under Mathlib's uniform finite PMF. Math Workspace anchor: h-2dcce90f33484b56 -/
def deletionUniformEvent {α : Type*} [Fintype α] [Nonempty α] (p : α→Prop) : ℝ :=
  ((PMF.uniformOfFintype α).toOuterMeasure {a|p a}).toReal

/-- Math Workspace anchor: h-2dcce90f33484b56 -/
theorem deletionUniformEvent_card {α : Type*} [Fintype α] [Nonempty α]
    (p : α→Prop) [DecidablePred p] :
    deletionUniformEvent p=(Fintype.card {a//p a}:ℝ)/(Fintype.card α:ℝ) := by
  rw [deletionUniformEvent,PMF.toOuterMeasure_uniformOfFintype_apply,
    ENNReal.toReal_div,ENNReal.toReal_natCast,ENNReal.toReal_natCast]
  congr 1

/-- The actual conditional probability in a uniform finite space agrees
with the uniform law on the completions, not a replacement sampling rule. Math Workspace anchor: h-2dcce90f33484b56 -/
theorem deletionUniformConditional_eq_fiber {α : Type*} [Fintype α] [Nonempty α]
    (p q : α→Prop) [DecidablePred p] [DecidablePred q] [Nonempty {a//p a}] :
    deletionUniformEvent (fun a=>p a ∧ q a)/deletionUniformEvent p=
      deletionUniformEvent (fun a : {a//p a}=>q a.val) := by
  let e : {a // p a ∧ q a} ≃ {a : {a//p a}//q a.val} := {
    toFun:=fun a=>⟨⟨a.val,a.prop.1⟩,a.prop.2⟩
    invFun:=fun a=>⟨a.val.val,a.val.prop,a.prop⟩
    left_inv:=by intro a; rfl
    right_inv:=by intro a; rfl }
  have hcard := Fintype.card_congr e
  have hA : (Fintype.card α:ℝ)≠0 := by exact_mod_cast (Fintype.card_pos : 0<Fintype.card α).ne'
  have hp : (Fintype.card {a//p a}:ℝ)≠0 := by
    exact_mod_cast (Fintype.card_pos : 0<Fintype.card {a//p a}).ne'
  rw [deletionUniformEvent_card,deletionUniformEvent_card,deletionUniformEvent_card,hcard]
  field_simp [hA,hp]

/-- Math Workspace anchor: h-2dcce90f33484b56 -/
theorem fourFirstTwo_probability : deletionUniformEvent fourFirstLengthTwo=1/4 := by
  rw [deletionUniformEvent_card]
  change (Fintype.card FourFirstTwoFiber:ℝ)/(Fintype.card (Perm (Fin 4)):ℝ)=1/4
  rw [fourFirstTwo_card,Fintype.card_perm,Fintype.card_fin]
  norm_num [Nat.factorial]

/-- Math Workspace anchor: h-2dcce90f33484b56 -/
theorem fourJoint_probability :
    deletionUniformEvent (fun σ=>fourFirstLengthTwo σ ∧ fourSecondLengthOne σ)=1/8 := by
  rw [deletionUniformEvent_card]
  change (Fintype.card FourJointFiber:ℝ)/(Fintype.card (Perm (Fin 4)):ℝ)=1/8
  rw [fourJoint_card,Fintype.card_perm,Fintype.card_fin]
  norm_num [Nat.factorial]

/-- Math Workspace anchor: h-2dcce90f33484b56 -/
theorem fourSecondOne_given_firstTwo :
    deletionUniformEvent (fun σ=>fourFirstLengthTwo σ ∧ fourSecondLengthOne σ)/
      deletionUniformEvent fourFirstLengthTwo=1/2 := by
  rw [fourJoint_probability,fourFirstTwo_probability]
  norm_num

/-- Math Workspace anchor: h-2dcce90f33484b56 -/
abbrev fourPairFiberNonempty (b : FourOtherLabel) : Nonempty (FourPairFiber b.val) :=
  ⟨⟨Equiv.swap 0 b.val,by simp [fourFirstPair]⟩⟩

/-- Conditional uniform law on the actual completions of the specified first cycle. Math Workspace anchor: h-2dcce90f33484b56 -/
theorem fourSecondOne_given_complete (b : FourOtherLabel) :
    letI := fourPairFiberNonempty b
    deletionUniformEvent (fun σ : FourPairFiber b.val=>fourSecondLengthOne σ.val)=1/2 := by
  letI := fourPairFiberNonempty b
  rw [deletionUniformEvent_card,fourPairSecondOne_card b,fourPairFiber_card b.val b.prop]
  norm_num

/-- Math Workspace anchor: h-2dcce90f33484b56 -/
theorem fourSecondTwo_given_complete (b : FourOtherLabel) :
    letI := fourPairFiberNonempty b
    deletionUniformEvent (fun σ : FourPairFiber b.val=>fourSecondLengthTwo σ.val)=1/2 := by
  letI := fourPairFiberNonempty b
  rw [deletionUniformEvent_card,fourPairSecondTwo_card b,fourPairFiber_card b.val b.prop]
  norm_num

/-- Math Workspace anchor: h-2dcce90f33484b56 -/
theorem fourSecondTwo_given_complete_ratio (b : FourOtherLabel) :
    deletionUniformEvent (fun σ=>fourFirstPair b.val σ ∧ fourSecondLengthTwo σ)/
      deletionUniformEvent (fourFirstPair b.val)=1/2 := by
  letI := fourPairFiberNonempty b
  rw [deletionUniformConditional_eq_fiber]
  exact fourSecondTwo_given_complete b

end
end MathLibrary.AnalyticCombinatorics
