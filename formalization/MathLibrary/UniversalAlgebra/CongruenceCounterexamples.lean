import MathLibrary.UniversalAlgebra.CongruenceCRT
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Prod

namespace MathLibrary.UniversalAlgebra.CongruenceCounterexamples
open FirstOrder

/-- Math Workspace anchor: h-cf1977d2a2f3e8db ModuleSymbol. -/
inductive ModuleSymbol : ℕ → Type
  | zero : ModuleSymbol 0
  | add : ModuleSymbol 2
  | neg : ModuleSymbol 1
  | smul : ZMod 2 → ModuleSymbol 1

/-- Math Workspace anchor: h-cf1977d2a2f3e8db moduleLanguage. -/
def moduleLanguage : Language where
  Functions := ModuleSymbol
  Relations := fun _ => Empty

/-- Math Workspace anchor: h-cf1977d2a2f3e8db moduleStructure. -/
@[reducible] def moduleStructure (M : Type) [AddCommGroup M] [Module (ZMod 2) M] :
    moduleLanguage.Structure M where
  funMap := fun f => match f with
    | .zero => fun _ => 0
    | .add => fun x => x 0 + x 1
    | .neg => fun x => - x 0
    | .smul r => fun x => r • x 0
  RelMap := fun r => Empty.elim r

attribute [local instance] moduleStructure

/-- Math Workspace anchor: h-cf1977d2a2f3e8db moduleMalcevTerm. -/
def moduleMalcevTerm : moduleLanguage.Term (Fin 3) :=
  Language.Term.func ModuleSymbol.add ![
    Language.Term.func ModuleSymbol.add ![
      Language.Term.var 0,Language.Term.func ModuleSymbol.neg ![Language.Term.var 1] ],
    Language.Term.var 2]

/-- Math Workspace anchor: h-cf1977d2a2f3e8db module_malcev_identities. -/
theorem module_malcev_identities (M : Type) [AddCommGroup M] [Module (ZMod 2) M] :
    MalcevIdentities (B:=M) moduleMalcevTerm := by
  constructor
  · intro x y
    change x + -y + y = x
    simp [add_assoc]
  · intro x y
    change x + -x + y = y
    simp

/-- Math Workspace anchor: h-cf1977d2a2f3e8db linearLanguageHom. -/
def linearLanguageHom {M N : Type} [AddCommGroup M] [AddCommGroup N]
    [Module (ZMod 2) M] [Module (ZMod 2) N] (f : M →ₗ[ZMod 2] N) : M →[moduleLanguage] N where
  toFun := f
  map_fun' := by
    intro n g x
    cases g with
    | zero => exact f.map_zero
    | add => exact f.map_add _ _
    | neg => exact f.map_neg _
    | smul r => exact f.map_smul r _
  map_rel' := fun r _ _ => Empty.elim r

/-- Math Workspace anchor: h-cf1977d2a2f3e8db BinaryPlane. -/
abbrev BinaryPlane := ZMod 2 × ZMod 2

/-- Math Workspace anchor: h-cf1977d2a2f3e8db readout. -/
noncomputable def readout : Fin 3 → BinaryPlane →ₗ[ZMod 2] ZMod 2 :=
  ![LinearMap.fst (ZMod 2) (ZMod 2) (ZMod 2),
    LinearMap.snd (ZMod 2) (ZMod 2) (ZMod 2),
    LinearMap.fst (ZMod 2) (ZMod 2) (ZMod 2) + LinearMap.snd (ZMod 2) (ZMod 2) (ZMod 2)]

/-- Math Workspace anchor: h-cf1977d2a2f3e8db readout_zero. -/
theorem readout_zero (x : BinaryPlane) : readout 0 x = x.1 := rfl
/-- Math Workspace anchor: h-cf1977d2a2f3e8db readout_one. -/
theorem readout_one (x : BinaryPlane) : readout 1 x = x.2 := rfl
/-- Math Workspace anchor: h-cf1977d2a2f3e8db readout_two. -/
theorem readout_two (x : BinaryPlane) : readout 2 x = x.1 + x.2 := rfl

local notation "PlaneCon" => AlgebraCongruence (interpretedFinitaryOperations moduleLanguage BinaryPlane)

/-- Math Workspace anchor: h-cf1977d2a2f3e8db readoutCongruence. -/
noncomputable def readoutCongruence (i : Fin 3) : PlaneCon :=
  languageHomKernel (linearLanguageHom (readout i))

/-- Math Workspace anchor: h-cf1977d2a2f3e8db readout_congruence_iff. -/
theorem readout_congruence_iff (i : Fin 3) (x y : BinaryPlane) :
    (readoutCongruence i).val.r x y ↔ readout i x = readout i y := Iff.rfl

/-- Math Workspace anchor: h-cf1977d2a2f3e8db pair_readouts_surjective. -/
theorem pair_readouts_surjective (i j : Fin 3) (hne : i ≠ j) (a b : ZMod 2) :
    ∃ x : BinaryPlane, readout i x = a ∧ readout j x = b := by
  fin_cases i <;> fin_cases j
  · exact False.elim (hne rfl)
  · exact ⟨(a,b),rfl,rfl⟩
  · exact ⟨(a,b-a),rfl,by change a + (b-a)=b; simp [add_comm a]⟩
  · exact ⟨(b,a),rfl,rfl⟩
  · exact False.elim (hne rfl)
  · exact ⟨(b-a,a),rfl,by change b-a+a=b; exact sub_add_cancel _ _⟩
  · exact ⟨(b,a-b),by change b+(a-b)=a; simp [add_comm b],rfl⟩
  · exact ⟨(a-b,b),by change a-b+b=a; exact sub_add_cancel _ _,rfl⟩
  · exact False.elim (hne rfl)

/-- Math Workspace anchor: h-cf1977d2a2f3e8db pair_readouts_injective. -/
theorem pair_readouts_injective (i j : Fin 3) (hne : i ≠ j) (x y : BinaryPlane)
    (hi : readout i x = readout i y) (hj : readout j x = readout j y) : x = y := by
  fin_cases i <;> fin_cases j
  · exact False.elim (hne rfl)
  · exact Prod.ext hi hj
  · change x.1 = y.1 at hi
    change x.1 + x.2 = y.1 + y.2 at hj
    rw [hi] at hj
    exact Prod.ext hi (add_left_cancel hj)
  · exact Prod.ext hj hi
  · exact False.elim (hne rfl)
  · change x.2 = y.2 at hi
    change x.1 + x.2 = y.1 + y.2 at hj
    rw [hi] at hj
    exact Prod.ext (add_right_cancel hj) hi
  · change x.1 + x.2 = y.1 + y.2 at hi
    change x.1 = y.1 at hj
    rw [hj] at hi
    exact Prod.ext hj (add_left_cancel hi)
  · change x.1 + x.2 = y.1 + y.2 at hi
    change x.2 = y.2 at hj
    rw [hj] at hi
    exact Prod.ext (add_right_cancel hi) hj
  · exact False.elim (hne rfl)

/-- Math Workspace anchor: h-cf1977d2a2f3e8db readout_congruence_inf. -/
theorem readout_congruence_inf (i j : Fin 3) (hne : i ≠ j) :
    readoutCongruence i ⊓ readoutCongruence j = ⊥ := by
  apply le_antisymm _ bot_le
  apply (AlgebraCongruence.le_iff _).2
  intro x y h
  rw [congruence_inf_val] at h
  exact (AlgebraCongruence.bot_rel_iff _ x y).2 (pair_readouts_injective i j hne x y h.1 h.2)

/-- Math Workspace anchor: h-cf1977d2a2f3e8db readout_congruence_sup. -/
theorem readout_congruence_sup (i j : Fin 3) (hne : i ≠ j) :
    readoutCongruence i ⊔ readoutCongruence j = ⊤ := by
  apply le_antisymm le_top _
  apply (AlgebraCongruence.le_iff _).2
  intro x y _
  obtain ⟨z,hz,hy⟩ := pair_readouts_surjective i j hne (readout i x) (readout j y)
  exact (readoutCongruence i ⊔ readoutCongruence j).val.trans'
    ((AlgebraCongruence.le_iff _).1 le_sup_left _ _ ((readout_congruence_iff i x z).2 hz.symm))
    ((AlgebraCongruence.le_iff _).1 le_sup_right _ _ ((readout_congruence_iff j z y).2 hy))

/-- Math Workspace anchor: h-cf1977d2a2f3e8db plane_congruences_permutable. -/
theorem plane_congruences_permutable : PairwiseLanguageCongruencePermutes moduleLanguage BinaryPlane :=
  malcev_term_congruences_permute moduleMalcevTerm (module_malcev_identities BinaryPlane)

/-- Math Workspace anchor: h-cf1977d2a2f3e8db third_readout_congruence_ne_top. -/
theorem third_readout_congruence_ne_top : readoutCongruence 2 ≠ ⊤ := by
  intro h
  have hrel : (readoutCongruence 2).val.r (0,0) (0,1) := by
    rw [h]
    exact congruence_top_rel (S:=interpretedFinitaryOperations moduleLanguage BinaryPlane) _ _
  have hh : (0 : ZMod 2) + 0 = 0 + 1 := hrel
  simp at hh

/-- Math Workspace anchor: h-cf1977d2a2f3e8db plane_congruence_not_distributive. -/
theorem plane_congruence_not_distributive : ¬ CongruenceDistributive moduleLanguage BinaryPlane := by
  intro hd
  have h := hd (readoutCongruence 2) (readoutCongruence 0) (readoutCongruence 1)
  rw [readout_congruence_sup 2 0 (by decide),readout_congruence_sup 2 1 (by decide),
    readout_congruence_inf 0 1 (by decide),inf_idem,sup_bot_eq] at h
  exact third_readout_congruence_ne_top (le_antisymm le_top h)

/-- Math Workspace anchor: h-cf1977d2a2f3e8db incompatibleRepresentatives. -/
def incompatibleRepresentatives : Fin 3 → BinaryPlane := ![(0,0),(0,0),(1,0)]

/-- Math Workspace anchor: h-cf1977d2a2f3e8db plane_three_pairwise_compatible. -/
theorem plane_three_pairwise_compatible :
    RepresentativeCompatibility readoutCongruence incompatibleRepresentatives := by
  intro i j
  by_cases h : i=j
  · subst j; exact (readoutCongruence i ⊔ readoutCongruence i).val.refl' _
  · rw [readout_congruence_sup i j h]
    exact congruence_top_rel (S:=interpretedFinitaryOperations moduleLanguage BinaryPlane) _ _

/-- Math Workspace anchor: h-cf1977d2a2f3e8db plane_three_no_common_representative. -/
theorem plane_three_no_common_representative :
    ¬ ∃ x : BinaryPlane, ∀ i, (readoutCongruence i).val.r x (incompatibleRepresentatives i) := by
  rintro ⟨x,hx⟩
  have h0 : x.1 = 0 := hx 0
  have h1 : x.2 = 0 := hx 1
  have h2 : x.1+x.2 = (1 : ZMod 2)+0 := hx 2
  rw [h0,h1] at h2
  simp at h2

/-- Math Workspace anchor: h-cf1977d2a2f3e8db plane_actual_quotient_counterexample. -/
theorem plane_actual_quotient_counterexample : ¬ QuotientGluing moduleLanguage BinaryPlane 3 := by
  intro h
  exact plane_three_no_common_representative
    ((quotient_gluing_iff_representative_gluing 3).1 h _ _ plane_three_pairwise_compatible)

/-- Math Workspace anchor: h-cf1977d2a2f3e8db LatticeSymbol. -/
inductive LatticeSymbol : ℕ → Type
  | meet : LatticeSymbol 2
  | join : LatticeSymbol 2

/-- Math Workspace anchor: h-cf1977d2a2f3e8db latticeLanguage. -/
def latticeLanguage : Language where
  Functions := LatticeSymbol
  Relations := fun _ => Empty

/-- Math Workspace anchor: h-cf1977d2a2f3e8db latticeStructure. -/
@[reducible] def latticeStructure (A : Type) [Lattice A] :
    latticeLanguage.Structure A where
  funMap := fun f => match f with
    | .meet => fun x => x 0 ⊓ x 1
    | .join => fun x => x 0 ⊔ x 1
  RelMap := fun r => Empty.elim r

attribute [local instance] latticeStructure

local notation "ChainCon" => AlgebraCongruence (interpretedFinitaryOperations latticeLanguage (Fin 3))

/-- Math Workspace anchor: h-cf1977d2a2f3e8db chain_long_relation_iff. -/
theorem chain_long_relation_iff (C : ChainCon) :
    C.val.r 0 2 ↔ C.val.r 0 1 ∧ C.val.r 1 2 := by
  constructor
  · intro h
    refine ⟨?_,?_⟩
    · have hm := C.property.compatible 2
        (Language.Structure.funMap (L:=latticeLanguage) LatticeSymbol.meet)
        ⟨LatticeSymbol.meet,rfl⟩ ![(0 : Fin 3),1] ![2,1] (by
          intro i; fin_cases i
          · exact h
          · exact C.val.refl' 1)
      exact hm
    · have hj := C.property.compatible 2
        (Language.Structure.funMap (L:=latticeLanguage) LatticeSymbol.join)
        ⟨LatticeSymbol.join,rfl⟩ ![(0 : Fin 3),1] ![2,1] (by
          intro i; fin_cases i
          · exact h
          · exact C.val.refl' 1)
      exact hj
  · rintro ⟨h₁,h₂⟩
    exact C.val.trans' h₁ h₂

/-- Math Workspace anchor: h-cf1977d2a2f3e8db chainCongruenceCuts. -/
def chainCongruenceCuts (C : ChainCon) : Prop × Prop :=
  (C.val.r 0 1,C.val.r 1 2)

/-- Math Workspace anchor: h-cf1977d2a2f3e8db chain_congruence_cuts_order_iff. -/
theorem chain_congruence_cuts_order_iff (C D : ChainCon) :
    C ≤ D ↔ chainCongruenceCuts C ≤ chainCongruenceCuts D := by
  constructor
  · intro h
    exact ⟨(AlgebraCongruence.le_iff _).1 h _ _,(AlgebraCongruence.le_iff _).1 h _ _⟩
  · rintro ⟨h₁,h₂⟩
    apply (AlgebraCongruence.le_iff _).2
    intro x y h
    fin_cases x <;> fin_cases y
    · exact D.val.refl' _
    · exact h₁ h
    · exact (chain_long_relation_iff D).2 ⟨h₁ ((chain_long_relation_iff C).1 h).1,
        h₂ ((chain_long_relation_iff C).1 h).2⟩
    · exact D.val.symm' (h₁ (C.val.symm' h))
    · exact D.val.refl' _
    · exact h₂ h
    · have hh := (chain_long_relation_iff C).1 (C.val.symm' h)
      exact D.val.symm' ((chain_long_relation_iff D).2 ⟨h₁ hh.1,h₂ hh.2⟩)
    · exact D.val.symm' (h₂ (C.val.symm' h))
    · exact D.val.refl' _

/-- Math Workspace anchor: h-cf1977d2a2f3e8db chainThreshold. -/
def chainThreshold (k x : Fin 3) : Bool := decide (k ≤ x)

/-- Math Workspace anchor: h-cf1977d2a2f3e8db chain_threshold_meet. -/
theorem chain_threshold_meet : ∀ k x y : Fin 3,
    chainThreshold k (x ⊓ y) = chainThreshold k x ⊓ chainThreshold k y := by decide

/-- Math Workspace anchor: h-cf1977d2a2f3e8db chain_threshold_join. -/
theorem chain_threshold_join : ∀ k x y : Fin 3,
    chainThreshold k (x ⊔ y) = chainThreshold k x ⊔ chainThreshold k y := by decide

/-- Math Workspace anchor: h-cf1977d2a2f3e8db chainThresholdHom. -/
noncomputable def chainThresholdHom (k : Fin 3) : (Fin 3) →[latticeLanguage] Bool where
  toFun := chainThreshold k
  map_fun' := by
    intro n f x
    cases f with
    | meet => exact chain_threshold_meet k _ _
    | join => exact chain_threshold_join k _ _
  map_rel' := fun r _ _ => Empty.elim r

/-- Math Workspace anchor: h-cf1977d2a2f3e8db chainCutCongruence. -/
noncomputable def chainCutCongruence (k : Fin 3) : ChainCon :=
  languageHomKernel (chainThresholdHom k)

/-- Math Workspace anchor: h-cf1977d2a2f3e8db chain_cut_iff. -/
theorem chain_cut_iff (k x y : Fin 3) :
    (chainCutCongruence k).val.r x y ↔ chainThreshold k x = chainThreshold k y := Iff.rfl

/-- Math Workspace anchor: h-cf1977d2a2f3e8db chain_congruence_cuts_surjective. -/
theorem chain_congruence_cuts_surjective : Function.Surjective chainCongruenceCuts := by
  classical
  rintro ⟨p,q⟩
  by_cases hp : p <;> by_cases hq : q
  · refine ⟨⊤,Prod.ext (propext ⟨fun _ => hp,fun _ => ?_⟩)
      (propext ⟨fun _ => hq,fun _ => ?_⟩)⟩
    · exact congruence_top_rel (S:=interpretedFinitaryOperations latticeLanguage (Fin 3)) _ _
    · exact congruence_top_rel (S:=interpretedFinitaryOperations latticeLanguage (Fin 3)) _ _
  · refine ⟨chainCutCongruence 2,Prod.ext (propext ⟨fun _ => hp,fun _ => ?_⟩)
      (propext ⟨fun h => False.elim (by
        have hn : ¬ chainThreshold 2 1 = chainThreshold 2 2 := by decide
        exact hn h),fun h => False.elim (hq h)⟩)⟩
    change chainThreshold 2 0 = chainThreshold 2 1
    decide
  · refine ⟨chainCutCongruence 1,Prod.ext
      (propext ⟨fun h => False.elim (by
        have hn : ¬ chainThreshold 1 0 = chainThreshold 1 1 := by decide
        exact hn h),fun h => False.elim (hp h)⟩)
      (propext ⟨fun _ => hq,fun _ => ?_⟩)⟩
    change chainThreshold 1 1 = chainThreshold 1 2
    decide
  · refine ⟨⊥,Prod.ext (propext ⟨fun h => False.elim (by
        have hh : (0 : Fin 3) = 1 := (AlgebraCongruence.bot_rel_iff _ _ _).1 h
        exact (by decide : (0 : Fin 3) ≠ 1) hh),fun h => False.elim (hp h)⟩)
      (propext ⟨fun h => False.elim (by
        have hh : (1 : Fin 3) = 2 := (AlgebraCongruence.bot_rel_iff _ _ _).1 h
        exact (by decide : (1 : Fin 3) ≠ 2) hh),fun h => False.elim (hq h)⟩)⟩

/-- Math Workspace anchor: h-cf1977d2a2f3e8db chainCongruenceOrderIso. -/
noncomputable def chainCongruenceOrderIso : ChainCon ≃o (Prop × Prop) where
  toEquiv := Equiv.ofBijective chainCongruenceCuts ⟨by
    intro C D h
    exact le_antisymm ((chain_congruence_cuts_order_iff C D).2 h.le)
      ((chain_congruence_cuts_order_iff D C).2 h.ge),chain_congruence_cuts_surjective⟩
  map_rel_iff' := by
    intro C D
    exact (chain_congruence_cuts_order_iff C D).symm

/-- Math Workspace anchor: h-cf1977d2a2f3e8db chain_congruence_card. -/
theorem chain_congruence_card : Nat.card ChainCon = 4 := by
  rw [Nat.card_congr (chainCongruenceOrderIso.toEquiv.trans
      (Equiv.prodCongr Equiv.propEquivBool Equiv.propEquivBool)),
    Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_bool]

/-- Math Workspace anchor: h-cf1977d2a2f3e8db chain_congruence_distributive. -/
theorem chain_congruence_distributive : CongruenceDistributive latticeLanguage (Fin 3) := by
  intro C D E
  apply chainCongruenceOrderIso.le_iff_le.1
  simp only [map_inf,map_sup]
  exact le_sup_inf

/-- Math Workspace anchor: h-cf1977d2a2f3e8db chain_congruences_not_permutable. -/
theorem chain_congruences_not_permutable : ¬ PairwiseLanguageCongruencePermutes latticeLanguage (Fin 3) := by
  intro h
  let C := chainCutCongruence 2
  let D := chainCutCongruence 1
  have hp := h C.val D.val C.property D.property
  have hstep : Relation.Comp C.val.r D.val.r 0 2 :=
    ⟨1,by change chainThreshold 2 0 = chainThreshold 2 1; decide,
      by change chainThreshold 1 1 = chainThreshold 1 2; decide⟩
  rw [hp] at hstep
  obtain ⟨u,hu,hv⟩ := hstep
  change chainThreshold 1 0 = chainThreshold 1 u at hu
  change chainThreshold 2 u = chainThreshold 2 2 at hv
  fin_cases u
  · exact (by decide : chainThreshold 2 0 ≠ chainThreshold 2 2) hv
  · exact (by decide : chainThreshold 1 0 ≠ chainThreshold 1 1) hu
  · exact (by decide : chainThreshold 1 0 ≠ chainThreshold 1 2) hu

/-- Math Workspace anchor: h-cf1977d2a2f3e8db chain_actual_quotient_counterexample. -/
theorem chain_actual_quotient_counterexample : ¬ QuotientGluing latticeLanguage (Fin 3) 3 := by
  intro h
  exact chain_congruences_not_permutable (three_quotient_gluing_criterion.1 h).1

end MathLibrary.UniversalAlgebra.CongruenceCounterexamples
