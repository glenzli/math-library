import MathLibrary.UniversalAlgebra.CongruenceCRT

namespace MathLibrary.UniversalAlgebra.EmptySignatureCongruence

open FirstOrder
attribute [local instance] Language.emptyStructure

local notation "Con(" A ")" => AlgebraCongruence (interpretedFinitaryOperations Language.empty A)

/-- Math Workspace anchor: h-25aaf3bc2612ce73 every_empty_setoid_congruence. -/
theorem every_empty_setoid_congruence {A : Type*} (r : Setoid A) :
    IsLanguageCongruence Language.empty r := by
  refine ⟨r.iseqv,?_⟩
  rintro n f ⟨g,_⟩
  exact Empty.elim g

/-- Math Workspace anchor: h-25aaf3bc2612ce73 emptyCongruenceSetoidIso. -/
def emptyCongruenceSetoidIso (A : Type*) : (Con(A)) ≃o Setoid A where
  toFun C := C.val
  invFun r := ⟨r,every_empty_setoid_congruence r⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

/-- Math Workspace anchor: h-25aaf3bc2612ce73 bool_empty_congruence_bot_or_top. -/
theorem bool_empty_congruence_bot_or_top (C : Con(Bool)) : C = ⊥ ∨ C = ⊤ := by
  classical
  by_cases h : C.val.r false true
  · right
    apply le_antisymm le_top
    apply (AlgebraCongruence.le_iff _).2
    intro a b _
    cases a <;> cases b
    · exact C.val.refl' _
    · exact h
    · exact C.val.symm' h
    · exact C.val.refl' _
  · left
    apply le_antisymm _ bot_le
    apply (AlgebraCongruence.le_iff _).2
    intro a b hab
    apply (AlgebraCongruence.bot_rel_iff _ _ _).2
    cases a <;> cases b
    · rfl
    · exact False.elim (h hab)
    · exact False.elim (h (C.val.symm' hab))
    · rfl

/-- Math Workspace anchor: h-25aaf3bc2612ce73 bool_empty_congruence_bot_ne_top. -/
theorem bool_empty_congruence_bot_ne_top : (⊥ : Con(Bool)) ≠ ⊤ := by
  intro h
  have ht : (⊤ : Con(Bool)).val.r false true := congruence_top_rel _ _
  rw [← h,AlgebraCongruence.bot_rel_iff] at ht
  cases ht

/-- Math Workspace anchor: h-25aaf3bc2612ce73 bool_empty_congruence_distributive. -/
theorem bool_empty_congruence_distributive : CongruenceDistributive Language.empty Bool := by
  intro C D E
  rcases bool_empty_congruence_bot_or_top C with rfl|rfl <;> simp

/-- Math Workspace anchor: h-25aaf3bc2612ce73 empty_term_is_variable. -/
theorem empty_term_is_variable {I : Type*} (t : Language.empty.Term I) :
    ∃ i : I, t = Language.Term.var i := by
  cases t with
  | var i => exact ⟨i,rfl⟩
  | func f _ => exact Empty.elim f

/-- Math Workspace anchor: h-25aaf3bc2612ce73 empty_equation_valid_in_bool_iff_equal. -/
theorem empty_equation_valid_in_bool_iff_equal {I : Type*} (s t : Language.empty.Term I) :
    (∀ x : I → Bool, s.realize x = t.realize x) ↔ s=t := by
  constructor
  · intro h
    classical
    obtain ⟨i,rfl⟩ := empty_term_is_variable s
    obtain ⟨j,rfl⟩ := empty_term_is_variable t
    by_cases hij : i=j
    · rw [hij]
    · have hh := h (fun k => if k=i then false else true)
      change (if i=i then false else true) = (if j=i then false else true) at hh
      simp [Ne.symm hij] at hh
  · rintro rfl x
    rfl

/-- Math Workspace anchor: h-25aaf3bc2612ce73 twoPointEquationalTheory. -/
def twoPointEquationalTheory : EquationalTheory Language.empty :=
  fun _ => {p | ∀ x : _ → Bool, p.1.realize x = p.2.realize x}

/-- Math Workspace anchor: h-25aaf3bc2612ce73 two_point_theory_only_tautologies. -/
theorem two_point_theory_only_tautologies (n : ℕ) (s t : Language.empty.Term (Fin n)) :
    (s,t) ∈ twoPointEquationalTheory n ↔ s=t :=
  empty_equation_valid_in_bool_iff_equal s t

/-- Math Workspace anchor: h-25aaf3bc2612ce73 every_empty_algebra_models_two_point_theory. -/
theorem every_empty_algebra_models_two_point_theory (A : Type*) :
    SatisfiesEquations twoPointEquationalTheory A := by
  intro n s t h x
  rw [(two_point_theory_only_tautologies n s t).1 h]

/-- Math Workspace anchor: h-25aaf3bc2612ce73 every_equational_theory_of_two_points_holds_on_empty_algebras. -/
theorem every_equational_theory_of_two_points_holds_on_empty_algebras
    (E : EquationalTheory Language.empty) (h : SatisfiesEquations E Bool) (A : Type*) :
    SatisfiesEquations E A := by
  intro n s t hst x
  rw [(empty_equation_valid_in_bool_iff_equal s t).1 (h n s t hst)]

/-- Math Workspace anchor: h-25aaf3bc2612ce73 threePointPartition. -/
def threePointPartition (k : Fin 3) : Con(Fin 3) :=
  languageHomKernel ((fun x : Fin 3 => decide (x=k)).emptyHom)

/-- Math Workspace anchor: h-25aaf3bc2612ce73 three_point_partition_relation. -/
theorem three_point_partition_relation (k a b : Fin 3) :
    (threePointPartition k).val.r a b ↔ (a=k ↔ b=k) := by
  change decide (a=k) = decide (b=k) ↔ _
  simp

/-- Math Workspace anchor: h-25aaf3bc2612ce73 three_point_partition_meet_bottom. -/
theorem three_point_partition_meet_bottom {k l : Fin 3} (hkl : k ≠ l) :
    threePointPartition k ⊓ threePointPartition l = ⊥ := by
  apply le_antisymm _ bot_le
  apply (AlgebraCongruence.le_iff _).2
  intro a b hab
  have h1 := (three_point_partition_relation k a b).1
    ((AlgebraCongruence.le_iff _).1 inf_le_left a b hab)
  have h2 := (three_point_partition_relation l a b).1
    ((AlgebraCongruence.le_iff _).1 inf_le_right a b hab)
  have he : a=b := by
    fin_cases k <;> fin_cases l <;> fin_cases a <;> fin_cases b <;> simp_all
  exact (AlgebraCongruence.bot_rel_iff _ a b).2 he

/-- Math Workspace anchor: h-25aaf3bc2612ce73 three_point_partition_join_top. -/
theorem three_point_partition_join_top {k l : Fin 3} (hkl : k ≠ l) :
    threePointPartition k ⊔ threePointPartition l = ⊤ := by
  have hz : ∃ z : Fin 3, z ≠ k ∧ z ≠ l := by
    fin_cases k <;> fin_cases l
    all_goals
      first | contradiction | exact ⟨0,by decide,by decide⟩ |
        exact ⟨1,by decide,by decide⟩ | exact ⟨2,by decide,by decide⟩
  obtain ⟨z,hzk,hzl⟩ := hz
  let D := threePointPartition k ⊔ threePointPartition l
  have hc (a : Fin 3) : D.val.r a z := by
    by_cases ha : a=k
    · have hal : a ≠ l := ha ▸ hkl
      exact (AlgebraCongruence.le_iff _).1 le_sup_right _ _
        ((three_point_partition_relation l a z).2 ⟨fun h => (hal h).elim,fun h => (hzl h).elim⟩)
    · exact (AlgebraCongruence.le_iff _).1 le_sup_left _ _
        ((three_point_partition_relation k a z).2 ⟨fun h => (ha h).elim,fun h => (hzk h).elim⟩)
  apply le_antisymm le_top
  apply (AlgebraCongruence.le_iff _).2
  intro a b _
  exact D.val.trans' (hc a) (D.val.symm' (hc b))

/-- Math Workspace anchor: h-25aaf3bc2612ce73 alpha. -/
def alpha : Con(Fin 3) := threePointPartition 2
/-- Math Workspace anchor: h-25aaf3bc2612ce73 beta. -/
def beta : Con(Fin 3) := threePointPartition 1
/-- Math Workspace anchor: h-25aaf3bc2612ce73 gamma. -/
def gamma : Con(Fin 3) := threePointPartition 0

/-- Math Workspace anchor: h-25aaf3bc2612ce73 alpha_explicit. -/
theorem alpha_explicit (a b : Fin 3) :
    alpha.val.r a b ↔ (a=2 ↔ b=2) := three_point_partition_relation 2 a b

/-- Math Workspace anchor: h-25aaf3bc2612ce73 beta_explicit. -/
theorem beta_explicit (a b : Fin 3) :
    beta.val.r a b ↔ (a=1 ↔ b=1) := three_point_partition_relation 1 a b

/-- Math Workspace anchor: h-25aaf3bc2612ce73 gamma_explicit. -/
theorem gamma_explicit (a b : Fin 3) :
    gamma.val.r a b ↔ (a=0 ↔ b=0) := three_point_partition_relation 0 a b

/-- Math Workspace anchor: h-25aaf3bc2612ce73 alpha_nonzero. -/
theorem alpha_nonzero : (⊥ : Con(Fin 3)) < alpha := by
  apply bot_lt_iff_ne_bot.2
  intro he
  have h : alpha.val.r 0 1 := (alpha_explicit _ _).2 (by decide)
  rw [he,AlgebraCongruence.bot_rel_iff] at h
  exact (by decide : (0 : Fin 3) ≠ 1) h

/-- Math Workspace anchor: h-25aaf3bc2612ce73 three_point_distributive_left. -/
theorem three_point_distributive_left :
    alpha ⊓ (beta ⊔ gamma) = alpha := by
  rw [show beta ⊔ gamma = ⊤ from three_point_partition_join_top (by decide),inf_top_eq]

/-- Math Workspace anchor: h-25aaf3bc2612ce73 three_point_distributive_right. -/
theorem three_point_distributive_right :
    (alpha ⊓ beta) ⊔ (alpha ⊓ gamma) = ⊥ := by
  rw [show alpha ⊓ beta = ⊥ from three_point_partition_meet_bottom (by decide),
    show alpha ⊓ gamma = ⊥ from three_point_partition_meet_bottom (by decide),sup_idem]

/-- Math Workspace anchor: h-25aaf3bc2612ce73 three_point_distributive_failure. -/
theorem three_point_distributive_failure :
    alpha ⊓ (beta ⊔ gamma) ≠ (alpha ⊓ beta) ⊔ (alpha ⊓ gamma) := by
  rw [three_point_distributive_left,three_point_distributive_right]
  exact alpha_nonzero.ne'

/-- Math Workspace anchor: h-25aaf3bc2612ce73 three_point_empty_congruence_not_distributive. -/
theorem three_point_empty_congruence_not_distributive :
    ¬ CongruenceDistributive Language.empty (Fin 3) := by
  intro h
  letI := congruenceDistribLattice h
  exact three_point_distributive_failure (inf_sup_left _ _ _)

/-- Math Workspace anchor: h-25aaf3bc2612ce73 two_point_generated_equational_class_not_distributive. -/
theorem two_point_generated_equational_class_not_distributive :
    ¬ EquationalCongruenceDistributive twoPointEquationalTheory := by
  intro h
  have he := h (Fin 3) inferInstance (every_empty_algebra_models_two_point_theory (Fin 3))
    alpha.val beta.val gamma.val alpha.property beta.property gamma.property
  apply three_point_distributive_failure
  apply (emptyCongruenceSetoidIso (Fin 3)).injective
  rw [map_inf,map_sup,map_sup,map_inf,map_inf]
  exact he

/-- Math Workspace anchor: h-25aaf3bc2612ce73 no_distributive_equational_class_contains_two_point_empty_algebra. -/
theorem no_distributive_equational_class_contains_two_point_empty_algebra
    (E : EquationalTheory Language.empty) (hE : SatisfiesEquations E Bool) :
    ¬ EquationalCongruenceDistributive E := by
  intro h
  have he := h (Fin 3) inferInstance
    (every_equational_theory_of_two_points_holds_on_empty_algebras E hE (Fin 3))
    alpha.val beta.val gamma.val alpha.property beta.property gamma.property
  apply three_point_distributive_failure
  apply (emptyCongruenceSetoidIso (Fin 3)).injective
  rw [map_inf,map_sup,map_sup,map_inf,map_inf]
  exact he

end MathLibrary.UniversalAlgebra.EmptySignatureCongruence
