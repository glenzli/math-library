import MathLibrary.UniversalAlgebra.CongruenceCounterexamples

namespace MathLibrary.UniversalAlgebra.TwoChainMalcevObstruction

open FirstOrder CongruenceCounterexamples
attribute [local instance] latticeStructure

/-- Math Workspace anchor: h-ba2ce784254e740d bool_setoid_eq_bot_or_top. -/
theorem bool_setoid_eq_bot_or_top (r : Setoid Bool) : r = ⊥ ∨ r = ⊤ := by
  by_cases h : r.r false true
  · right
    ext x y
    change r.r x y ↔ True
    refine ⟨fun _ => trivial,fun _ => ?_⟩
    cases x <;> cases y
    · exact r.refl' _
    · exact h
    · exact r.symm' h
    · exact r.refl' _
  · left
    ext x y
    change r.r x y ↔ x=y
    cases x <;> cases y
    · exact ⟨fun _ => rfl,fun _ => r.refl' _⟩
    · exact ⟨fun h' => False.elim (h h'),fun h' => Bool.noConfusion h'⟩
    · exact ⟨fun h' => False.elim (h (r.symm' h')),fun h' => Bool.noConfusion h'⟩
    · exact ⟨fun _ => rfl,fun _ => r.refl' _⟩

/-- Math Workspace anchor: h-ba2ce784254e740d equality_setoid_permutes. -/
theorem equality_setoid_permutes {A : Type*} (r : Setoid A) : SetoidPermutes ⊥ r := by
  funext a b
  apply propext
  constructor
  · rintro ⟨c,hac,hcb⟩
    change a=c at hac
    subst c
    exact ⟨b,hcb,rfl⟩
  · rintro ⟨c,hac,hcb⟩
    change c=b at hcb
    subst c
    exact ⟨a,rfl,hac⟩

/-- Math Workspace anchor: h-ba2ce784254e740d two_chain_congruences_permute. -/
theorem two_chain_congruences_permute : PairwiseLanguageCongruencePermutes latticeLanguage Bool := by
  intro r s _ _
  rcases bool_setoid_eq_bot_or_top r with hr|hr
  · rw [hr]
    exact equality_setoid_permutes s
  · rcases bool_setoid_eq_bot_or_top s with hs|hs
    · rw [hs]
      exact setoid_permutes_symm (equality_setoid_permutes r)
    · rw [hr,hs]
      rfl

/-- Math Workspace anchor: h-ba2ce784254e740d twoChainTheory. -/
def twoChainTheory : EquationalTheory latticeLanguage :=
  fun n => {st | ∀ x : Fin n → Bool, st.1.realize x = st.2.realize x}

/-- Math Workspace anchor: h-ba2ce784254e740d two_chain_models_theory. -/
theorem two_chain_models_theory : SatisfiesEquations twoChainTheory Bool := by
  intro n s t h
  exact h

/-- Math Workspace anchor: h-ba2ce784254e740d twoChainFirstProjection. -/
noncomputable def twoChainFirstProjection : (Bool × Bool) →[latticeLanguage] Bool where
  toFun := Prod.fst
  map_fun' := by intro n f x; cases f <;> rfl
  map_rel' := fun r _ _ => Empty.elim r

/-- Math Workspace anchor: h-ba2ce784254e740d twoChainSecondProjection. -/
noncomputable def twoChainSecondProjection : (Bool × Bool) →[latticeLanguage] Bool where
  toFun := Prod.snd
  map_fun' := by intro n f x; cases f <;> rfl
  map_rel' := fun r _ _ => Empty.elim r

/-- Math Workspace anchor: h-ba2ce784254e740d two_chain_square_models_theory. -/
theorem two_chain_square_models_theory :
    SatisfiesEquations twoChainTheory (Bool × Bool) := by
  intro n s t h x
  have he (f : (Bool × Bool) →[latticeLanguage] Bool) :
      f (s.realize x) = f (t.realize x) := calc
    _ = s.realize (f ∘ x) := (Language.HomClass.realize_term f).symm
    _ = t.realize (f ∘ x) := h _
    _ = _ := Language.HomClass.realize_term f
  exact Prod.ext (he twoChainFirstProjection) (he twoChainSecondProjection)

/-- Math Workspace anchor: h-ba2ce784254e740d chainSquareMap. -/
def chainSquareMap : Fin 3 → Bool × Bool := ![(false,false),(false,true),(true,true)]

/-- Math Workspace anchor: h-ba2ce784254e740d chain_square_map_injective. -/
theorem chain_square_map_injective : Function.Injective chainSquareMap := by decide

/-- Math Workspace anchor: h-ba2ce784254e740d chain_square_map_meet. -/
theorem chain_square_map_meet :
    ∀ x y : Fin 3, chainSquareMap (x ⊓ y) = chainSquareMap x ⊓ chainSquareMap y := by decide

/-- Math Workspace anchor: h-ba2ce784254e740d chain_square_map_join. -/
theorem chain_square_map_join :
    ∀ x y : Fin 3, chainSquareMap (x ⊔ y) = chainSquareMap x ⊔ chainSquareMap y := by decide

/-- Math Workspace anchor: h-ba2ce784254e740d chainSquareEmbedding. -/
noncomputable def chainSquareEmbedding : (Fin 3) ↪[latticeLanguage] (Bool × Bool) where
  toFun := chainSquareMap
  inj' := chain_square_map_injective
  map_fun' := by
    intro n f x
    cases f with
    | meet => exact chain_square_map_meet _ _
    | join => exact chain_square_map_join _ _
  map_rel' := fun r _ => Empty.elim r

/-- Math Workspace anchor: h-ba2ce784254e740d threeChainSubalgebra. -/
noncomputable def threeChainSubalgebra : latticeLanguage.Substructure (Bool × Bool) :=
  chainSquareEmbedding.toHom.range

/-- Math Workspace anchor: h-ba2ce784254e740d three_chain_subalgebra_membership. -/
theorem three_chain_subalgebra_membership (b : Bool × Bool) :
    b ∈ threeChainSubalgebra ↔ b=(false,false) ∨ b=(false,true) ∨ b=(true,true) := by
  change (∃ x : Fin 3,chainSquareMap x=b) ↔ _
  constructor
  · rintro ⟨x,hx⟩
    fin_cases x
    · exact Or.inl hx.symm
    · exact Or.inr (Or.inl hx.symm)
    · exact Or.inr (Or.inr hx.symm)
  · rintro (rfl|rfl|rfl)
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩

/-- Math Workspace anchor: h-ba2ce784254e740d three_chain_subalgebra_has_endpoints. -/
theorem three_chain_subalgebra_has_endpoints :
    (false,false) ∈ threeChainSubalgebra ∧ (true,true) ∈ threeChainSubalgebra :=
  ⟨(three_chain_subalgebra_membership _).2 (Or.inl rfl),
    (three_chain_subalgebra_membership _).2 (Or.inr (Or.inr rfl))⟩

/-- Math Workspace anchor: h-ba2ce784254e740d threeChainSubalgebraEquiv. -/
noncomputable def threeChainSubalgebraEquiv :
    (Fin 3) ≃[latticeLanguage] threeChainSubalgebra :=
  chainSquareEmbedding.equivRange

/-- Math Workspace anchor: h-ba2ce784254e740d three_chain_subalgebra_card. -/
theorem three_chain_subalgebra_card : Nat.card threeChainSubalgebra = 3 := by
  rw [Nat.card_congr threeChainSubalgebraEquiv.toEquiv.symm]
  simp

/-- Math Workspace anchor: h-ba2ce784254e740d three_chain_subalgebra_models_theory. -/
theorem three_chain_subalgebra_models_theory :
    SatisfiesEquations twoChainTheory threeChainSubalgebra := by
  intro n s t h x
  let f := threeChainSubalgebra.subtype
  apply f.injective
  calc
    _ = s.realize (f ∘ x) := (Language.HomClass.realize_term f).symm
    _ = t.realize (f ∘ x) := two_chain_square_models_theory n s t h _
    _ = _ := Language.HomClass.realize_term f

/-- Math Workspace anchor: h-ba2ce784254e740d three_chain_models_theory. -/
theorem three_chain_models_theory : SatisfiesEquations twoChainTheory (Fin 3) := by
  intro n s t h x
  apply chainSquareEmbedding.injective
  calc
    _ = s.realize (chainSquareEmbedding ∘ x) := (Language.HomClass.realize_term chainSquareEmbedding).symm
    _ = t.realize (chainSquareEmbedding ∘ x) :=
      two_chain_square_models_theory n s t h _
    _ = _ := Language.HomClass.realize_term chainSquareEmbedding

/-- Math Workspace anchor: h-ba2ce784254e740d two_chain_generated_class_not_permutable. -/
theorem two_chain_generated_class_not_permutable : ¬ EquationalPermutable twoChainTheory := by
  intro h
  exact chain_congruences_not_permutable (h (Fin 3) inferInstance three_chain_models_theory)

/-- Math Workspace anchor: h-ba2ce784254e740d two_chain_generated_class_no_malcev. -/
theorem two_chain_generated_class_no_malcev : ¬ EquationalMalcevTerm twoChainTheory := by
  intro h
  exact two_chain_generated_class_not_permutable (equational_permutable_from_malcev h)

/-- Math Workspace anchor: h-ba2ce784254e740d generator_vs_class_malcev_obstruction. -/
theorem generator_vs_class_malcev_obstruction :
    PairwiseLanguageCongruencePermutes latticeLanguage Bool ∧
      ¬ EquationalMalcevTerm twoChainTheory :=
  ⟨two_chain_congruences_permute,two_chain_generated_class_no_malcev⟩

end MathLibrary.UniversalAlgebra.TwoChainMalcevObstruction
