import MathLibrary.UniversalAlgebra.UnaryCongruenceInstances

namespace MathLibrary.UniversalAlgebra.UnaryInvolutionInitial
open FirstOrder HSPPreservation SyntacticFreeQuotient SemanticFreeQuotient UnaryCongruenceInstances
universe u
attribute [local instance] termAlgebraStructure languageQuotientStructure

/-- Math Workspace anchor: h-4ff498f8d39408ee involutionEquation. -/
def involutionEquation : FixedEquations unaryLanguage Unit := {(stepTerm (stepTerm xTerm),xTerm)}

/-- Math Workspace anchor: h-4ff498f8d39408ee involution_equation_iff. -/
theorem involution_equation_iff {A : Type u} [unaryLanguage.Structure A] :
    ModelsFixedEquations involutionEquation A ↔ ∀ a : A, actualStep (actualStep a) = a := by
  constructor
  · intro h a
    have he := h (stepTerm (stepTerm xTerm)) xTerm (by simp [involutionEquation]) (fun _ => a)
    simpa only [step_term_realize,xTerm,Language.Term.realize_var] using he
  · intro h s t hst q
    have he : (s,t) = (stepTerm (stepTerm xTerm),xTerm) := by simpa [involutionEquation] using hst
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    rw [step_term_realize,step_term_realize,h]

/-- Math Workspace anchor: h-4ff498f8d39408ee GroundTerm. -/
abbrev GroundTerm := unaryLanguage.Term PEmpty.{1}
/-- Math Workspace anchor: h-4ff498f8d39408ee InvolutionFree. -/
abbrev InvolutionFree := SyntacticFree involutionEquation PEmpty.{1}

/-- Math Workspace anchor: h-4ff498f8d39408ee eClass. -/
def eClass : InvolutionFree := Quotient.mk _ (eTerm : GroundTerm)
/-- Math Workspace anchor: h-4ff498f8d39408ee seClass. -/
def seClass : InvolutionFree := Quotient.mk _ (stepTerm (eTerm : GroundTerm))

/-- Math Workspace anchor: h-4ff498f8d39408ee ground_term_iterated_step. -/
theorem ground_term_iterated_step (t : GroundTerm) :
    ∃ n : ℕ, t = iteratedStep eTerm n := by
  induction t with
  | var j => exact PEmpty.elim j
  | func f ts ih =>
    cases f with
    | constant =>
      have he : ts = Fin.elim0 := funext fun i => Fin.elim0 i
      subst ts
      exact ⟨0,rfl⟩
    | step =>
      have he : ts = ![ts 0] := by funext i; fin_cases i; rfl
      obtain ⟨n,hn⟩ := ih 0
      exact ⟨n+1,by rw [he]; change stepTerm (ts 0) = stepTerm (iteratedStep eTerm n); rw [hn]⟩

/-- Math Workspace anchor: h-4ff498f8d39408ee involution_free_nonempty. -/
theorem involution_free_nonempty : Nonempty InvolutionFree := ⟨eClass⟩

/-- Math Workspace anchor: h-4ff498f8d39408ee involution_free_models. -/
theorem involution_free_models : ModelsFixedEquations involutionEquation InvolutionFree :=
  syntactic_quotient_models involutionEquation unary_language_algebraic PEmpty.{1}

/-- Math Workspace anchor: h-4ff498f8d39408ee double_step_class_eq. -/
theorem double_step_class_eq (r : GroundTerm) :
    (Quotient.mk (syntacticCongruence involutionEquation PEmpty.{1}).val (stepTerm (stepTerm r)) : InvolutionFree) =
      Quotient.mk _ r := by
  have he := syntactic_congruence_contains_instances involutionEquation (stepTerm (stepTerm xTerm))
    xTerm (by simp [involutionEquation]) (fun _ => r)
  rw [step_term_subst,step_term_subst] at he
  exact Quotient.sound he

/-- Math Workspace anchor: h-4ff498f8d39408ee ground_quotient_e. -/
theorem ground_quotient_e : (actualE : InvolutionFree) = eClass := by
  unfold actualE eClass eTerm
  have he := language_quotient_funMap_mk (syntacticCongruence involutionEquation PEmpty.{1}).property
    UnarySymbol.constant Fin.elim0
  have hq : (fun i : Fin 0 => Quotient.mk (syntacticCongruence involutionEquation PEmpty.{1}).val
      (Fin.elim0 i : GroundTerm)) = Fin.elim0 := funext fun i => Fin.elim0 i
  rw [hq] at he
  exact he

/-- Math Workspace anchor: h-4ff498f8d39408ee ground_quotient_step. -/
theorem ground_quotient_step (t : GroundTerm) :
    actualStep (Quotient.mk (syntacticCongruence involutionEquation PEmpty.{1}).val t) =
      (Quotient.mk _ (stepTerm t) : InvolutionFree) := by
  unfold actualStep stepTerm
  have he := language_quotient_funMap_mk (syntacticCongruence involutionEquation PEmpty.{1}).property
    UnarySymbol.step ![t]
  have hq : (fun i : Fin 1 => Quotient.mk (syntacticCongruence involutionEquation PEmpty.{1}).val
      (![t] i)) = ![Quotient.mk (syntacticCongruence involutionEquation PEmpty.{1}).val t] := by
    funext i
    fin_cases i
    rfl
  rw [hq] at he
  exact he

/-- Math Workspace anchor: h-4ff498f8d39408ee ground_quotient_step_e. -/
theorem ground_quotient_step_e : actualStep eClass = seClass := ground_quotient_step eTerm

/-- Math Workspace anchor: h-4ff498f8d39408ee ground_quotient_step_se. -/
theorem ground_quotient_step_se : actualStep seClass = eClass := by
  unfold seClass
  rw [ground_quotient_step]
  exact double_step_class_eq eTerm

/-- Math Workspace anchor: h-4ff498f8d39408ee iterated_ground_class_cases. -/
theorem iterated_ground_class_cases (n : ℕ) :
    (Quotient.mk (syntacticCongruence involutionEquation PEmpty.{1}).val (iteratedStep eTerm n) : InvolutionFree) = eClass ∨
      Quotient.mk _ (iteratedStep eTerm n) = seClass := by
  induction n with
  | zero => exact Or.inl rfl
  | succ n ih =>
    change Quotient.mk _ (stepTerm (iteratedStep eTerm n)) = eClass ∨ _ = seClass
    rw [← ground_quotient_step]
    rcases ih with h|h
    · right
      change (Quotient.mk _ (stepTerm (iteratedStep eTerm n)) : InvolutionFree) = seClass
      rw [← ground_quotient_step]
      exact (congrArg (fun z : InvolutionFree => actualStep z) h).trans ground_quotient_step_e
    · left
      exact (congrArg (fun z : InvolutionFree => actualStep z) h).trans ground_quotient_step_se

/-- Math Workspace anchor: h-4ff498f8d39408ee ground_classes_exhausted. -/
theorem ground_classes_exhausted (z : InvolutionFree) : z=eClass ∨ z=seClass := by
  obtain ⟨t,rfl⟩ := Quotient.exists_rep z
  obtain ⟨n,rfl⟩ := ground_term_iterated_step t
  exact iterated_ground_class_cases n

/-- Math Workspace anchor: h-4ff498f8d39408ee boolFlipModel. -/
@[reducible] def boolFlipModel : unaryLanguage.Structure Bool := unaryStructure Bool false Bool.not

/-- Math Workspace anchor: h-4ff498f8d39408ee bool_flip_model_is_involution. -/
theorem bool_flip_model_is_involution :
    @ModelsFixedEquations unaryLanguage Unit involutionEquation Bool boolFlipModel := by
  letI : unaryLanguage.Structure Bool := boolFlipModel
  exact involution_equation_iff.2 (fun a => Bool.not_not a)

/-- Math Workspace anchor: h-4ff498f8d39408ee involutionEmptyExtension. -/
noncomputable def involutionEmptyExtension {A : Type u} [unaryLanguage.Structure A]
    (hA : ModelsFixedEquations involutionEquation A) : InvolutionFree →[unaryLanguage] A :=
  syntacticExtension involutionEquation hA (fun x : PEmpty.{1} => PEmpty.elim x)

/-- Math Workspace anchor: h-4ff498f8d39408ee involution_empty_extension_unique. -/
theorem involution_empty_extension_unique {A : Type u} [unaryLanguage.Structure A]
    (hA : ModelsFixedEquations involutionEquation A) (f : InvolutionFree →[unaryLanguage] A) :
    f = involutionEmptyExtension hA :=
  syntactic_extension_unique involutionEquation unary_language_algebraic hA _ f (fun x : PEmpty.{1} => PEmpty.elim x)

/-- Math Workspace anchor: h-4ff498f8d39408ee involution_empty_extension_on_e. -/
theorem involution_empty_extension_on_e {A : Type u} [unaryLanguage.Structure A]
    (hA : ModelsFixedEquations involutionEquation A) : involutionEmptyExtension hA eClass = actualE := by
  unfold involutionEmptyExtension eClass
  rw [syntactic_extension_on_term,e_term_realize]

/-- Math Workspace anchor: h-4ff498f8d39408ee involution_empty_extension_on_se. -/
theorem involution_empty_extension_on_se {A : Type u} [unaryLanguage.Structure A]
    (hA : ModelsFixedEquations involutionEquation A) :
    involutionEmptyExtension hA seClass = actualStep actualE := by
  unfold involutionEmptyExtension seClass
  rw [syntactic_extension_on_term,step_term_realize,e_term_realize]

/-- Math Workspace anchor: h-4ff498f8d39408ee groundTestHom. -/
noncomputable def groundTestHom : @Language.Hom unaryLanguage InvolutionFree Bool _ boolFlipModel := by
  letI : unaryLanguage.Structure Bool := boolFlipModel
  exact involutionEmptyExtension bool_flip_model_is_involution

/-- Math Workspace anchor: h-4ff498f8d39408ee ground_test_e. -/
theorem ground_test_e : groundTestHom eClass = false := rfl
/-- Math Workspace anchor: h-4ff498f8d39408ee ground_test_se. -/
theorem ground_test_se : groundTestHom seClass = true := rfl

/-- Math Workspace anchor: h-4ff498f8d39408ee ground_classes_distinct. -/
theorem ground_classes_distinct : eClass ≠ seClass := by
  intro he
  exact Bool.false_ne_true (congrArg groundTestHom he)

/-- Math Workspace anchor: h-4ff498f8d39408ee ground_test_bijective. -/
theorem ground_test_bijective : Function.Bijective groundTestHom := by
  constructor
  · intro a b h
    rcases ground_classes_exhausted a with rfl|rfl <;> rcases ground_classes_exhausted b with rfl|rfl
    · rfl
    · exact (Bool.false_ne_true h).elim
    · exact (Bool.false_ne_true h.symm).elim
    · rfl
  · intro b
    cases b
    · exact ⟨eClass,rfl⟩
    · exact ⟨seClass,rfl⟩

/-- Math Workspace anchor: h-4ff498f8d39408ee groundTwoPointEquiv. -/
noncomputable def groundTwoPointEquiv : @Language.Equiv unaryLanguage InvolutionFree Bool _ boolFlipModel := by
  letI : unaryLanguage.Structure Bool := boolFlipModel
  exact algebraHomEquivOfBijective unary_language_algebraic groundTestHom ground_test_bijective

/-- Math Workspace anchor: h-4ff498f8d39408ee ground_card_two. -/
theorem ground_card_two : Nat.card InvolutionFree = 2 := by
  letI : unaryLanguage.Structure Bool := boolFlipModel
  rw [Nat.card_congr groundTwoPointEquiv.toEquiv,Nat.card_eq_fintype_card]
  rfl

/-- Math Workspace anchor: h-4ff498f8d39408ee involution_empty_unique_hom. -/
theorem involution_empty_unique_hom {A : Type u} [unaryLanguage.Structure A]
    (hA : ModelsFixedEquations involutionEquation A) :
    ∃! _f : InvolutionFree →[unaryLanguage] A, True :=
  ⟨involutionEmptyExtension hA,trivial,fun f _ => involution_empty_extension_unique hA f⟩

/-- Math Workspace anchor: h-4ff498f8d39408ee involution_empty_hom_injective_iff. -/
theorem involution_empty_hom_injective_iff {A : Type u} [unaryLanguage.Structure A]
    (hA : ModelsFixedEquations involutionEquation A) :
    Function.Injective (involutionEmptyExtension hA) ↔ (actualE : A) ≠ actualStep actualE := by
  constructor
  · intro h he
    apply ground_classes_distinct
    apply h
    exact (involution_empty_extension_on_e hA).trans (he.trans (involution_empty_extension_on_se hA).symm)
  · intro h a b he
    rcases ground_classes_exhausted a with rfl|rfl <;> rcases ground_classes_exhausted b with rfl|rfl
    · rfl
    · exact (h ((involution_empty_extension_on_e hA).symm.trans (he.trans (involution_empty_extension_on_se hA)))).elim
    · exact (h ((involution_empty_extension_on_e hA).symm.trans (he.symm.trans (involution_empty_extension_on_se hA)))).elim
    · rfl

/-- Math Workspace anchor: h-4ff498f8d39408ee involution_empty_hom_surjective_iff. -/
theorem involution_empty_hom_surjective_iff {A : Type u} [unaryLanguage.Structure A]
    (hA : ModelsFixedEquations involutionEquation A) :
    Function.Surjective (involutionEmptyExtension hA) ↔
      ∀ a : A, a=actualE ∨ a=actualStep actualE := by
  constructor
  · intro h a
    obtain ⟨b,rfl⟩ := h a
    rcases ground_classes_exhausted b with rfl|rfl
    · exact Or.inl (involution_empty_extension_on_e hA)
    · exact Or.inr (involution_empty_extension_on_se hA)
  · intro h a
    rcases h a with he|he
    · exact ⟨eClass,(involution_empty_extension_on_e hA).trans he.symm⟩
    · exact ⟨seClass,(involution_empty_extension_on_se hA).trans he.symm⟩

/-- Math Workspace anchor: h-4ff498f8d39408ee any_involution_hom_injective_iff. -/
theorem any_involution_hom_injective_iff {A : Type u} [unaryLanguage.Structure A]
    (hA : ModelsFixedEquations involutionEquation A) (f : InvolutionFree →[unaryLanguage] A) :
    Function.Injective f ↔ (actualE : A) ≠ actualStep actualE := by
  rw [involution_empty_extension_unique hA f,involution_empty_hom_injective_iff]

/-- Math Workspace anchor: h-4ff498f8d39408ee any_involution_hom_surjective_iff. -/
theorem any_involution_hom_surjective_iff {A : Type u} [unaryLanguage.Structure A]
    (hA : ModelsFixedEquations involutionEquation A) (f : InvolutionFree →[unaryLanguage] A) :
    Function.Surjective f ↔ ∀ a : A, a=actualE ∨ a=actualStep actualE := by
  rw [involution_empty_extension_unique hA f,involution_empty_hom_surjective_iff]

end MathLibrary.UniversalAlgebra.UnaryInvolutionInitial
