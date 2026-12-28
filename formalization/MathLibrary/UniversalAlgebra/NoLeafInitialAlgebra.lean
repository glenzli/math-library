import MathLibrary.UniversalAlgebra.SyntacticFreeQuotient

namespace MathLibrary.UniversalAlgebra.NoLeafInitialAlgebra

open FirstOrder SemanticFreeQuotient SyntacticFreeQuotient
universe u v x a b
variable {L : Language.{u,v}}
attribute [local instance] termAlgebraStructure

/-- Math Workspace anchor: h-20a1c99448b5ac09 no_term_without_variables_or_constants. -/
theorem no_term_without_variables_or_constants (X : Type x)
    [IsEmpty X] [IsEmpty (L.Functions 0)] : IsEmpty (L.Term X) := by
  refine ⟨?_⟩
  intro t
  induction t with
  | var j => exact isEmptyElim j
  | @func n f ts ih =>
    cases n with
    | zero => exact isEmptyElim f
    | succ n => exact ih 0

/-- Math Workspace anchor: h-20a1c99448b5ac09 term_nonempty_iff_variables_or_constants. -/
theorem term_nonempty_iff_variables_or_constants (X : Type x) :
    Nonempty (L.Term X) ↔ Nonempty X ∨ Nonempty (L.Functions 0) := by
  constructor
  · intro h
    by_contra! hc
    letI : IsEmpty X := hc.1
    letI : IsEmpty (L.Functions 0) := hc.2
    exact (no_term_without_variables_or_constants (L:=L) X).false h.some
  · exact term_nonempty_of_variables_or_constant

/-- Math Workspace anchor: h-20a1c99448b5ac09 firstInputIndex. -/
def firstInputIndex [IsEmpty (L.Functions 0)] {n : ℕ} (f : L.Functions n) : Fin n :=
  match n with
  | 0 => isEmptyElim f
  | _+1 => 0

/-- Math Workspace anchor: h-20a1c99448b5ac09 firstInputStructure. -/
@[reducible] def firstInputStructure (B : Type b) [IsEmpty (L.Functions 0)] : L.Structure B where
  funMap f q := q (firstInputIndex f)
  RelMap _ _ := False

/-- Math Workspace anchor: h-20a1c99448b5ac09 first_input_operation_positive. -/
theorem first_input_operation_positive {B : Type b} [IsEmpty (L.Functions 0)]
    {n : ℕ} (f : L.Functions (n+1)) (q : Fin (n+1) → B) :
    @Language.Structure.funMap L B (firstInputStructure (L:=L) B) _ f q = q 0 := rfl

/-- Math Workspace anchor: h-20a1c99448b5ac09 constantHomToFirstInput. -/
def constantHomToFirstInput {A : Type a} {B : Type b} [L.Structure A]
    [IsEmpty (L.Functions 0)] (hL : L.IsAlgebraic) (z : B) :
    @Language.Hom L A B _ (firstInputStructure (L:=L) B) := by
  letI : L.Structure B := firstInputStructure B
  exact { toFun := fun _ => z,
          map_fun' := fun _ _ => rfl,
          map_rel' := fun r _ _ => (hL _).elim r }

/-- Math Workspace anchor: h-20a1c99448b5ac09 constant_hom_apply. -/
theorem constant_hom_apply {A : Type a} {B : Type b} [L.Structure A]
    [IsEmpty (L.Functions 0)] (hL : L.IsAlgebraic) (z : B) (a : A) :
    constantHomToFirstInput hL z a = z := rfl

/-- Math Workspace anchor: h-20a1c99448b5ac09 distinct_constants_distinct_homs. -/
theorem distinct_constants_distinct_homs {A : Type a} {B : Type b} [L.Structure A] [Nonempty A]
    [IsEmpty (L.Functions 0)] (hL : L.IsAlgebraic) {z w : B} (h : z ≠ w) :
    constantHomToFirstInput (A:=A) hL z ≠ constantHomToFirstInput hL w := by
  intro he
  obtain ⟨a⟩ := ‹Nonempty A›
  exact h (congrArg (fun f : @Language.Hom L A B _ (firstInputStructure (L:=L) B) => f a) he)

/-- Math Workspace anchor: h-20a1c99448b5ac09 two_constant_boolean_homs. -/
theorem two_constant_boolean_homs {A : Type a} [L.Structure A] [Nonempty A]
    [IsEmpty (L.Functions 0)] (hL : L.IsAlgebraic) :
    ∃ f g : @Language.Hom L A Bool _ (firstInputStructure (L:=L) Bool),
      f ≠ g ∧ (∀ a, f a = false) ∧ (∀ a, g a = true) :=
  ⟨constantHomToFirstInput hL false,constantHomToFirstInput hL true,
    distinct_constants_distinct_homs hL Bool.false_ne_true,fun _ => rfl,fun _ => rfl⟩

/-- Math Workspace anchor: h-20a1c99448b5ac09 constant_homs_both_extend_empty_assignment. -/
theorem constant_homs_both_extend_empty_assignment {X : Type x} [IsEmpty X]
    {A : Type a} [L.Structure A] [Nonempty A] [IsEmpty (L.Functions 0)]
    (hL : L.IsAlgebraic) (j : X → A) (q : X → Bool) :
    ∃ f g : @Language.Hom L A Bool _ (firstInputStructure (L:=L) Bool),
      f ≠ g ∧ (∀ x, f (j x) = q x) ∧ (∀ x, g (j x) = q x) :=
  ⟨constantHomToFirstInput hL false,constantHomToFirstInput hL true,
    distinct_constants_distinct_homs hL Bool.false_ne_true,fun x => isEmptyElim x,fun x => isEmptyElim x⟩

/-- Math Workspace anchor: h-20a1c99448b5ac09 no_unique_hom_to_two_point_projection. -/
theorem no_unique_hom_to_two_point_projection {A : Type a} [L.Structure A] [Nonempty A]
    [IsEmpty (L.Functions 0)] (hL : L.IsAlgebraic) :
    ¬ ∃! _f : @Language.Hom L A Bool _ (firstInputStructure (L:=L) Bool), True := by
  rintro ⟨f,_,hf⟩
  exact (distinct_constants_distinct_homs (A:=A) hL Bool.false_ne_true)
    ((hf (constantHomToFirstInput hL false) trivial).trans (hf (constantHomToFirstInput hL true) trivial).symm)

/-- Math Workspace anchor: h-20a1c99448b5ac09 no_initial_nonempty_algebra. -/
theorem no_initial_nonempty_algebra {A : Type a} [L.Structure A] [Nonempty A]
    [IsEmpty (L.Functions 0)] (hL : L.IsAlgebraic) :
    ¬ ∀ (B : Type b) [L.Structure B] [Nonempty B], ∃! _f : A →[L] B, True := by
  intro h
  letI : L.Structure (ULift.{b} Bool) := firstInputStructure _
  have he := h (ULift.{b} Bool)
  obtain ⟨f,_,hf⟩ := he
  have hne : (⟨false⟩ : ULift.{b} Bool) ≠ ⟨true⟩ := by
    intro he; exact Bool.false_ne_true (congrArg ULift.down he)
  exact (distinct_constants_distinct_homs (A:=A) hL hne)
    ((hf (constantHomToFirstInput hL ⟨false⟩) trivial).trans (hf (constantHomToFirstInput hL ⟨true⟩) trivial).symm)

/-- Math Workspace anchor: h-20a1c99448b5ac09 empty_variable_term_algebra_initial. -/
theorem empty_variable_term_algebra_initial (X : Type x) [IsEmpty X]
    (h : Nonempty (L.Functions 0)) :
    Nonempty (L.Term X) ∧
      ∀ (A : Type a) [L.Structure A] [Nonempty A], ∃! _f : L.Term X →[L] A, True := by
  refine ⟨term_nonempty_of_variables_or_constant (Or.inr h),?_⟩
  intro A _ _
  refine ⟨termEvaluationHom (fun x : X => isEmptyElim x),trivial,?_⟩
  intro f _
  exact term_hom_eq_of_generators _ _ (fun x : X => isEmptyElim x)

end MathLibrary.UniversalAlgebra.NoLeafInitialAlgebra
