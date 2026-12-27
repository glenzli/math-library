import MathLibrary.UniversalAlgebra.ManySortedFree
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.EquivFin

namespace MathLibrary.UniversalAlgebra.ManySorted.EmptyContext
open MathLibrary.UniversalAlgebra.ManySorted

/-- Math Workspace anchor: h-cb49631d979625d1 noOperations. -/
def noOperations : Signature.{0,0} Bool where
  Op := Empty
  arity f := Empty.elim f
  input f := Empty.elim f
  output f := Empty.elim f

/-- Math Workspace anchor: h-cb49631d979625d1 shortVariables. -/
def shortVariables : Bool → Type
  | false => Bool
  | true => Empty

/-- Math Workspace anchor: h-cb49631d979625d1 fullVariables. -/
def fullVariables : Bool → Type
  | false => Bool
  | true => Unit

/-- Math Workspace anchor: h-cb49631d979625d1 short_variables_finite. -/
theorem short_variables_finite : Finite (Sigma shortVariables) := by
  letI : ∀ b : Bool, Fintype (shortVariables b) := fun b => by
    cases b <;> dsimp [shortVariables] <;> infer_instance
  infer_instance

/-- Math Workspace anchor: h-cb49631d979625d1 full_variables_finite. -/
theorem full_variables_finite : Finite (Sigma fullVariables) := by
  letI : ∀ b : Bool, Fintype (fullVariables b) := fun b => by
    cases b <;> dsimp [fullVariables] <;> infer_instance
  infer_instance

/-- Math Workspace anchor: h-cb49631d979625d1 shortLeft. -/
def shortLeft : Term noOperations shortVariables false := .var false
/-- Math Workspace anchor: h-cb49631d979625d1 shortRight. -/
def shortRight : Term noOperations shortVariables false := .var true
/-- Math Workspace anchor: h-cb49631d979625d1 fullLeft. -/
def fullLeft : Term noOperations fullVariables false := .var false
/-- Math Workspace anchor: h-cb49631d979625d1 fullRight. -/
def fullRight : Term noOperations fullVariables false := .var true

/-- Math Workspace anchor: h-cb49631d979625d1 equationWithUnusedSort. -/
def equationWithUnusedSort : Equation.{0,0,0} noOperations where
  Variables := fullVariables
  finite := full_variables_finite
  sort := false
  left := fullLeft
  right := fullRight

/-- Math Workspace anchor: h-cb49631d979625d1 equationWithoutUnusedSort. -/
def equationWithoutUnusedSort : Equation.{0,0,0} noOperations where
  Variables := shortVariables
  finite := short_variables_finite
  sort := false
  left := shortLeft
  right := shortRight

/-- Math Workspace anchor: h-cb49631d979625d1 contextAxioms. -/
def contextAxioms : Set (Equation.{0,0,0} noOperations) := {equationWithUnusedSort}

/-- Math Workspace anchor: h-cb49631d979625d1 emptySortModel. -/
def emptySortModel : Algebra.{0,0,0} noOperations where
  Carrier := shortVariables
  op f := Empty.elim f

/-- Math Workspace anchor: h-cb49631d979625d1 empty_sort_model_satisfies_full_context. -/
theorem empty_sort_model_satisfies_full_context : Satisfies emptySortModel equationWithUnusedSort := by
  intro a
  exact Empty.elim (a true ())

/-- Math Workspace anchor: h-cb49631d979625d1 empty_sort_model_models_axioms. -/
theorem empty_sort_model_models_axioms : Models emptySortModel contextAxioms := by
  intro e he
  have he' : e = equationWithUnusedSort := he
  subst e
  exact empty_sort_model_satisfies_full_context

/-- Math Workspace anchor: h-cb49631d979625d1 empty_sort_model_does_not_satisfy_short_context. -/
theorem empty_sort_model_does_not_satisfy_short_context :
    ¬ Satisfies emptySortModel equationWithoutUnusedSort := by
  intro h
  have hneq : false = true := h (fun _ x => x)
  cases hneq

/-- Math Workspace anchor: h-cb49631d979625d1 short_sort_has_no_terms. -/
theorem short_sort_has_no_terms : IsEmpty (Term noOperations shortVariables true) := by
  have h : ∀ (s : Bool) (t : Term noOperations shortVariables s), s = true → False := by
    intro s t
    induction t with
    | @var s x =>
      intro hs
      subst s
      exact Empty.elim x
    | app f ts ih => exact Empty.elim f
  exact ⟨fun t => h true t rfl⟩

/-- Math Workspace anchor: h-cb49631d979625d1 no_full_axiom_instance_in_short_context. -/
theorem no_full_axiom_instance_in_short_context :
    IsEmpty (∀ s, equationWithUnusedSort.Variables s → Term noOperations shortVariables s) :=
  ⟨fun σ => short_sort_has_no_terms.false (σ true ())⟩

/-- Math Workspace anchor: h-cb49631d979625d1 short_context_does_not_derive. -/
theorem short_context_does_not_derive : ¬ Derives contextAxioms shortVariables false shortLeft shortRight := by
  intro h
  have hneq : false = true := derives_sound emptySortModel empty_sort_model_models_axioms
    (fun _ x => x) h
  cases hneq

/-- Math Workspace anchor: h-cb49631d979625d1 short_free_classes_distinct. -/
theorem short_free_classes_distinct :
    freeClass contextAxioms shortLeft ≠ freeClass contextAxioms shortRight := by
  intro h
  exact short_context_does_not_derive ((free_class_eq_iff shortLeft shortRight).1 h)

/-- Math Workspace anchor: h-cb49631d979625d1 short_free_sort_empty. -/
theorem short_free_sort_empty :
    IsEmpty ((freeAlgebra contextAxioms shortVariables).Carrier true) :=
  (free_sort_empty_iff contextAxioms true).2 short_sort_has_no_terms

/-- Math Workspace anchor: h-cb49631d979625d1 fullAxiomSubstitution. -/
def fullAxiomSubstitution (s : Bool) (x : equationWithUnusedSort.Variables s) :
    Term noOperations fullVariables s := .var x

/-- Math Workspace anchor: h-cb49631d979625d1 full_context_one_step. -/
theorem full_context_one_step :
    Derives contextAxioms fullVariables false fullLeft fullRight :=
  Derives.axiomInstance (E:=contextAxioms) equationWithUnusedSort rfl fullAxiomSubstitution

/-- Math Workspace anchor: h-cb49631d979625d1 full_free_classes_equal. -/
theorem full_free_classes_equal :
    freeClass contextAxioms fullLeft = freeClass contextAxioms fullRight :=
  (free_class_eq_iff fullLeft fullRight).2 full_context_one_step

/-- Math Workspace anchor: h-cb49631d979625d1 model_has_distinct_first_sort_elements. -/
theorem model_has_distinct_first_sort_elements :
    ∃ (a b : emptySortModel.Carrier false), a ≠ b :=
  ⟨false,true,Bool.false_ne_true⟩

end MathLibrary.UniversalAlgebra.ManySorted.EmptyContext
