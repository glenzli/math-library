import MathLibrary.UniversalAlgebra.SortedRetraction
import MathLibrary.UniversalAlgebra.ManySortedMonad

namespace MathLibrary.UniversalAlgebra.ManySorted.RetractionMonad
open SortedRetraction

/-- Math Workspace anchor: h-10e901341f250e56 innerFamily. -/
abbrev innerFamily := termFamily equations generators
/-- Math Workspace anchor: h-10e901341f250e56 outerFamily. -/
abbrev outerFamily := termFamily equations innerFamily

/-- Math Workspace anchor: h-10e901341f250e56 aClass. -/
def aClass : innerFamily .D := freeClass equations (pTerm eTerm)
/-- Math Workspace anchor: h-10e901341f250e56 bClass. -/
def bClass : innerFamily .L := freeClass equations (lambdaTerm (pTerm eTerm))
/-- Math Workspace anchor: h-10e901341f250e56 eClass. -/
def eClass : innerFamily .L := freeClass equations eTerm

/-- Math Workspace anchor: h-10e901341f250e56 outerClass. -/
def outerClass (x : innerFamily .L) : outerFamily .D :=
  freeClass equations (pTerm (.var x))

/-- Math Workspace anchor: h-10e901341f250e56 flatten_p_b. -/
theorem flatten_p_b :
    flatten equations generators .D (outerClass bClass) = aClass := by
  change (freeAlgebra equations generators).op Op.p (fun _ => bClass) = aClass
  have he : (freeAlgebra equations generators).op Op.p (fun _ => bClass) =
      freeClass equations (pTerm (lambdaTerm (pTerm eTerm))) :=
    free_class_op equations Op.p (fun _ => lambdaTerm (pTerm eTerm))
  rw [he]
  exact Quotient.sound (derive_retraction (pTerm eTerm))

/-- Math Workspace anchor: h-10e901341f250e56 firstInsertion. -/
def firstInsertion : outerFamily .D := freeGenerator equations .D aClass

/-- Math Workspace anchor: h-10e901341f250e56 secondInsertion. -/
noncomputable def secondInsertion : outerFamily .D :=
  rename equations (freeGenerator equations : ∀ s, generators s → innerFamily s) .D aClass

/-- Math Workspace anchor: h-10e901341f250e56 first_insertion_formula. -/
theorem first_insertion_formula :
    firstInsertion = freeClass equations (.var aClass) := rfl

/-- Math Workspace anchor: h-10e901341f250e56 second_insertion_formula. -/
theorem second_insertion_formula :
    secondInsertion = outerClass eClass := by
  change (freeAlgebra equations innerFamily).op Op.p
    (fun _ => freeGenerator equations .L (freeGenerator equations .L ())) = outerClass eClass
  exact free_class_op equations Op.p (fun _ => Term.var eClass)

/-- Math Workspace anchor: h-10e901341f250e56 separatingModel. -/
def separatingModel : Algebra.{0,0,0} sig where
  Carrier := fun _ => Bool
  op _ a := a 0

/-- Math Workspace anchor: h-10e901341f250e56 separating_model_satisfies. -/
theorem separating_model_satisfies : Models separatingModel equations := by
  intro e he
  have h : e = retractionEquation := he
  subst e
  intro a
  rfl

/-- Math Workspace anchor: h-10e901341f250e56 separatingAssignment. -/
def separatingAssignment (s : DLSort) (_ : innerFamily s) : separatingModel.Carrier s :=
  match s with
  | .D => false
  | .L => true

/-- Math Workspace anchor: h-10e901341f250e56 outerEvaluation. -/
noncomputable def outerEvaluation : Hom (freeAlgebra equations innerFamily) separatingModel :=
  freeEvaluation equations separatingModel separating_model_satisfies separatingAssignment

/-- Math Workspace anchor: h-10e901341f250e56 first_insertion_value. -/
theorem first_insertion_value :
    outerEvaluation.map .D firstInsertion = false := rfl

/-- Math Workspace anchor: h-10e901341f250e56 second_insertion_value. -/
theorem second_insertion_value :
    outerEvaluation.map .D secondInsertion = true := by
  rw [second_insertion_formula]
  rfl

/-- Math Workspace anchor: h-10e901341f250e56 two_insertions_distinct. -/
theorem two_insertions_distinct : firstInsertion ≠ secondInsertion := by
  intro h
  have he := congrArg (outerEvaluation.map .D) h
  rw [first_insertion_value,second_insertion_value] at he
  contradiction

/-- Math Workspace anchor: h-10e901341f250e56 flatten_first_insertion. -/
theorem flatten_first_insertion :
    flatten equations generators .D firstInsertion = aClass :=
  flatten_generator equations generators .D aClass

/-- Math Workspace anchor: h-10e901341f250e56 flatten_second_insertion. -/
theorem flatten_second_insertion :
    flatten equations generators .D secondInsertion = aClass :=
  flatten_unit_right equations generators .D aClass

/-- Math Workspace anchor: h-10e901341f250e56 flatten_named_p_e. -/
theorem flatten_named_p_e :
    flatten equations generators .D (outerClass eClass) = aClass := by
  change (freeAlgebra equations generators).op Op.p (fun _ => eClass) = aClass
  exact free_class_op equations Op.p (fun _ => eTerm)

/-- Math Workspace anchor: h-10e901341f250e56 two_insertions_same_after_flatten. -/
theorem two_insertions_same_after_flatten :
    flatten equations generators .D firstInsertion =
      flatten equations generators .D secondInsertion :=
  flatten_first_insertion.trans flatten_second_insertion.symm

end MathLibrary.UniversalAlgebra.ManySorted.RetractionMonad
