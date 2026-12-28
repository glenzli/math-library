import MathLibrary.UniversalAlgebra.ManySortedWordMonad
import MathLibrary.UniversalAlgebra.ManySortedMonadAlgebra

namespace MathLibrary.UniversalAlgebra.ManySorted.NonunitalWordHom
open WordMonad

/-- Math Workspace anchor: h-e1034cb56fa0c877 booleanAndAlgebra. -/
@[reducible] def booleanAndAlgebra : Algebra.{0,0,0} monoidSignature where
  Carrier _ := Bool
  op f := match f with
    | .one => fun _ => true
    | .mul => fun a => a 0 && a 1

/-- Math Workspace anchor: h-e1034cb56fa0c877 boolean_and_models. -/
theorem boolean_and_models : Models booleanAndAlgebra monoidEquations := by
  intro e he
  rcases he with rfl|rfl|rfl
  · intro a
    change (∀ s : Unit, Fin 3 → Bool) at a
    change (a () 0 && a () 1 && a () 2) = (a () 0 && (a () 1 && a () 2))
    exact Bool.and_assoc _ _ _
  · intro a
    exact Bool.true_and _
  · intro a
    exact Bool.and_true _

/-- Math Workspace anchor: h-e1034cb56fa0c877 booleanAndMonadAlgebra. -/
noncomputable def booleanAndMonadAlgebra : TermMonadAlgebra monoidEquations booleanAndAlgebra.Carrier :=
  modelMonadAlgebra monoidEquations booleanAndAlgebra boolean_and_models

/-- Math Workspace anchor: h-e1034cb56fa0c877 constantFalse. -/
def constantFalse (_s : Unit) (_x : booleanAndAlgebra.Carrier _s) :
    booleanAndAlgebra.Carrier _s := false

/-- Math Workspace anchor: h-e1034cb56fa0c877 constant_false_preserves_binary. -/
theorem constant_false_preserves_binary (a b : Bool) :
    constantFalse () (booleanAndAlgebra.op MonoidSymbol.mul ![a,b]) =
      booleanAndAlgebra.op MonoidSymbol.mul ![constantFalse () a,constantFalse () b] := rfl

/-- Math Workspace anchor: h-e1034cb56fa0c877 word_term_bool_eval. -/
theorem word_term_bool_eval (xs : List Bool) :
    eval booleanAndAlgebra (fun _ x => x) (wordTerm (X:=booleanAndAlgebra.Carrier) xs) =
      xs.all id := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change (x && eval booleanAndAlgebra (fun _ x => x)
      (wordTerm (X:=booleanAndAlgebra.Carrier) xs)) = (x && xs.all id)
    rw [ih]

/-- Math Workspace anchor: h-e1034cb56fa0c877 boolean_alpha_word. -/
theorem boolean_alpha_word (a : termFamily monoidEquations booleanAndAlgebra.Carrier ()) :
    booleanAndMonadAlgebra.alpha () a =
      (freeWordEquiv booleanAndAlgebra.Carrier a).all id := by
  have h : freeClass monoidEquations (wordTerm (freeWordEquiv booleanAndAlgebra.Carrier a)) = a :=
    (freeWordEquiv booleanAndAlgebra.Carrier).left_inv a
  calc
    _ = booleanAndMonadAlgebra.alpha () (freeClass monoidEquations
      (wordTerm (freeWordEquiv booleanAndAlgebra.Carrier a))) := congrArg
        (booleanAndMonadAlgebra.alpha ()) h.symm
    _ = eval booleanAndAlgebra (fun _ x => x) (wordTerm (freeWordEquiv booleanAndAlgebra.Carrier a)) :=
      free_evaluation_on_class monoidEquations booleanAndAlgebra boolean_and_models (fun _ x => x) _
    _ = _ := word_term_bool_eval _

/-- Math Workspace anchor: h-e1034cb56fa0c877 actualEmptyWord. -/
noncomputable def actualEmptyWord : termFamily monoidEquations booleanAndAlgebra.Carrier () :=
  (freeWordEquiv booleanAndAlgebra.Carrier).symm []

/-- Math Workspace anchor: h-e1034cb56fa0c877 boolean_empty_word_alpha. -/
theorem boolean_empty_word_alpha :
    booleanAndMonadAlgebra.alpha () actualEmptyWord = true := by
  rw [boolean_alpha_word]
  simp [actualEmptyWord]

/-- Math Workspace anchor: h-e1034cb56fa0c877 constant_false_empty_word_left. -/
theorem constant_false_empty_word_left :
    constantFalse () (booleanAndMonadAlgebra.alpha () actualEmptyWord) = false := rfl

/-- Math Workspace anchor: h-e1034cb56fa0c877 constant_false_empty_word_right. -/
theorem constant_false_empty_word_right :
    booleanAndMonadAlgebra.alpha () (rename monoidEquations constantFalse () actualEmptyWord) = true := by
  rw [boolean_alpha_word,word_equiv_rename]
  simp [actualEmptyWord]

/-- Math Workspace anchor: h-e1034cb56fa0c877 constant_false_nonempty_words. -/
theorem constant_false_nonempty_words (a : termFamily monoidEquations booleanAndAlgebra.Carrier ())
    (hne : freeWordEquiv booleanAndAlgebra.Carrier a ≠ []) :
    constantFalse () (booleanAndMonadAlgebra.alpha () a) =
      booleanAndMonadAlgebra.alpha () (rename monoidEquations constantFalse () a) := by
  rw [boolean_alpha_word (rename monoidEquations constantFalse () a),word_equiv_rename]
  cases h : freeWordEquiv booleanAndAlgebra.Carrier a with
  | nil => exact False.elim (hne h)
  | cons x xs => rfl

/-- Math Workspace anchor: h-e1034cb56fa0c877 constant_false_not_monad_hom. -/
theorem constant_false_not_monad_hom :
    ¬ IsTermMonadHom booleanAndMonadAlgebra booleanAndMonadAlgebra constantFalse := by
  intro h
  have h' := h () actualEmptyWord
  rw [constant_false_empty_word_left,constant_false_empty_word_right] at h'
  contradiction

/-- Math Workspace anchor: h-e1034cb56fa0c877 constant_false_failure_exactly_empty. -/
theorem constant_false_failure_exactly_empty
    (a : termFamily monoidEquations booleanAndAlgebra.Carrier ()) :
    constantFalse () (booleanAndMonadAlgebra.alpha () a) ≠
      booleanAndMonadAlgebra.alpha () (rename monoidEquations constantFalse () a) ↔
      freeWordEquiv booleanAndAlgebra.Carrier a = [] := by
  constructor
  · intro h
    by_contra hn
    exact h (constant_false_nonempty_words a hn)
  · intro h
    have ha : a = actualEmptyWord :=
      (freeWordEquiv booleanAndAlgebra.Carrier).injective (h.trans
        ((freeWordEquiv booleanAndAlgebra.Carrier).apply_symm_apply []).symm)
    subst a
    rw [constant_false_empty_word_left,constant_false_empty_word_right]
    decide

end MathLibrary.UniversalAlgebra.ManySorted.NonunitalWordHom
