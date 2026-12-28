import MathLibrary.UniversalAlgebra.ManySortedMonad
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

namespace MathLibrary.UniversalAlgebra.ManySorted.WordMonad
open MathLibrary.UniversalAlgebra.ManySorted
universe w z

/-- Math Workspace anchor: h-4d89423178b58f37 MonoidSymbol. -/
inductive MonoidSymbol
  | one | mul

/-- Math Workspace anchor: h-4d89423178b58f37 monoidSignature. -/
@[reducible] def monoidSignature : Signature.{0,0} Unit where
  Op := MonoidSymbol
  arity f := match f with | .one => 0 | .mul => 2
  input _ _ := ()
  output _ := ()

/-- Math Workspace anchor: h-4d89423178b58f37 oneTerm. -/
def oneTerm {X : Unit → Type w} : Term monoidSignature X () :=
  Term.app (sig:=monoidSignature) (X:=X) MonoidSymbol.one (fun i => Fin.elim0 i)

/-- Math Workspace anchor: h-4d89423178b58f37 mulTerm. -/
def mulTerm {X : Unit → Type w} (a b : Term monoidSignature X ()) : Term monoidSignature X () :=
  Term.app (sig:=monoidSignature) (X:=X) MonoidSymbol.mul ![a,b]

/-- Math Workspace anchor: h-4d89423178b58f37 monoidVariables. -/
abbrev monoidVariables (n : ℕ) : Unit → Type := fun _ => Fin n

/-- Math Workspace anchor: h-4d89423178b58f37 monoid_variables_finite. -/
theorem monoid_variables_finite (n : ℕ) : Finite (Sigma (monoidVariables n)) := by
  letI : ∀ s : Unit, Fintype (monoidVariables n s) := fun _ => inferInstanceAs (Fintype (Fin n))
  infer_instance

/-- Math Workspace anchor: h-4d89423178b58f37 assocEquation. -/
def assocEquation : Equation.{0,0,0} monoidSignature where
  Variables := monoidVariables 3
  finite := monoid_variables_finite 3
  sort := ()
  left := mulTerm (mulTerm (.var 0) (.var 1)) (.var 2)
  right := mulTerm (.var 0) (mulTerm (.var 1) (.var 2))

/-- Math Workspace anchor: h-4d89423178b58f37 leftUnitEquation. -/
def leftUnitEquation : Equation.{0,0,0} monoidSignature where
  Variables := monoidVariables 1
  finite := monoid_variables_finite 1
  sort := ()
  left := mulTerm oneTerm (.var 0)
  right := .var 0

/-- Math Workspace anchor: h-4d89423178b58f37 rightUnitEquation. -/
def rightUnitEquation : Equation.{0,0,0} monoidSignature where
  Variables := monoidVariables 1
  finite := monoid_variables_finite 1
  sort := ()
  left := mulTerm (.var 0) oneTerm
  right := .var 0

/-- Math Workspace anchor: h-4d89423178b58f37 monoidEquations. -/
def monoidEquations : Set (Equation.{0,0,0} monoidSignature) :=
  {assocEquation,leftUnitEquation,rightUnitEquation}

/-- Math Workspace anchor: h-4d89423178b58f37 listAlgebra. -/
def listAlgebra (X : Unit → Type w) : Algebra.{0,0,w} monoidSignature where
  Carrier s := List (X s)
  op f := match f with
    | .one => fun _ => []
    | .mul => fun a => a 0 ++ a 1

/-- Math Workspace anchor: h-4d89423178b58f37 list_algebra_models. -/
theorem list_algebra_models (X : Unit → Type w) : Models (listAlgebra X) monoidEquations := by
  intro e he
  rcases he with rfl|rfl|rfl
  · intro a
    exact List.append_assoc _ _ _
  · intro a
    rfl
  · intro a
    exact List.append_nil _

/-- Math Workspace anchor: h-4d89423178b58f37 substitute_one. -/
theorem substitute_one {X : Unit → Type w} {Y : Unit → Type z}
    (σ : ∀ s, X s → Term monoidSignature Y s) :
    substitute σ oneTerm = oneTerm := by
  change Term.app MonoidSymbol.one (fun i => substitute σ (Fin.elim0 i)) =
    Term.app MonoidSymbol.one (fun i => Fin.elim0 i)
  congr 1
  exact funext (fun i => Fin.elim0 i)

/-- Math Workspace anchor: h-4d89423178b58f37 substitute_mul. -/
theorem substitute_mul {X : Unit → Type w} {Y : Unit → Type z}
    (σ : ∀ s, X s → Term monoidSignature Y s) (a b : Term monoidSignature X ()) :
    substitute σ (mulTerm a b) = mulTerm (substitute σ a) (substitute σ b) := by
  change Term.app MonoidSymbol.mul (fun i => substitute σ (![a,b] i)) =
    Term.app MonoidSymbol.mul ![substitute σ a,substitute σ b]
  congr 1
  funext i
  fin_cases i <;> rfl

/-- Math Workspace anchor: h-4d89423178b58f37 derive_assoc. -/
theorem derive_assoc {X : Unit → Type w} (a b c : Term monoidSignature X ()) :
    Derives monoidEquations X () (mulTerm (mulTerm a b) c) (mulTerm a (mulTerm b c)) := by
  let σ : ∀ s, assocEquation.Variables s → Term monoidSignature X s := fun s i => by
    cases s
    exact ![a,b,c] i
  have h := Derives.axiomInstance (E:=monoidEquations) assocEquation (Or.inl rfl) σ
  simpa only [assocEquation,substitute_mul,substitute_var,σ] using h

/-- Math Workspace anchor: h-4d89423178b58f37 derive_left_unit. -/
theorem derive_left_unit {X : Unit → Type w} (a : Term monoidSignature X ()) :
    Derives monoidEquations X () (mulTerm oneTerm a) a := by
  let σ : ∀ s, leftUnitEquation.Variables s → Term monoidSignature X s := fun s _ => by
    cases s; exact a
  have h := Derives.axiomInstance (E:=monoidEquations) leftUnitEquation (Or.inr (Or.inl rfl)) σ
  simpa only [leftUnitEquation,substitute_mul,substitute_one,substitute_var,σ] using h

/-- Math Workspace anchor: h-4d89423178b58f37 derive_right_unit. -/
theorem derive_right_unit {X : Unit → Type w} (a : Term monoidSignature X ()) :
    Derives monoidEquations X () (mulTerm a oneTerm) a := by
  let σ : ∀ s, rightUnitEquation.Variables s → Term monoidSignature X s := fun s _ => by
    cases s; exact a
  have h := Derives.axiomInstance (E:=monoidEquations) rightUnitEquation (Or.inr (Or.inr rfl)) σ
  simpa only [rightUnitEquation,substitute_mul,substitute_one,substitute_var,σ] using h

/-- Math Workspace anchor: h-4d89423178b58f37 derive_mul_congr. -/
theorem derive_mul_congr {X : Unit → Type w} {a b c d : Term monoidSignature X ()}
    (h₁ : Derives monoidEquations X () a b) (h₂ : Derives monoidEquations X () c d) :
    Derives monoidEquations X () (mulTerm a c) (mulTerm b d) := by
  apply Derives.congr
  intro i
  fin_cases i
  · exact h₁
  · exact h₂

/-- Math Workspace anchor: h-4d89423178b58f37 wordTerm. -/
def wordTerm {X : Unit → Type w} : List (X ()) → Term monoidSignature X ()
  | [] => oneTerm
  | x :: xs => mulTerm (.var x) (wordTerm xs)

/-- Math Workspace anchor: h-4d89423178b58f37 wordOf. -/
def wordOf {X : Unit → Type w} {s : Unit} (t : Term monoidSignature X s) : List (X s) :=
  eval (listAlgebra X) (fun _ x => [x]) t

/-- Math Workspace anchor: h-4d89423178b58f37 word_term_append. -/
theorem word_term_append {X : Unit → Type w} (a b : List (X ())) :
    Derives monoidEquations X () (mulTerm (wordTerm a) (wordTerm b)) (wordTerm (a ++ b)) := by
  induction a with
  | nil => exact derive_left_unit _
  | cons x xs ih =>
    change Derives monoidEquations X ()
      (mulTerm (mulTerm (.var x) (wordTerm xs)) (wordTerm b))
      (mulTerm (.var x) (wordTerm (xs ++ b)))
    exact Derives.trans (derive_assoc _ _ _) (derive_mul_congr (Derives.refl _ _) ih)

/-- Math Workspace anchor: h-4d89423178b58f37 word_normal_form. -/
theorem word_normal_form {X : Unit → Type w} (t : Term monoidSignature X ()) :
    Derives monoidEquations X () t (wordTerm (wordOf t)) := by
  have h : ∀ (s : Unit) (t : Term monoidSignature X s),
      ∀ hs : s = (), Derives monoidEquations X () (hs ▸ t) (wordTerm (wordOf (hs ▸ t))) := by
    intro s t
    induction t with
    | @var s x =>
      intro hs
      subst s
      exact Derives.symm (derive_right_unit _)
    | app f ts ih =>
      cases f with
      | one =>
        intro hs
        have ht : ts = (fun i => Fin.elim0 i) := funext (fun i => Fin.elim0 i)
        subst ts
        cases hs
        exact Derives.refl _ _
      | mul =>
        intro hs
        cases hs
        have ht : ts = ![ts 0,ts 1] := by
          funext i; fin_cases i <;> rfl
        change Derives monoidEquations X () (.app MonoidSymbol.mul ts)
          (wordTerm (wordOf (ts 0) ++ wordOf (ts 1)))
        rw [ht]
        exact Derives.trans (derive_mul_congr (ih 0 rfl) (ih 1 rfl)) (word_term_append _ _)
  exact h () t rfl

/-- Math Workspace anchor: h-4d89423178b58f37 word_of_word_term. -/
theorem word_of_word_term {X : Unit → Type w} (xs : List (X ())) :
    wordOf (wordTerm xs) = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change x :: wordOf (wordTerm xs) = x :: xs
    rw [ih]

/-- Math Workspace anchor: h-4d89423178b58f37 freeWordEquiv. -/
noncomputable def freeWordEquiv (X : Unit → Type w) :
    termFamily monoidEquations X () ≃ List (X ()) where
  toFun := (freeEvaluation monoidEquations (listAlgebra X) (list_algebra_models X)
    (fun _ x => [x])).map ()
  invFun := fun xs => freeClass monoidEquations (wordTerm xs)
  left_inv a := by
    obtain ⟨t,rfl⟩ := Quotient.mk_surjective a
    exact Quotient.sound (Derives.symm (word_normal_form t))
  right_inv xs := word_of_word_term xs

/-- Math Workspace anchor: h-4d89423178b58f37 free_word_equiv_generator. -/
theorem free_word_equiv_generator {X : Unit → Type w} (x : X ()) :
    freeWordEquiv X (freeGenerator monoidEquations () x) = [x] := rfl

/-- Math Workspace anchor: h-4d89423178b58f37 word_equiv_free_mul. -/
theorem word_equiv_free_mul {X : Unit → Type w} (a b : termFamily monoidEquations X ()) :
    freeWordEquiv X ((freeAlgebra monoidEquations X).op MonoidSymbol.mul ![a,b]) =
      freeWordEquiv X a ++ freeWordEquiv X b :=
  (freeEvaluation monoidEquations (listAlgebra X) (list_algebra_models X) (fun _ x => [x])).map_op
    MonoidSymbol.mul ![a,b]

/-- Math Workspace anchor: h-4d89423178b58f37 word_equiv_free_one. -/
theorem word_equiv_free_one {X : Unit → Type w} :
    freeWordEquiv X ((freeAlgebra monoidEquations X).op MonoidSymbol.one
      (fun i => Fin.elim0 i)) = [] :=
  (freeEvaluation monoidEquations (listAlgebra X) (list_algebra_models X) (fun _ x => [x])).map_op
    MonoidSymbol.one (fun i => Fin.elim0 i)

/-- Math Workspace anchor: h-4d89423178b58f37 word_equiv_flatten_wordTerm. -/
theorem word_equiv_flatten_wordTerm (X : Unit → Type w)
    (xs : List (termFamily monoidEquations X ())) :
    freeWordEquiv X (flatten monoidEquations X ()
      (freeClass monoidEquations (wordTerm xs))) =
      xs.flatMap (freeWordEquiv X) := by
  induction xs with
  | nil =>
    change freeWordEquiv X ((freeAlgebra monoidEquations X).op MonoidSymbol.one
      (fun i => eval (freeAlgebra monoidEquations X) (fun _ a => a) (Fin.elim0 i))) = []
    have he : (fun i : Fin 0 => eval (freeAlgebra monoidEquations X)
        (fun _ a => a) (Fin.elim0 i : Term monoidSignature (termFamily monoidEquations X) ())) =
        (fun i => Fin.elim0 i : Fin 0 → termFamily monoidEquations X ()) :=
      funext (fun i => Fin.elim0 i)
    rw [he]
    exact word_equiv_free_one
  | cons a xs ih =>
    change freeWordEquiv X ((freeAlgebra monoidEquations X).op MonoidSymbol.mul
      ![a,flatten monoidEquations X () (freeClass monoidEquations (wordTerm xs))]) =
      freeWordEquiv X a ++ xs.flatMap (freeWordEquiv X)
    rw [word_equiv_free_mul,ih]

/-- Math Workspace anchor: h-4d89423178b58f37 word_equiv_flatten. -/
theorem word_equiv_flatten (X : Unit → Type w)
    (a : termFamily monoidEquations (termFamily monoidEquations X) ()) :
    freeWordEquiv X (flatten monoidEquations X () a) =
      (freeWordEquiv (termFamily monoidEquations X) a).flatMap (freeWordEquiv X) := by
  have ha : freeClass monoidEquations
      (wordTerm (freeWordEquiv (termFamily monoidEquations X) a)) = a :=
    (freeWordEquiv (termFamily monoidEquations X)).left_inv a
  calc
    freeWordEquiv X (flatten monoidEquations X () a) =
        freeWordEquiv X (flatten monoidEquations X ()
          (freeClass monoidEquations (wordTerm (freeWordEquiv (termFamily monoidEquations X) a)))) :=
      congrArg (fun x => freeWordEquiv X (flatten monoidEquations X () x)) ha.symm
    _ = _ := word_equiv_flatten_wordTerm X _

/-- Math Workspace anchor: h-4d89423178b58f37 word_equiv_rename_wordTerm. -/
theorem word_equiv_rename_wordTerm {X : Unit → Type w} {Y : Unit → Type z}
    (f : ∀ s, X s → Y s) (xs : List (X ())) :
    freeWordEquiv Y (rename monoidEquations f () (freeClass monoidEquations (wordTerm xs))) =
      xs.map (f ()) := by
  induction xs with
  | nil =>
    change freeWordEquiv Y ((freeAlgebra monoidEquations Y).op MonoidSymbol.one
      (fun i => eval (freeAlgebra monoidEquations Y) (fun s x => freeGenerator monoidEquations s (f s x))
        (Fin.elim0 i))) = []
    have he : (fun i : Fin 0 => eval (freeAlgebra monoidEquations Y)
        (fun s x => freeGenerator monoidEquations s (f s x)) (Fin.elim0 i : Term monoidSignature X ())) =
        (fun i => Fin.elim0 i : Fin 0 → termFamily monoidEquations Y ()) :=
      funext (fun i => Fin.elim0 i)
    rw [he]
    exact word_equiv_free_one
  | cons x xs ih =>
    change freeWordEquiv Y ((freeAlgebra monoidEquations Y).op MonoidSymbol.mul
      ![freeGenerator monoidEquations () (f () x),
        rename monoidEquations f () (freeClass monoidEquations (wordTerm xs))]) =
      f () x :: xs.map (f ())
    rw [word_equiv_free_mul,free_word_equiv_generator,ih]
    rfl

/-- Math Workspace anchor: h-4d89423178b58f37 word_equiv_rename. -/
theorem word_equiv_rename {X : Unit → Type w} {Y : Unit → Type z}
    (f : ∀ s, X s → Y s) (a : termFamily monoidEquations X ()) :
    freeWordEquiv Y (rename monoidEquations f () a) =
      (freeWordEquiv X a).map (f ()) := by
  have ha : freeClass monoidEquations (wordTerm (freeWordEquiv X a)) = a :=
    (freeWordEquiv X).left_inv a
  calc
    freeWordEquiv Y (rename monoidEquations f () a) =
        freeWordEquiv Y (rename monoidEquations f ()
          (freeClass monoidEquations (wordTerm (freeWordEquiv X a)))) :=
      congrArg (fun x => freeWordEquiv Y (rename monoidEquations f () x)) ha.symm
    _ = _ := word_equiv_rename_wordTerm f _

/-- Math Workspace anchor: h-4d89423178b58f37 word_equiv_distinct. -/
theorem word_equiv_distinct {X : Unit → Type w} (xs ys : List (X ())) :
    freeClass monoidEquations (wordTerm xs) = freeClass monoidEquations (wordTerm ys) ↔ xs = ys :=
  ⟨fun h => (freeWordEquiv X).symm.injective h,
    fun h => congrArg (fun l => freeClass monoidEquations (wordTerm l)) h⟩

end MathLibrary.UniversalAlgebra.ManySorted.WordMonad
