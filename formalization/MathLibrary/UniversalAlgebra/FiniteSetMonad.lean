import MathLibrary.UniversalAlgebra.ManySortedWordMonad
import MathLibrary.UniversalAlgebra.ManySortedMonadAlgebra
import Mathlib.Data.Finset.Lattice.Union
import Mathlib.Data.Set.Finite.Basic

namespace MathLibrary.UniversalAlgebra.ManySorted.FiniteSetMonad

open WordMonad
open scoped Classical
universe w z

/-- Math Workspace anchor: h-3d1cb50da576be0d commEquation. -/
def commEquation : Equation.{0,0,0} monoidSignature where
  Variables := monoidVariables 2
  finite := monoid_variables_finite 2
  sort := ()
  left := mulTerm (.var 0) (.var 1)
  right := mulTerm (.var 1) (.var 0)

/-- Math Workspace anchor: h-3d1cb50da576be0d idemEquation. -/
def idemEquation : Equation.{0,0,0} monoidSignature where
  Variables := monoidVariables 1
  finite := monoid_variables_finite 1
  sort := ()
  left := mulTerm (.var 0) (.var 0)
  right := .var 0

/-- Math Workspace anchor: h-3d1cb50da576be0d joinEquations. -/
def joinEquations : Set (Equation.{0,0,0} monoidSignature) :=
  {assocEquation,leftUnitEquation,rightUnitEquation,commEquation,idemEquation}

/-- Math Workspace anchor: h-3d1cb50da576be0d actualJoin. -/
def actualJoin (A : Algebra.{0,0,w} monoidSignature) (a b : A.Carrier ()) : A.Carrier () :=
  A.op MonoidSymbol.mul ![a,b]

/-- Math Workspace anchor: h-3d1cb50da576be0d actualBottom. -/
def actualBottom (A : Algebra.{0,0,w} monoidSignature) : A.Carrier () :=
  A.op MonoidSymbol.one (fun i => Fin.elim0 i)

/-- Math Workspace anchor: h-3d1cb50da576be0d eval_join. -/
theorem eval_join {X : Unit → Type z} (A : Algebra.{0,0,w} monoidSignature)
    (a : ∀ s,X s → A.Carrier s) (t r : Term monoidSignature X ()) :
    eval A a (mulTerm t r) = actualJoin A (eval A a t) (eval A a r) := by
  unfold mulTerm actualJoin
  change A.op MonoidSymbol.mul (fun i => eval A a (![t,r] i)) = _
  congr 1
  funext i
  fin_cases i <;> rfl

/-- Math Workspace anchor: h-3d1cb50da576be0d eval_bottom. -/
theorem eval_bottom {X : Unit → Type z} (A : Algebra.{0,0,w} monoidSignature)
    (a : ∀ s,X s → A.Carrier s) :
    eval A a (oneTerm : Term monoidSignature X ()) = actualBottom A := by
  unfold oneTerm actualBottom
  change A.op MonoidSymbol.one (fun i => eval A a (Fin.elim0 i)) = _
  congr 1
  funext i
  exact Fin.elim0 i

/-- Math Workspace anchor: h-3d1cb50da576be0d model_assoc. -/
theorem model_assoc {A : Algebra.{0,0,w} monoidSignature} (hA : Models A joinEquations)
    (a b c : A.Carrier ()) :
    actualJoin A (actualJoin A a b) c = actualJoin A a (actualJoin A b c) := by
  let a' : ∀ s, assocEquation.Variables s → A.Carrier s := fun s i => by
    cases s
    exact ![a,b,c] i
  simpa [assocEquation,eval_join,eval_bottom,eval,a'] using hA assocEquation (Or.inl rfl) a'

/-- Math Workspace anchor: h-3d1cb50da576be0d model_comm. -/
theorem model_comm {A : Algebra.{0,0,w} monoidSignature} (hA : Models A joinEquations)
    (a b : A.Carrier ()) : actualJoin A a b = actualJoin A b a := by
  let a' : ∀ s, commEquation.Variables s → A.Carrier s := fun s i => by
    cases s
    exact ![a,b] i
  simpa [commEquation,eval_join,eval_bottom,eval,a'] using hA commEquation (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) a'

/-- Math Workspace anchor: h-3d1cb50da576be0d model_idem. -/
theorem model_idem {A : Algebra.{0,0,w} monoidSignature} (hA : Models A joinEquations)
    (a : A.Carrier ()) : actualJoin A a a = a := by
  let a' : ∀ s, idemEquation.Variables s → A.Carrier s := fun s _ => by
    cases s
    exact a
  simpa [idemEquation,eval_join,eval_bottom,eval,a'] using hA idemEquation (Or.inr (Or.inr (Or.inr (Or.inr rfl)))) a'

/-- Math Workspace anchor: h-3d1cb50da576be0d model_bottom_left. -/
theorem model_bottom_left {A : Algebra.{0,0,w} monoidSignature} (hA : Models A joinEquations)
    (a : A.Carrier ()) : actualJoin A (actualBottom A) a = a := by
  let a' : ∀ s, leftUnitEquation.Variables s → A.Carrier s := fun s _ => by
    cases s
    exact a
  simpa [leftUnitEquation,eval_join,eval_bottom,eval,a'] using hA leftUnitEquation (Or.inr (Or.inl rfl)) a'

/-- Math Workspace anchor: h-3d1cb50da576be0d modelSemilattice. -/
@[reducible] def modelSemilattice {A : Algebra.{0,0,w} monoidSignature} (hA : Models A joinEquations) :
    SemilatticeSup (A.Carrier ()) :=
  letI : Max (A.Carrier ()) := ⟨actualJoin A⟩
  SemilatticeSup.mk' (model_comm hA) (model_assoc hA) (model_idem hA)

/-- Math Workspace anchor: h-3d1cb50da576be0d modelOrderBot. -/
@[reducible] def modelOrderBot {A : Algebra.{0,0,w} monoidSignature} (hA : Models A joinEquations) :
    letI := modelSemilattice hA; OrderBot (A.Carrier ()) := by
  letI := modelSemilattice hA
  exact { bot := actualBottom A, bot_le := model_bottom_left hA }

/-- Math Workspace anchor: h-3d1cb50da576be0d finiteSetAlgebra. -/
@[reducible] noncomputable def finiteSetAlgebra (X : Unit → Type w) : Algebra.{0,0,w} monoidSignature where
  Carrier s := Finset (X s)
  op f := by
    classical
    exact match f with
      | .one => fun _ => ∅
      | .mul => fun a => a 0 ∪ a 1

/-- Math Workspace anchor: h-3d1cb50da576be0d finite_set_algebra_models. -/
theorem finite_set_algebra_models (X : Unit → Type w) :
    Models (finiteSetAlgebra X) joinEquations := by
  classical
  intro e he
  rcases he with rfl|rfl|rfl|rfl|rfl
  · intro a
    exact Finset.union_assoc _ _ _
  · intro a
    exact Finset.empty_union _
  · intro a
    exact Finset.union_empty _
  · intro a
    exact Finset.union_comm _ _
  · intro a
    exact Finset.union_idempotent _

/-- Math Workspace anchor: h-3d1cb50da576be0d hom_join. -/
theorem hom_join {A : Algebra.{0,0,w} monoidSignature} {B : Algebra.{0,0,z} monoidSignature}
    (f : Hom A B) (a b : A.Carrier ()) :
    f.map () (actualJoin A a b) = actualJoin B (f.map () a) (f.map () b) := by
  rw [actualJoin,f.map_op,actualJoin]
  congr 1
  funext i
  fin_cases i <;> rfl

/-- Math Workspace anchor: h-3d1cb50da576be0d hom_bottom. -/
theorem hom_bottom {A : Algebra.{0,0,w} monoidSignature} {B : Algebra.{0,0,z} monoidSignature}
    (f : Hom A B) : f.map () (actualBottom A) = actualBottom B := by
  rw [actualBottom,f.map_op,actualBottom]
  congr 1
  funext i
  exact Fin.elim0 i

/-- Math Workspace anchor: h-3d1cb50da576be0d finiteSetFold. -/
noncomputable def finiteSetFold {X : Unit → Type w}
    (A : Algebra.{0,0,z} monoidSignature) (hA : Models A joinEquations)
    (a : ∀ s, X s → A.Carrier s) (s : Unit) : Finset (X s) → A.Carrier s := by
  cases s
  letI := modelSemilattice hA
  letI := modelOrderBot hA
  exact fun t => t.sup (a ())

/-- Math Workspace anchor: h-3d1cb50da576be0d finite_set_fold_empty. -/
theorem finite_set_fold_empty {X : Unit → Type w} {A : Algebra.{0,0,z} monoidSignature}
    (hA : Models A joinEquations) (a : ∀ s,X s → A.Carrier s) :
    finiteSetFold A hA a () ∅ = actualBottom A := by
  letI := modelSemilattice hA
  letI := modelOrderBot hA
  change (∅ : Finset (X ())).sup (a ()) = ⊥
  exact Finset.sup_empty

/-- Math Workspace anchor: h-3d1cb50da576be0d finite_set_fold_singleton. -/
theorem finite_set_fold_singleton {X : Unit → Type w} {A : Algebra.{0,0,z} monoidSignature}
    (hA : Models A joinEquations) (a : ∀ s,X s → A.Carrier s) (s : Unit) (x : X s) :
    finiteSetFold A hA a s {x} = a s x := by
  cases s
  letI := modelSemilattice hA
  letI := modelOrderBot hA
  exact Finset.sup_singleton

/-- Math Workspace anchor: h-3d1cb50da576be0d finite_set_fold_union. -/
theorem finite_set_fold_union {X : Unit → Type w} [DecidableEq (X ())] {A : Algebra.{0,0,z} monoidSignature}
    (hA : Models A joinEquations) (a : ∀ s,X s → A.Carrier s)
    (x y : Finset (X ())) :
    finiteSetFold A hA a () (x ∪ y) =
      actualJoin A (finiteSetFold A hA a () x) (finiteSetFold A hA a () y) := by
  classical
  letI := modelSemilattice hA
  letI := modelOrderBot hA
  exact Finset.sup_union

/-- Math Workspace anchor: h-3d1cb50da576be0d finiteSetFoldHom. -/
noncomputable def finiteSetFoldHom {X : Unit → Type w}
    (A : Algebra.{0,0,z} monoidSignature) (hA : Models A joinEquations)
    (a : ∀ s, X s → A.Carrier s) : Hom (finiteSetAlgebra X) A where
  map := finiteSetFold A hA a
  map_op := by
    intro f t
    classical
    cases f with
    | one =>
      change finiteSetFold A hA a () ∅ = A.op MonoidSymbol.one (fun i => finiteSetFold A hA a () (t i))
      rw [finite_set_fold_empty]
      unfold actualBottom
      congr 1
      funext i
      exact Fin.elim0 i
    | mul =>
      change finiteSetFold A hA a () (t 0 ∪ t 1) =
        A.op MonoidSymbol.mul (fun i => finiteSetFold A hA a () (t i))
      rw [finite_set_fold_union]
      unfold actualJoin
      congr 1
      funext i
      fin_cases i <;> rfl

/-- Math Workspace anchor: h-3d1cb50da576be0d finite_hom_eq_of_singletons. -/
theorem finite_hom_eq_of_singletons {X : Unit → Type w}
    {A : Algebra.{0,0,z} monoidSignature}
    {f g : Hom (finiteSetAlgebra X) A}
    (h : ∀ s (x : X s), f.map s {x} = g.map s {x}) : f = g := by
  classical
  apply hom_ext
  intro s t
  cases s
  induction t using Finset.induction_on with
  | empty =>
    change f.map () (actualBottom (finiteSetAlgebra X)) =
      g.map () (actualBottom (finiteSetAlgebra X))
    rw [hom_bottom,hom_bottom]
  | @insert x t hx ih =>
    rw [← Finset.singleton_union]
    change f.map () (actualJoin (finiteSetAlgebra X) {x} t) =
      g.map () (actualJoin (finiteSetAlgebra X) {x} t)
    rw [hom_join,hom_join,h () x,ih]

/-- Math Workspace anchor: h-3d1cb50da576be0d freeToFiniteSet. -/
noncomputable def freeToFiniteSet (X : Unit → Type w) :
    Hom (freeAlgebra joinEquations X) (finiteSetAlgebra X) :=
  freeEvaluation joinEquations (finiteSetAlgebra X) (finite_set_algebra_models X) (fun _ x => {x})

/-- Math Workspace anchor: h-3d1cb50da576be0d finiteSetToFree. -/
noncomputable def finiteSetToFree (X : Unit → Type w) :
    Hom (finiteSetAlgebra X) (freeAlgebra joinEquations X) :=
  finiteSetFoldHom (freeAlgebra joinEquations X) (free_models joinEquations X)
    (fun s x => freeGenerator joinEquations s x)

/-- Math Workspace anchor: h-3d1cb50da576be0d free_to_finite_set_generator. -/
theorem free_to_finite_set_generator {X : Unit → Type w} (s : Unit) (x : X s) :
    (freeToFiniteSet X).map s (freeGenerator joinEquations s x) = {x} := rfl

/-- Math Workspace anchor: h-3d1cb50da576be0d finite_set_to_free_singleton. -/
theorem finite_set_to_free_singleton {X : Unit → Type w} (s : Unit) (x : X s) :
    (finiteSetToFree X).map s {x} = freeGenerator joinEquations s x :=
  finite_set_fold_singleton (free_models joinEquations X) _ s x

/-- Math Workspace anchor: h-3d1cb50da576be0d finite_set_left_inverse. -/
theorem finite_set_left_inverse (X : Unit → Type w) :
    compHom (finiteSetToFree X) (freeToFiniteSet X) = idHom (freeAlgebra joinEquations X) := by
  apply free_hom_eq_of_generators (free_models joinEquations X)
  intro s x
  change (finiteSetToFree X).map s ((freeToFiniteSet X).map s
    (freeGenerator joinEquations s x)) = freeGenerator joinEquations s x
  rw [free_to_finite_set_generator,finite_set_to_free_singleton]

/-- Math Workspace anchor: h-3d1cb50da576be0d finite_set_right_inverse. -/
theorem finite_set_right_inverse (X : Unit → Type w) :
    compHom (freeToFiniteSet X) (finiteSetToFree X) = idHom (finiteSetAlgebra X) := by
  apply finite_hom_eq_of_singletons
  intro s x
  change (freeToFiniteSet X).map s ((finiteSetToFree X).map s {x}) = {x}
  rw [finite_set_to_free_singleton,free_to_finite_set_generator]

/-- Math Workspace anchor: h-3d1cb50da576be0d freeFiniteSetEquiv. -/
noncomputable def freeFiniteSetEquiv (X : Unit → Type w) (s : Unit) :
    termFamily joinEquations X s ≃ Finset (X s) where
  toFun := (freeToFiniteSet X).map s
  invFun := (finiteSetToFree X).map s
  left_inv a := congrArg (fun h => h.map s a) (finite_set_left_inverse X)
  right_inv a := congrArg (fun h => h.map s a) (finite_set_right_inverse X)

/-- Math Workspace anchor: h-3d1cb50da576be0d free_finite_set_eq_iff. -/
theorem free_finite_set_eq_iff {X : Unit → Type w} (s : Unit)
    (a b : termFamily joinEquations X s) :
    a = b ↔ freeFiniteSetEquiv X s a = freeFiniteSetEquiv X s b :=
  (freeFiniteSetEquiv X s).injective.eq_iff.symm

/-- Math Workspace anchor: h-3d1cb50da576be0d free_finite_set_eta. -/
theorem free_finite_set_eta {X : Unit → Type w} (s : Unit) (x : X s) :
    freeFiniteSetEquiv X s (freeGenerator joinEquations s x) = {x} := rfl

/-- Math Workspace anchor: h-3d1cb50da576be0d free_finite_set_join. -/
theorem free_finite_set_join {X : Unit → Type w}
    (a b : termFamily joinEquations X ()) :
    freeFiniteSetEquiv X () (actualJoin (freeAlgebra joinEquations X) a b) =
      (freeFiniteSetEquiv X () a) ∪ (freeFiniteSetEquiv X () b) := by
  classical
  exact hom_join (freeToFiniteSet X) a b

/-- Math Workspace anchor: h-3d1cb50da576be0d free_finite_set_bottom. -/
theorem free_finite_set_bottom {X : Unit → Type w} :
    freeFiniteSetEquiv X () (actualBottom (freeAlgebra joinEquations X)) = ∅ :=
  hom_bottom (freeToFiniteSet X)

/-- Math Workspace anchor: h-3d1cb50da576be0d finite_set_fold_as_union. -/
theorem finite_set_fold_as_union {X : Unit → Type w} {Y : Unit → Type z}
    (f : ∀ s, X s → Finset (Y s)) (t : Finset (X ())) :
    finiteSetFold (finiteSetAlgebra Y) (finite_set_algebra_models Y) f () t =
      t.biUnion (f ()) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    rw [finite_set_fold_empty]
    ext x
    simp [actualBottom]
  | @insert x t hx ih =>
    rw [← Finset.singleton_union,finite_set_fold_union,finite_set_fold_singleton,ih,
      Finset.singleton_union,Finset.biUnion_insert]
    rfl

/-- Math Workspace anchor: h-3d1cb50da576be0d finite_set_flatten_hom. -/
theorem finite_set_flatten_hom (X : Unit → Type w) :
    compHom (freeToFiniteSet X) (flattenHom joinEquations X) =
      compHom (finiteSetFoldHom (finiteSetAlgebra X) (finite_set_algebra_models X)
        (fun s a => freeFiniteSetEquiv X s a)) (freeToFiniteSet (termFamily joinEquations X)) := by
  apply free_hom_eq_of_generators (finite_set_algebra_models X)
  intro s x
  change freeFiniteSetEquiv X s
      (flatten joinEquations X s (freeGenerator joinEquations s x)) =
    finiteSetFold (finiteSetAlgebra X) (finite_set_algebra_models X) (fun s a => freeFiniteSetEquiv X s a) s
      ((freeToFiniteSet (termFamily joinEquations X)).map s (freeGenerator joinEquations s x))
  rw [flatten_generator,free_to_finite_set_generator,finite_set_fold_singleton]

/-- Math Workspace anchor: h-3d1cb50da576be0d free_finite_set_flatten. -/
theorem free_finite_set_flatten (X : Unit → Type w)
    (a : termFamily joinEquations (termFamily joinEquations X) ()) :
    freeFiniteSetEquiv X () (flatten joinEquations X () a) =
      (freeFiniteSetEquiv (termFamily joinEquations X) () a).biUnion (freeFiniteSetEquiv X ()) := by
  have h := congrArg (fun f => f.map () a) (finite_set_flatten_hom X)
  change _ = finiteSetFold (finiteSetAlgebra X) (finite_set_algebra_models X)
    (fun s a => freeFiniteSetEquiv X s a) () (freeFiniteSetEquiv (termFamily joinEquations X) () a) at h
  exact h.trans (finite_set_fold_as_union _ _)

/-- Math Workspace anchor: h-3d1cb50da576be0d finite_set_rename_hom. -/
theorem finite_set_rename_hom {X : Unit → Type w} {Y : Unit → Type z}
    (f : ∀ s, X s → Y s) :
    compHom (freeToFiniteSet Y) (renameHom joinEquations f) =
      compHom (finiteSetFoldHom (finiteSetAlgebra Y) (finite_set_algebra_models Y)
        (fun s x => {f s x})) (freeToFiniteSet X) := by
  apply free_hom_eq_of_generators (finite_set_algebra_models Y)
  intro s x
  change freeFiniteSetEquiv Y s
      (rename joinEquations f s (freeGenerator joinEquations s x)) =
    finiteSetFold (finiteSetAlgebra Y) (finite_set_algebra_models Y) (fun s x => {f s x}) s
      ((freeToFiniteSet X).map s (freeGenerator joinEquations s x))
  rw [rename_generator,free_finite_set_eta,free_to_finite_set_generator,finite_set_fold_singleton]

/-- Math Workspace anchor: h-3d1cb50da576be0d free_finite_set_rename. -/
theorem free_finite_set_rename {X : Unit → Type w} {Y : Unit → Type z}
    (f : ∀ s, X s → Y s) (a : termFamily joinEquations X ()) :
    freeFiniteSetEquiv Y () (rename joinEquations f () a) =
      (freeFiniteSetEquiv X () a).image (f ()) := by
  have h := congrArg (fun g => g.map () a) (finite_set_rename_hom f)
  change freeFiniteSetEquiv Y () (rename joinEquations f () a) = finiteSetFold (finiteSetAlgebra Y) (finite_set_algebra_models Y)
    (fun s x => {f s x}) () (freeFiniteSetEquiv X () a) at h
  rw [h,finite_set_fold_as_union]
  ext x
  simp [eq_comm]

/-- Math Workspace anchor: h-3d1cb50da576be0d alpha_as_finite_fold. -/
theorem alpha_as_finite_fold {X : Unit → Type w}
    (C : TermMonadAlgebra joinEquations X) (s : Unit) (a : termFamily joinEquations X s) :
    C.alpha s a = finiteSetFold (recoverAlgebra C) (recovered_algebra_models C)
      (fun _ x => x) s (freeFiniteSetEquiv X s a) := by
  have h : recoveredAlphaHom C =
      compHom (finiteSetFoldHom (recoverAlgebra C) (recovered_algebra_models C) (fun _ x => x))
        (freeToFiniteSet X) := by
    apply free_hom_eq_of_generators (recovered_algebra_models C)
    intro s x
    change C.alpha s (freeGenerator joinEquations s x) =
      finiteSetFold (recoverAlgebra C) (recovered_algebra_models C)
        (fun _ x => x) s ((freeToFiniteSet X).map s (freeGenerator joinEquations s x))
    rw [C.unit,free_to_finite_set_generator]
    exact (finite_set_fold_singleton (X:=X) (A:=recoverAlgebra C) (recovered_algebra_models C) (fun _ x => x) s x).symm
  exact congrArg (fun h => h.map s a) h

/-- Math Workspace anchor: h-3d1cb50da576be0d recovered_bottom_from_empty. -/
theorem recovered_bottom_from_empty {X : Unit → Type w}
    (C : TermMonadAlgebra joinEquations X) :
    actualBottom (recoverAlgebra C) = C.alpha () ((freeFiniteSetEquiv X ()).symm ∅) := by
  rw [alpha_as_finite_fold,Equiv.apply_symm_apply]
  exact (finite_set_fold_empty (X:=X) (A:=recoverAlgebra C) (recovered_algebra_models C) (fun _ x => x)).symm

/-- Math Workspace anchor: h-3d1cb50da576be0d recovered_join_from_pair. -/
theorem recovered_join_from_pair {X : Unit → Type w}
    (C : TermMonadAlgebra joinEquations X) (a b : X ()) :
    actualJoin (recoverAlgebra C) a b =
      C.alpha () ((freeFiniteSetEquiv X ()).symm ({a,b} : Finset (X ()))) := by
  rw [alpha_as_finite_fold,Equiv.apply_symm_apply]
  have he : ({a,b} : Finset (X ())) = {a} ∪ {b} := by
    ext x
    simp
  rw [he]
  have hu := finite_set_fold_union (X:=X) (A:=recoverAlgebra C)
    (recovered_algebra_models C) (fun _ x => x) ({a} : Finset (X ())) ({b} : Finset (X ()))
  have ha := finite_set_fold_singleton (X:=X) (A:=recoverAlgebra C)
    (recovered_algebra_models C) (fun _ x => x) () a
  have hb := finite_set_fold_singleton (X:=X) (A:=recoverAlgebra C)
    (recovered_algebra_models C) (fun _ x => x) () b
  exact ((hu.trans (congrArg₂ (actualJoin (recoverAlgebra C)) ha hb))).symm

/-- Math Workspace anchor: h-3d1cb50da576be0d variableSupport. -/
noncomputable def variableSupport {X : Unit → Type w} {s : Unit} (t : Term monoidSignature X s) :
    Finset (X s) :=
  eval (finiteSetAlgebra X) (fun _ x => {x}) t

/-- Math Workspace anchor: h-3d1cb50da576be0d variable_support_var. -/
theorem variable_support_var {X : Unit → Type w} {s : Unit} (x : X s) :
    variableSupport (.var x : Term monoidSignature X s) = {x} := rfl

/-- Math Workspace anchor: h-3d1cb50da576be0d variable_support_bottom. -/
theorem variable_support_bottom {X : Unit → Type w} :
    variableSupport (oneTerm : Term monoidSignature X ()) = ∅ := rfl

/-- Math Workspace anchor: h-3d1cb50da576be0d variable_support_join. -/
theorem variable_support_join {X : Unit → Type w} (t r : Term monoidSignature X ()) :
    variableSupport (mulTerm t r) = variableSupport t ∪ variableSupport r :=
  eval_join (finiteSetAlgebra X) (fun _ x => {x}) t r

/-- Math Workspace anchor: h-3d1cb50da576be0d free_finite_set_from_term. -/
theorem free_finite_set_from_term {X : Unit → Type w} {s : Unit}
    (t : Term monoidSignature X s) :
    freeFiniteSetEquiv X s (freeClass joinEquations t) = variableSupport t :=
  free_evaluation_on_class joinEquations (finiteSetAlgebra X) (finite_set_algebra_models X) (fun _ x => {x}) t

/-- Math Workspace anchor: h-3d1cb50da576be0d class_eq_iff_variable_support_eq. -/
theorem class_eq_iff_variable_support_eq {X : Unit → Type w} {s : Unit}
    (t r : Term monoidSignature X s) :
    freeClass joinEquations t = freeClass joinEquations r ↔ variableSupport t = variableSupport r := by
  rw [← free_finite_set_from_term t,← free_finite_set_from_term r]
  exact free_finite_set_eq_iff s _ _

/-- Math Workspace anchor: h-3d1cb50da576be0d free_finite_set_range_exact. -/
theorem free_finite_set_range_exact (X : Unit → Type w) (s : Unit) (P : Set (X s)) :
    (∃ a : termFamily joinEquations X s, (↑(freeFiniteSetEquiv X s a) : Set (X s)) = P) ↔ P.Finite := by
  constructor
  · rintro ⟨a,rfl⟩
    exact (freeFiniteSetEquiv X s a).finite_toSet
  · intro hP
    classical
    refine ⟨(freeFiniteSetEquiv X s).symm hP.toFinset, ?_⟩
    rw [Equiv.apply_symm_apply,Set.Finite.coe_toFinset]

end MathLibrary.UniversalAlgebra.ManySorted.FiniteSetMonad
