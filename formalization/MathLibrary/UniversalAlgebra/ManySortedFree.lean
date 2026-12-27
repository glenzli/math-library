import MathLibrary.UniversalAlgebra.ManySortedTerms
import Mathlib.Data.Set.Basic
import Mathlib.Data.Finite.Defs
import Mathlib.Data.Quot

namespace MathLibrary.UniversalAlgebra.ManySorted
universe u v w z q
variable {S : Type u} {sig : Signature.{u,v} S}

/-- Math Workspace anchor: h-f6dd1c18c25a0f42 Equation. -/
structure Equation (sig : Signature.{u,v} S) where
  Variables : S → Type q
  finite : Finite (Sigma Variables)
  sort : S
  left : Term sig Variables sort
  right : Term sig Variables sort

/-- Math Workspace anchor: h-f6dd1c18c25a0f42 Satisfies. -/
def Satisfies (A : Algebra.{u,v,z} sig) (e : Equation.{u,v,q} sig) : Prop :=
  ∀ a : ∀ s, e.Variables s → A.Carrier s, eval A a e.left = eval A a e.right

/-- Math Workspace anchor: h-f6dd1c18c25a0f42 Models. -/
def Models (A : Algebra.{u,v,z} sig) (E : Set (Equation.{u,v,q} sig)) : Prop :=
  ∀ e ∈ E, Satisfies A e

/-- Math Workspace anchor: h-f6dd1c18c25a0f42 Derives. -/
inductive Derives (E : Set (Equation.{u,v,q} sig)) (X : S → Type w) :
    ∀ s, Term sig X s → Term sig X s → Prop
  | axiomInstance (e : Equation.{u,v,q} sig) (he : e ∈ E)
      (σ : ∀ s, e.Variables s → Term sig X s) :
      Derives E X e.sort (substitute σ e.left) (substitute σ e.right)
  | refl (s : S) (t : Term sig X s) : Derives E X s t t
  | symm {s : S} {a b : Term sig X s} : Derives E X s a b → Derives E X s b a
  | trans {s : S} {a b c : Term sig X s} :
      Derives E X s a b → Derives E X s b c → Derives E X s a c
  | congr (f : sig.Op) (a b : ∀ i : Fin (sig.arity f), Term sig X (sig.input f i)) :
      (∀ i, Derives E X (sig.input f i) (a i) (b i)) →
      Derives E X (sig.output f) (.app f a) (.app f b)

/-- Math Workspace anchor: h-f6dd1c18c25a0f42 derivationSetoid. -/
def derivationSetoid (E : Set (Equation.{u,v,q} sig)) (X : S → Type w) (s : S) :
    Setoid (Term sig X s) where
  r := Derives E X s
  iseqv := ⟨Derives.refl s,Derives.symm,Derives.trans⟩

/-- Math Workspace anchor: h-f6dd1c18c25a0f42 SortedCongruence. -/
structure SortedCongruence (A : Algebra.{u,v,z} sig) where
  rel : ∀ s, Setoid (A.Carrier s)
  compatible : ∀ (f : sig.Op) (a b : ∀ i : Fin (sig.arity f), A.Carrier (sig.input f i)),
    (∀ i, (rel _).r (a i) (b i)) → (rel _).r (A.op f a) (A.op f b)

/-- Math Workspace anchor: h-f6dd1c18c25a0f42 derivationCongruence. -/
def derivationCongruence (E : Set (Equation.{u,v,q} sig)) (X : S → Type w) :
    SortedCongruence (termAlgebra sig X) where
  rel := derivationSetoid E X
  compatible := Derives.congr

/-- Math Workspace anchor: h-f6dd1c18c25a0f42 derivation_congruence_least. -/
theorem derivation_congruence_least {E : Set (Equation.{u,v,q} sig)} {X : S → Type w}
    (C : SortedCongruence (termAlgebra sig X))
    (hc : ∀ (e : Equation.{u,v,q} sig), e ∈ E →
      ∀ σ : ∀ s, e.Variables s → Term sig X s,
        (C.rel e.sort).r (substitute σ e.left) (substitute σ e.right))
    {s : S} {a b : Term sig X s} (h : Derives E X s a b) : (C.rel s).r a b := by
  induction h with
  | axiomInstance e he σ => exact hc e he σ
  | refl s t => exact (C.rel s).refl t
  | symm _ ih => exact (C.rel _).symm ih
  | trans _ _ ih₁ ih₂ => exact (C.rel _).trans ih₁ ih₂
  | congr f a b _ ih => exact C.compatible f a b ih

/-- Math Workspace anchor: h-f6dd1c18c25a0f42 derives_sound. -/
theorem derives_sound {E : Set (Equation.{u,v,q} sig)} {X : S → Type w}
    (A : Algebra.{u,v,z} sig) (hA : Models A E) (a : ∀ s, X s → A.Carrier s)
    {s : S} {t r : Term sig X s} (h : Derives E X s t r) : eval A a t = eval A a r := by
  induction h with
  | axiomInstance e he σ =>
    rw [eval_substitute,eval_substitute]
    exact hA e he (fun s x => eval A a (σ s x))
  | refl s t => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | congr f t r _ ih =>
    change A.op f (fun i => eval A a (t i)) = A.op f (fun i => eval A a (r i))
    exact congrArg (A.op f) (funext ih)

/-- Math Workspace anchor: h-f6dd1c18c25a0f42 freeClass. -/
def freeClass (E : Set (Equation.{u,v,q} sig)) {X : S → Type w}
    {s : S} (t : Term sig X s) : Quotient (derivationSetoid E X s) :=
  Quotient.mk _ t

/-- Math Workspace anchor: h-f6dd1c18c25a0f42 freeAlgebra. -/
noncomputable def freeAlgebra (E : Set (Equation.{u,v,q} sig)) (X : S → Type w) :
    Algebra.{u,v,max u v w} sig where
  Carrier s := Quotient (derivationSetoid E X s)
  op f a := freeClass E (.app f (fun i => (a i).out))

/-- Math Workspace anchor: h-f6dd1c18c25a0f42 free_class_eq_iff. -/
theorem free_class_eq_iff {E : Set (Equation.{u,v,q} sig)} {X : S → Type w}
    {s : S} (t r : Term sig X s) :
    freeClass E t = freeClass E r ↔ Derives E X s t r :=
  ⟨fun h => Quotient.exact h,fun h => @Quotient.sound _ (derivationSetoid E X s) t r h⟩

/-- Math Workspace anchor: h-f6dd1c18c25a0f42 free_class_op. -/
theorem free_class_op (E : Set (Equation.{u,v,q} sig)) {X : S → Type w}
    (f : sig.Op) (t : ∀ i, Term sig X (sig.input f i)) :
    (freeAlgebra E X).op f (fun i => freeClass E (t i)) = freeClass E (.app f t) := by
  apply Quotient.sound
  apply Derives.congr
  intro i
  exact Quotient.exact (Quotient.out_eq (freeClass E (t i)))

/-- Math Workspace anchor: h-f6dd1c18c25a0f42 freeGenerator. -/
def freeGenerator (E : Set (Equation.{u,v,q} sig)) {X : S → Type w} (s : S) (x : X s) :
    (freeAlgebra E X).Carrier s := freeClass E (.var x)

/-- Math Workspace anchor: h-f6dd1c18c25a0f42 free_eval_substitution. -/
theorem free_eval_substitution (E : Set (Equation.{u,v,q} sig)) {X : S → Type w}
    {Y : S → Type z} (σ : ∀ s, Y s → Term sig X s) {s : S} (t : Term sig Y s) :
    eval (freeAlgebra E X) (fun s y => freeClass E (σ s y)) t =
      freeClass E (substitute σ t) := by
  induction t with
  | var x => rfl
  | app f ts ih =>
    change (freeAlgebra E X).op f
        (fun i => eval (freeAlgebra E X) (fun s y => freeClass E (σ s y)) (ts i)) =
      freeClass E (.app f (fun i => substitute σ (ts i)))
    rw [funext ih,free_class_op]

/-- Math Workspace anchor: h-f6dd1c18c25a0f42 free_eval_generator. -/
theorem free_eval_generator (E : Set (Equation.{u,v,q} sig)) {X : S → Type w}
    {s : S} (t : Term sig X s) :
    eval (freeAlgebra E X) (freeGenerator E) t = freeClass E t := by
  induction t with
  | var x => rfl
  | app f ts ih =>
    change (freeAlgebra E X).op f (fun i => eval (freeAlgebra E X) (freeGenerator E) (ts i)) =
      freeClass E (.app f ts)
    rw [funext ih,free_class_op]

/-- Math Workspace anchor: h-f6dd1c18c25a0f42 free_models. -/
theorem free_models (E : Set (Equation.{u,v,q} sig)) (X : S → Type w) :
    Models (freeAlgebra E X) E := by
  intro e he a
  let σ : ∀ s, e.Variables s → Term sig X s := fun s y => (a s y).out
  have ha : a = fun s y => freeClass E (σ s y) :=
    funext fun s => funext fun y => (Quotient.out_eq (a s y)).symm
  rw [ha,free_eval_substitution,free_eval_substitution]
  exact Quotient.sound (Derives.axiomInstance e he σ)

/-- Math Workspace anchor: h-f6dd1c18c25a0f42 freeEvaluation. -/
noncomputable def freeEvaluation (E : Set (Equation.{u,v,q} sig)) {X : S → Type w}
    (A : Algebra.{u,v,z} sig) (hA : Models A E) (a : ∀ s, X s → A.Carrier s) :
    Hom (freeAlgebra E X) A where
  map s := Quotient.lift (eval A a) (fun _ _ h => derives_sound A hA a h)
  map_op := by
    intro f q
    change eval A a (.app f (fun i => (q i).out)) =
      A.op f (fun i => Quotient.lift (eval A a) (fun _ _ h => derives_sound A hA a h) (q i))
    change A.op f (fun i => eval A a (q i).out) = _
    congr 1
    funext i
    exact congrArg (Quotient.lift (eval A a) (fun _ _ h => derives_sound A hA a h))
      (Quotient.out_eq (q i))

/-- Math Workspace anchor: h-f6dd1c18c25a0f42 free_evaluation_on_class. -/
theorem free_evaluation_on_class (E : Set (Equation.{u,v,q} sig)) {X : S → Type w}
    (A : Algebra.{u,v,z} sig) (hA : Models A E) (a : ∀ s, X s → A.Carrier s)
    {s : S} (t : Term sig X s) :
    (freeEvaluation E A hA a).map s (freeClass E t) = eval A a t := rfl

/-- Math Workspace anchor: h-f6dd1c18c25a0f42 free_evaluation_unique. -/
theorem free_evaluation_unique (E : Set (Equation.{u,v,q} sig)) {X : S → Type w}
    (A : Algebra.{u,v,z} sig) (hA : Models A E) (a : ∀ s, X s → A.Carrier s)
    (h : Hom (freeAlgebra E X) A)
    (hh : ∀ s x, h.map s (freeGenerator E s x) = a s x) :
    h = freeEvaluation E A hA a := by
  apply hom_ext
  intro s q
  obtain ⟨t,rfl⟩ := Quotient.mk_surjective q
  change h.map s (freeClass E t) = eval A a t
  induction t with
  | var x => exact hh _ x
  | app f ts ih =>
    rw [← free_class_op E f ts,h.map_op]
    change A.op f (fun i => h.map _ (freeClass E (ts i))) =
      A.op f (fun i => eval A a (ts i))
    exact congrArg (A.op f) (funext ih)

/-- Math Workspace anchor: h-f6dd1c18c25a0f42 free_algebra_universal. -/
theorem free_algebra_universal (E : Set (Equation.{u,v,q} sig)) {X : S → Type w}
    (A : Algebra.{u,v,z} sig) (hA : Models A E) (a : ∀ s, X s → A.Carrier s) :
    ∃! h : Hom (freeAlgebra E X) A, ∀ s x, h.map s (freeGenerator E s x) = a s x :=
  ⟨freeEvaluation E A hA a,fun _ _ => rfl,fun h hh => free_evaluation_unique E A hA a h hh⟩

/-- Math Workspace anchor: h-f6dd1c18c25a0f42 many_sorted_equational_completeness. -/
theorem many_sorted_equational_completeness (E : Set (Equation.{u,v,q} sig))
    {X : S → Type w} {s : S} (t r : Term sig X s) :
    Derives E X s t r ↔
      ∀ (A : Algebra.{u,v,max u v w} sig), Models A E →
        ∀ a : ∀ s, X s → A.Carrier s, eval A a t = eval A a r := by
  constructor
  · intro h A hA a
    exact derives_sound A hA a h
  · intro h
    have he := h (freeAlgebra E X) (free_models E X) (freeGenerator E)
    rw [free_eval_generator,free_eval_generator] at he
    exact Quotient.exact he

/-- Math Workspace anchor: h-f6dd1c18c25a0f42 free_sort_empty_iff. -/
theorem free_sort_empty_iff (E : Set (Equation.{u,v,q} sig)) {X : S → Type w} (s : S) :
    IsEmpty ((freeAlgebra E X).Carrier s) ↔ IsEmpty (Term sig X s) := by
  constructor
  · intro h
    exact ⟨fun t => h.false (freeClass E t)⟩
  · intro h
    refine ⟨?_⟩
    intro q
    obtain ⟨t,_⟩ := Quotient.mk_surjective q
    exact h.false t

end MathLibrary.UniversalAlgebra.ManySorted
