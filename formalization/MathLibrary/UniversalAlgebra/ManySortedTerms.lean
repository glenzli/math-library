import Mathlib.Data.Fin.Basic

namespace MathLibrary.UniversalAlgebra.ManySorted

universe u v w z
variable {S : Type u}

/-- Math Workspace anchor: h-4abf14ff5310cd20 Signature. -/
structure Signature (S : Type u) where
  Op : Type v
  arity : Op → ℕ
  input : (f : Op) → Fin (arity f) → S
  output : Op → S

/-- Math Workspace anchor: h-4abf14ff5310cd20 Algebra. -/
structure Algebra (sig : Signature.{u,v} S) where
  Carrier : S → Type w
  op : (f : sig.Op) → (∀ i : Fin (sig.arity f), Carrier (sig.input f i)) → Carrier (sig.output f)

variable {sig : Signature.{u,v} S}

/-- Math Workspace anchor: h-4abf14ff5310cd20 Hom. -/
structure Hom (A : Algebra.{u,v,w} sig) (B : Algebra.{u,v,z} sig) where
  map : ∀ s, A.Carrier s → B.Carrier s
  map_op : ∀ (f : sig.Op) (a : ∀ i : Fin (sig.arity f), A.Carrier (sig.input f i)),
    map (sig.output f) (A.op f a) = B.op f (fun i => map (sig.input f i) (a i))

/-- Math Workspace anchor: h-4abf14ff5310cd20 hom_ext. -/
theorem hom_ext {A : Algebra.{u,v,w} sig} {B : Algebra.{u,v,z} sig}
    {f g : Hom A B} (h : ∀ s a, f.map s a = g.map s a) : f = g := by
  cases f with
  | mk f hf =>
    cases g with
    | mk g hg =>
      have he : f = g := funext fun s => funext fun a => h s a
      subst g
      rfl

/-- Math Workspace anchor: h-4abf14ff5310cd20 Term. -/
inductive Term (sig : Signature.{u,v} S) (X : S → Type w) : S → Type (max v w u)
  | var {s : S} : X s → Term sig X s
  | app (f : sig.Op) : (∀ i : Fin (sig.arity f), Term sig X (sig.input f i)) → Term sig X (sig.output f)

/-- Math Workspace anchor: h-4abf14ff5310cd20 termAlgebra. -/
def termAlgebra (sig : Signature.{u,v} S) (X : S → Type w) :
    Algebra.{u,v,max u v w} sig where
  Carrier := Term sig X
  op := Term.app

/-- Math Workspace anchor: h-4abf14ff5310cd20 eval. -/
def eval {X : S → Type w} (A : Algebra.{u,v,z} sig)
    (a : ∀ s, X s → A.Carrier s) : ∀ {s}, Term sig X s → A.Carrier s
  | _, .var x => a _ x
  | _, .app f t => A.op f (fun i => eval A a (t i))

/-- Math Workspace anchor: h-4abf14ff5310cd20 evalHom. -/
def evalHom {X : S → Type w} (A : Algebra.{u,v,z} sig)
    (a : ∀ s, X s → A.Carrier s) : Hom (termAlgebra sig X) A where
  map := fun _ t => eval A a t
  map_op := by intro f t; rfl

/-- Math Workspace anchor: h-4abf14ff5310cd20 eval_hom_on_var. -/
theorem eval_hom_on_var {X : S → Type w} (A : Algebra.{u,v,z} sig)
    (a : ∀ s, X s → A.Carrier s) (s : S) (x : X s) :
    (evalHom A a).map s (.var x) = a s x := rfl

/-- Math Workspace anchor: h-4abf14ff5310cd20 eval_hom_unique. -/
theorem eval_hom_unique {X : S → Type w} (A : Algebra.{u,v,z} sig)
    (a : ∀ s, X s → A.Carrier s) (h : Hom (termAlgebra sig X) A)
    (hh : ∀ s x, h.map s (.var x) = a s x) : h = evalHom A a := by
  apply hom_ext
  intro s t
  induction t with
  | var x => exact hh _ x
  | app f ts ih =>
    change h.map (sig.output f) ((termAlgebra sig X).op f ts) = A.op f (fun i => eval A a (ts i))
    rw [h.map_op]
    congr 1
    exact funext ih

/-- Math Workspace anchor: h-4abf14ff5310cd20 term_algebra_universal. -/
theorem term_algebra_universal {X : S → Type w} (A : Algebra.{u,v,z} sig)
    (a : ∀ s, X s → A.Carrier s) :
    ∃! h : Hom (termAlgebra sig X) A, ∀ s x, h.map s (.var x) = a s x :=
  ⟨evalHom A a,eval_hom_on_var A a,fun h hh => eval_hom_unique A a h hh⟩

/-- Math Workspace anchor: h-4abf14ff5310cd20 substitute. -/
def substitute {X : S → Type w} {Y : S → Type z}
    (σ : ∀ s, X s → Term sig Y s) {s : S} (t : Term sig X s) : Term sig Y s :=
  eval (termAlgebra sig Y) σ t

/-- Math Workspace anchor: h-4abf14ff5310cd20 substitute_var. -/
theorem substitute_var {X : S → Type w} {Y : S → Type z}
    (σ : ∀ s, X s → Term sig Y s) (s : S) (x : X s) :
    substitute σ (.var x) = σ s x := rfl

/-- Math Workspace anchor: h-4abf14ff5310cd20 substitute_app. -/
theorem substitute_app {X : S → Type w} {Y : S → Type z}
    (σ : ∀ s, X s → Term sig Y s) (f : sig.Op) (t : ∀ i, Term sig X (sig.input f i)) :
    substitute σ (.app f t) = .app f (fun i => substitute σ (t i)) := rfl

/-- Math Workspace anchor: h-4abf14ff5310cd20 substitution_is_unique_hom. -/
theorem substitution_is_unique_hom {X : S → Type w} {Y : S → Type z}
    (σ : ∀ s, X s → Term sig Y s) :
    ∃! h : Hom (termAlgebra sig X) (termAlgebra sig Y),
      ∀ s x, h.map s (.var x) = σ s x :=
  term_algebra_universal (termAlgebra sig Y) σ

universe q
/-- Math Workspace anchor: h-4abf14ff5310cd20 eval_substitute. -/
theorem eval_substitute {X : S → Type w} {Y : S → Type z}
    (A : Algebra.{u,v,q} sig) (a : ∀ s, Y s → A.Carrier s)
    (σ : ∀ s, X s → Term sig Y s) {s : S} (t : Term sig X s) :
    eval A a (substitute σ t) = eval A (fun s x => eval A a (σ s x)) t := by
  induction t with
  | var x => rfl
  | app f ts ih =>
    change A.op f (fun i => eval A a (substitute σ (ts i))) =
      A.op f (fun i => eval A (fun s x => eval A a (σ s x)) (ts i))
    congr 1
    exact funext ih

end MathLibrary.UniversalAlgebra.ManySorted
