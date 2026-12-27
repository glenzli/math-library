import MathLibrary.UniversalAlgebra.ManySortedMonad

namespace MathLibrary.UniversalAlgebra.ManySorted
universe u v w z q p
variable {S : Type u} {sig : Signature.{u,v} S}

/-- Math Workspace anchor: h-871bb28c619e82d2 TermMonadAlgebra. -/
structure TermMonadAlgebra (E : Set (Equation.{u,v,q} sig)) (X : S → Type w) where
  alpha : ∀ s, termFamily E X s → X s
  unit : ∀ s x, alpha s (freeGenerator E s x) = x
  assoc : ∀ s t, alpha s (flatten E X s t) = alpha s (rename E alpha s t)

/-- Math Workspace anchor: h-871bb28c619e82d2 term_monad_algebra_matches_concrete_fields. -/
theorem term_monad_algebra_matches_concrete_fields (E : Set (Equation.{u,v,q} sig))
    (X : S → Type (max u v w)) (a : ∀ s, termFamily E X s → X s) :
    let M : FamilyMonad.{u,max u v w} S := equationalTermMonad E
    (∃ C : TermMonadAlgebra E X, C.alpha = a) ↔
      (∀ s (x : X s), a s (M.eta s x) = x) ∧
      (∀ s (t : M.T (M.T X) s), a s (M.mu X s t) = a s (M.map a s t)) := by
  dsimp only
  constructor
  · rintro ⟨C,rfl⟩
    exact ⟨C.unit,C.assoc⟩
  · rintro ⟨hu,ha⟩
    exact ⟨⟨a,hu,ha⟩,rfl⟩

/-- Math Workspace anchor: h-871bb28c619e82d2 term_monad_algebra_ext. -/
theorem term_monad_algebra_ext {E : Set (Equation.{u,v,q} sig)} {X : S → Type w}
    {A B : TermMonadAlgebra E X} (h : ∀ s t, A.alpha s t = B.alpha s t) : A = B := by
  cases A with
  | mk a ha h'a =>
    cases B with
    | mk b hb h'b =>
      have he : a = b := funext fun s => funext fun t => h s t
      subst b
      rfl

/-- Math Workspace anchor: h-871bb28c619e82d2 modelMonadAlgebra. -/
noncomputable def modelMonadAlgebra (E : Set (Equation.{u,v,q} sig))
    (A : Algebra.{u,v,w} sig) (hA : Models A E) : TermMonadAlgebra E A.Carrier where
  alpha := (freeEvaluation E A hA (fun _ x => x)).map
  unit := fun _ _ => rfl
  assoc := by
    intro s t
    let f := freeEvaluation E A hA (fun _ x => x)
    have he : compHom f (flattenHom E A.Carrier) = compHom f (renameHom E f.map) := by
      apply free_hom_eq_of_generators hA
      intros; rfl
    exact congrArg (fun h => h.map s t) he

/-- Math Workspace anchor: h-871bb28c619e82d2 basicTermClass. -/
def basicTermClass (E : Set (Equation.{u,v,q} sig)) {X : S → Type w}
    (f : sig.Op) (a : ∀ i : Fin (sig.arity f), X (sig.input f i)) :
    termFamily E X (sig.output f) :=
  freeClass E (.app f (fun i => .var (a i)))

/-- Math Workspace anchor: h-871bb28c619e82d2 rename_basic_term. -/
theorem rename_basic_term (E : Set (Equation.{u,v,q} sig))
    {X : S → Type w} {Y : S → Type z} (g : ∀ s, X s → Y s)
    (f : sig.Op) (a : ∀ i : Fin (sig.arity f), X (sig.input f i)) :
    rename E g (sig.output f) (basicTermClass E f a) =
      basicTermClass E f (fun i => g (sig.input f i) (a i)) := by
  change (freeAlgebra E Y).op f (fun i => freeGenerator E _ (g _ (a i))) =
    freeClass E (.app f (fun i => .var (g _ (a i))))
  exact free_class_op E f _

/-- Math Workspace anchor: h-871bb28c619e82d2 flatten_basic_term. -/
theorem flatten_basic_term (E : Set (Equation.{u,v,q} sig)) (X : S → Type w)
    (f : sig.Op) (a : ∀ i : Fin (sig.arity f), termFamily E X (sig.input f i)) :
    flatten E X (sig.output f) (basicTermClass E f a) = (freeAlgebra E X).op f a := rfl

/-- Math Workspace anchor: h-871bb28c619e82d2 recoverAlgebra. -/
def recoverAlgebra {E : Set (Equation.{u,v,q} sig)} {X : S → Type w}
    (C : TermMonadAlgebra E X) : Algebra.{u,v,w} sig where
  Carrier := X
  op f a := C.alpha (sig.output f) (basicTermClass E f a)

/-- Math Workspace anchor: h-871bb28c619e82d2 recoveredAlphaHom. -/
def recoveredAlphaHom {E : Set (Equation.{u,v,q} sig)} {X : S → Type w}
    (C : TermMonadAlgebra E X) : Hom (freeAlgebra E X) (recoverAlgebra C) where
  map := C.alpha
  map_op := by
    intro f t
    have h := C.assoc (sig.output f) (basicTermClass E f t)
    rw [flatten_basic_term,rename_basic_term] at h
    exact h

/-- Math Workspace anchor: h-871bb28c619e82d2 recovered_alpha_surjective. -/
theorem recovered_alpha_surjective {E : Set (Equation.{u,v,q} sig)} {X : S → Type w}
    (C : TermMonadAlgebra E X) (s : S) : Function.Surjective ((recoveredAlphaHom C).map s) :=
  fun x => ⟨freeGenerator E s x,C.unit s x⟩

/-- Math Workspace anchor: h-871bb28c619e82d2 hom_preserves_term_eval. -/
theorem hom_preserves_term_eval {X : S → Type p}
    {A : Algebra.{u,v,w} sig} {B : Algebra.{u,v,z} sig} (h : Hom A B)
    (a : ∀ s, X s → A.Carrier s) {s : S} (t : Term sig X s) :
    h.map s (eval A a t) = eval B (fun s x => h.map s (a s x)) t := by
  induction t with
  | var x => rfl
  | app f ts ih =>
    change h.map _ (A.op f (fun i => eval A a (ts i))) = B.op f (fun i =>
      eval B (fun s x => h.map s (a s x)) (ts i))
    rw [h.map_op]
    exact congrArg (B.op f) (funext ih)

/-- Math Workspace anchor: h-871bb28c619e82d2 recovered_algebra_models. -/
theorem recovered_algebra_models {E : Set (Equation.{u,v,q} sig)} {X : S → Type w}
    (C : TermMonadAlgebra E X) : Models (recoverAlgebra C) E := by
  intro e he a
  let b : ∀ s, e.Variables s → termFamily E X s := fun s x => freeGenerator E s (a s x)
  have h := free_models E X e he b
  have h' := congrArg ((recoveredAlphaHom C).map e.sort) h
  rw [hom_preserves_term_eval,hom_preserves_term_eval] at h'
  have heq : (fun (s : S) (x : e.Variables s) => (recoveredAlphaHom C).map s (b s x)) = a :=
    funext fun s => funext fun x => C.unit s (a s x)
  rw [heq] at h'
  exact h'

/-- Math Workspace anchor: h-871bb28c619e82d2 recover_model_algebra. -/
theorem recover_model_algebra (E : Set (Equation.{u,v,q} sig))
    (A : Algebra.{u,v,w} sig) (hA : Models A E) :
    recoverAlgebra (modelMonadAlgebra E A hA) = A := by
  cases A
  rfl

/-- Math Workspace anchor: h-871bb28c619e82d2 recover_monad_algebra. -/
theorem recover_monad_algebra {E : Set (Equation.{u,v,q} sig)} {X : S → Type w}
    (C : TermMonadAlgebra E X) :
    modelMonadAlgebra E (recoverAlgebra C) (recovered_algebra_models C) = C := by
  apply term_monad_algebra_ext
  intro s t
  have he := free_evaluation_unique E (recoverAlgebra C) (recovered_algebra_models C)
    (fun _ x => x) (recoveredAlphaHom C) C.unit
  exact congrArg (fun h => h.map s t) he.symm

/-- Math Workspace anchor: h-871bb28c619e82d2 IsTermMonadHom. -/
def IsTermMonadHom {E : Set (Equation.{u,v,q} sig)}
    {X : S → Type w} {Y : S → Type z}
    (C : TermMonadAlgebra E X) (D : TermMonadAlgebra E Y) (h : ∀ s, X s → Y s) : Prop :=
  ∀ s t, h s (C.alpha s t) = D.alpha s (rename E h s t)

/-- Math Workspace anchor: h-871bb28c619e82d2 PreservesSortedOperations. -/
def PreservesSortedOperations {A : Algebra.{u,v,w} sig} {B : Algebra.{u,v,z} sig}
    (h : ∀ s, A.Carrier s → B.Carrier s) : Prop :=
  ∀ (f : sig.Op) (a : ∀ i : Fin (sig.arity f), A.Carrier (sig.input f i)),
    h (sig.output f) (A.op f a) = B.op f (fun i => h (sig.input f i) (a i))

/-- Math Workspace anchor: h-871bb28c619e82d2 monad_hom_iff_preserves_recovered_operations. -/
theorem monad_hom_iff_preserves_recovered_operations {E : Set (Equation.{u,v,q} sig)}
    {X : S → Type w} {Y : S → Type z}
    (C : TermMonadAlgebra E X) (D : TermMonadAlgebra E Y) (h : ∀ s, X s → Y s) :
    IsTermMonadHom C D h ↔ PreservesSortedOperations (A:=recoverAlgebra C) (B:=recoverAlgebra D) h := by
  constructor
  · intro hm f a
    have ha := hm (sig.output f) (basicTermClass E f a)
    rw [rename_basic_term] at ha
    exact ha
  · intro hp s t
    let f : Hom (recoverAlgebra C) (recoverAlgebra D) := ⟨h,hp⟩
    have he : compHom f (recoveredAlphaHom C) =
        compHom (recoveredAlphaHom D) (renameHom E h) := by
      apply free_hom_eq_of_generators (recovered_algebra_models D)
      intro s x
      change h s (C.alpha s (freeGenerator E s x)) =
        D.alpha s (freeGenerator E s (h s x))
      rw [C.unit,D.unit]
    exact congrArg (fun k => k.map s t) he

/-- Math Workspace anchor: h-871bb28c619e82d2 monad_hom_iff_preserves_model_operations. -/
theorem monad_hom_iff_preserves_model_operations (E : Set (Equation.{u,v,q} sig))
    (A : Algebra.{u,v,w} sig) (B : Algebra.{u,v,z} sig)
    (hA : Models A E) (hB : Models B E) (h : ∀ s, A.Carrier s → B.Carrier s) :
    IsTermMonadHom (modelMonadAlgebra E A hA) (modelMonadAlgebra E B hB) h ↔
      PreservesSortedOperations (A:=A) (B:=B) h := by
  exact monad_hom_iff_preserves_recovered_operations (modelMonadAlgebra E A hA)
    (modelMonadAlgebra E B hB) h

end MathLibrary.UniversalAlgebra.ManySorted
