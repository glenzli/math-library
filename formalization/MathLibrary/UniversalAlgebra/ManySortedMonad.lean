import MathLibrary.UniversalAlgebra.ManySortedFree

namespace MathLibrary.UniversalAlgebra.ManySorted
universe u v w z q p
variable {S : Type u} {sig : Signature.{u,v} S}

/-- Math Workspace anchor: h-5a307d98d55bbc97 idHom. -/
def idHom (A : Algebra.{u,v,w} sig) : Hom A A where
  map := fun _ a => a
  map_op := by intros; rfl

/-- Math Workspace anchor: h-5a307d98d55bbc97 compHom. -/
def compHom {A : Algebra.{u,v,w} sig} {B : Algebra.{u,v,z} sig} {C : Algebra.{u,v,p} sig}
    (g : Hom B C) (f : Hom A B) : Hom A C where
  map := fun s a => g.map s (f.map s a)
  map_op := by
    intro f' x
    rw [f.map_op,g.map_op]

/-- Math Workspace anchor: h-5a307d98d55bbc97 free_hom_eq_of_generators. -/
theorem free_hom_eq_of_generators {E : Set (Equation.{u,v,q} sig)} {X : S → Type w}
    {A : Algebra.{u,v,z} sig} (hA : Models A E)
    {f g : Hom (freeAlgebra E X) A}
    (h : ∀ s x, f.map s (freeGenerator E s x) = g.map s (freeGenerator E s x)) : f = g := by
  let a : ∀ s, X s → A.Carrier s := fun s x => g.map s (freeGenerator E s x)
  exact (free_evaluation_unique E A hA a f h).trans
    (free_evaluation_unique E A hA a g (fun _ _ => rfl)).symm

/-- Math Workspace anchor: h-5a307d98d55bbc97 termFamily. -/
abbrev termFamily (E : Set (Equation.{u,v,q} sig)) (X : S → Type w) : S → Type (max u v w) :=
  (freeAlgebra E X).Carrier

/-- Math Workspace anchor: h-5a307d98d55bbc97 renameHom. -/
noncomputable def renameHom (E : Set (Equation.{u,v,q} sig)) {X : S → Type w} {Y : S → Type z}
    (f : ∀ s, X s → Y s) : Hom (freeAlgebra E X) (freeAlgebra E Y) :=
  freeEvaluation E (freeAlgebra E Y) (free_models E Y) (fun s x => freeGenerator E s (f s x))

/-- Math Workspace anchor: h-5a307d98d55bbc97 rename. -/
noncomputable def rename (E : Set (Equation.{u,v,q} sig)) {X : S → Type w} {Y : S → Type z}
    (f : ∀ s, X s → Y s) : ∀ s, termFamily E X s → termFamily E Y s :=
  (renameHom E f).map

/-- Math Workspace anchor: h-5a307d98d55bbc97 rename_generator. -/
theorem rename_generator (E : Set (Equation.{u,v,q} sig)) {X : S → Type w} {Y : S → Type z}
    (f : ∀ s, X s → Y s) (s : S) (x : X s) :
    rename E f s (freeGenerator E s x) = freeGenerator E s (f s x) := rfl

/-- Math Workspace anchor: h-5a307d98d55bbc97 rename_hom_id. -/
theorem rename_hom_id (E : Set (Equation.{u,v,q} sig)) (X : S → Type w) :
    renameHom E (fun s (x : X s) => x) = idHom (freeAlgebra E X) := by
  apply free_hom_eq_of_generators (free_models E X)
  intros; rfl

/-- Math Workspace anchor: h-5a307d98d55bbc97 rename_hom_comp. -/
theorem rename_hom_comp (E : Set (Equation.{u,v,q} sig)) {X : S → Type w}
    {Y : S → Type z} {Z : S → Type p} (f : ∀ s, X s → Y s) (g : ∀ s, Y s → Z s) :
    renameHom E (fun s x => g s (f s x)) = compHom (renameHom E g) (renameHom E f) := by
  apply free_hom_eq_of_generators (free_models E Z)
  intros; rfl

/-- Math Workspace anchor: h-5a307d98d55bbc97 rename_id. -/
theorem rename_id (E : Set (Equation.{u,v,q} sig)) (X : S → Type w)
    (s : S) (a : termFamily E X s) : rename E (fun s (x : X s) => x) s a = a :=
  congrArg (fun h => h.map s a) (rename_hom_id E X)

/-- Math Workspace anchor: h-5a307d98d55bbc97 rename_comp. -/
theorem rename_comp (E : Set (Equation.{u,v,q} sig)) {X : S → Type w}
    {Y : S → Type z} {Z : S → Type p} (f : ∀ s, X s → Y s) (g : ∀ s, Y s → Z s)
    (s : S) (a : termFamily E X s) :
    rename E (fun s x => g s (f s x)) s a = rename E g s (rename E f s a) :=
  congrArg (fun h => h.map s a) (rename_hom_comp E f g)

/-- Math Workspace anchor: h-5a307d98d55bbc97 flattenHom. -/
noncomputable def flattenHom (E : Set (Equation.{u,v,q} sig)) (X : S → Type w) :
    Hom (freeAlgebra E (termFamily E X)) (freeAlgebra E X) :=
  freeEvaluation E (freeAlgebra E X) (free_models E X) (fun _ a => a)

/-- Math Workspace anchor: h-5a307d98d55bbc97 flatten. -/
noncomputable def flatten (E : Set (Equation.{u,v,q} sig)) (X : S → Type w) :
    ∀ s, termFamily E (termFamily E X) s → termFamily E X s :=
  (flattenHom E X).map

/-- Math Workspace anchor: h-5a307d98d55bbc97 flatten_generator. -/
theorem flatten_generator (E : Set (Equation.{u,v,q} sig)) (X : S → Type w)
    (s : S) (a : termFamily E X s) :
    flatten E X s (freeGenerator E s a) = a := rfl

/-- Math Workspace anchor: h-5a307d98d55bbc97 freeSubstitutionHom. -/
noncomputable def freeSubstitutionHom (E : Set (Equation.{u,v,q} sig))
    {X : S → Type w} {Y : S → Type z} (σ : ∀ s, X s → Term sig Y s) :
    Hom (freeAlgebra E X) (freeAlgebra E Y) :=
  freeEvaluation E (freeAlgebra E Y) (free_models E Y) (fun s x => freeClass E (σ s x))

/-- Math Workspace anchor: h-5a307d98d55bbc97 free_substitution_on_class. -/
theorem free_substitution_on_class (E : Set (Equation.{u,v,q} sig))
    {X : S → Type w} {Y : S → Type z} (σ : ∀ s, X s → Term sig Y s)
    {s : S} (t : Term sig X s) :
    (freeSubstitutionHom E σ).map s (freeClass E t) = freeClass E (substitute σ t) :=
  free_eval_substitution E σ t

/-- Math Workspace anchor: h-5a307d98d55bbc97 flatten_chosen_representatives. -/
theorem flatten_chosen_representatives (E : Set (Equation.{u,v,q} sig)) (X : S → Type w)
    (σ : ∀ s, termFamily E X s → Term sig X s)
    (hσ : ∀ s a, freeClass E (σ s a) = a)
    {s : S} (t : Term sig (termFamily E X) s) :
    flatten E X s (freeClass E t) = freeClass E (substitute σ t) := by
  change eval (freeAlgebra E X) (fun _ a => a) t = freeClass E (substitute σ t)
  have he : (fun (s : S) (a : termFamily E X s) => a) =
      fun s a => freeClass E (σ s a) := funext fun s => funext fun a => (hσ s a).symm
  rw [he,free_eval_substitution]

/-- Math Workspace anchor: h-5a307d98d55bbc97 flatten_natural_hom. -/
theorem flatten_natural_hom (E : Set (Equation.{u,v,q} sig))
    {X : S → Type w} {Y : S → Type z} (f : ∀ s, X s → Y s) :
    compHom (renameHom E f) (flattenHom E X) =
      compHom (flattenHom E Y) (renameHom E (rename E f)) := by
  apply free_hom_eq_of_generators (free_models E Y)
  intros; rfl

/-- Math Workspace anchor: h-5a307d98d55bbc97 flatten_natural. -/
theorem flatten_natural (E : Set (Equation.{u,v,q} sig))
    {X : S → Type w} {Y : S → Type z} (f : ∀ s, X s → Y s)
    (s : S) (a : termFamily E (termFamily E X) s) :
    rename E f s (flatten E X s a) =
      flatten E Y s (rename E (rename E f) s a) :=
  congrArg (fun h => h.map s a) (flatten_natural_hom E f)

/-- Math Workspace anchor: h-4e1f55dd262bcb5f flatten_unit_right_hom. -/
theorem flatten_unit_right_hom (E : Set (Equation.{u,v,q} sig)) (X : S → Type w) :
    compHom (flattenHom E X) (renameHom E (freeGenerator E : ∀ s, X s → termFamily E X s)) =
      idHom (freeAlgebra E X) := by
  apply free_hom_eq_of_generators (free_models E X)
  intros; rfl

/-- Math Workspace anchor: h-4e1f55dd262bcb5f flatten_unit_right. -/
theorem flatten_unit_right (E : Set (Equation.{u,v,q} sig)) (X : S → Type w)
    (s : S) (a : termFamily E X s) :
    flatten E X s (rename E (freeGenerator E : ∀ s, X s → termFamily E X s) s a) = a :=
  congrArg (fun h => h.map s a) (flatten_unit_right_hom E X)

/-- Math Workspace anchor: h-4e1f55dd262bcb5f flatten_assoc_hom. -/
theorem flatten_assoc_hom (E : Set (Equation.{u,v,q} sig)) (X : S → Type w) :
    compHom (flattenHom E X) (flattenHom E (termFamily E X)) =
      compHom (flattenHom E X) (renameHom E (flatten E X)) := by
  apply free_hom_eq_of_generators (free_models E X)
  intros; rfl

/-- Math Workspace anchor: h-4e1f55dd262bcb5f flatten_assoc. -/
theorem flatten_assoc (E : Set (Equation.{u,v,q} sig)) (X : S → Type w)
    (s : S) (a : termFamily E (termFamily E (termFamily E X)) s) :
    flatten E X s (flatten E (termFamily E X) s a) =
      flatten E X s (rename E (flatten E X) s a) :=
  congrArg (fun h => h.map s a) (flatten_assoc_hom E X)

/-- Math Workspace anchor: h-4e1f55dd262bcb5f FamilyMonad. -/
structure FamilyMonad (S : Type u) where
  T : (S → Type w) → (S → Type w)
  map : ∀ {X Y : S → Type w}, (∀ s, X s → Y s) → ∀ s, T X s → T Y s
  eta : ∀ {X : S → Type w}, ∀ s, X s → T X s
  mu : ∀ (X : S → Type w), ∀ s, T (T X) s → T X s
  map_id : ∀ (X : S → Type w) s (a : T X s), map (fun s (x : X s) => x) s a = a
  map_comp : ∀ {X Y Z : S → Type w} (f : ∀ s, X s → Y s) (g : ∀ s, Y s → Z s)
    s (a : T X s), map (fun s x => g s (f s x)) s a = map g s (map f s a)
  eta_natural : ∀ {X Y : S → Type w} (f : ∀ s, X s → Y s) s (x : X s),
    map f s (eta s x) = eta s (f s x)
  mu_natural : ∀ {X Y : S → Type w} (f : ∀ s, X s → Y s) s (a : T (T X) s),
    map f s (mu X s a) = mu Y s (map (map f) s a)
  unit_left : ∀ (X : S → Type w) s (a : T X s), mu X s (eta s a) = a
  unit_right : ∀ (X : S → Type w) s (a : T X s), mu X s (map (@eta X) s a) = a
  assoc : ∀ (X : S → Type w) s (a : T (T (T X)) s),
    mu X s (mu (T X) s a) = mu X s (map (mu X) s a)

/-- Math Workspace anchor: h-4e1f55dd262bcb5f equationalTermMonad. -/
noncomputable def equationalTermMonad (E : Set (Equation.{u,v,q} sig)) :
    FamilyMonad.{u,max u v w} S where
  T := termFamily E
  map := rename E
  eta := freeGenerator E
  mu := flatten E
  map_id := rename_id E
  map_comp := rename_comp E
  eta_natural := rename_generator E
  mu_natural := flatten_natural E
  unit_left := flatten_generator E
  unit_right := flatten_unit_right E
  assoc := flatten_assoc E

end MathLibrary.UniversalAlgebra.ManySorted
