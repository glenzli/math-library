import MathLibrary.UniversalAlgebra.ManySortedMonad

namespace MathLibrary.UniversalAlgebra.ManySorted

universe u v w z p q
variable {S : Type u} {sig : Signature.{u,v} S}
variable {X : S → Type w} {Y : S → Type z} {Z : S → Type p}

/-- Math Workspace anchor: h-91d2ebfa888bfd97 free_substitution_respects_classes. -/
theorem free_substitution_respects_classes (E : Set (Equation.{u,v,q} sig))
    (σ : ∀ s, X s → Term sig Y s) {s : S} {t r : Term sig X s}
    (h : freeClass E t = freeClass E r) :
    freeClass E (substitute σ t) = freeClass E (substitute σ r) := by
  have hm := congrArg ((freeSubstitutionHom E σ).map s) h
  rw [free_substitution_on_class,free_substitution_on_class] at hm
  exact hm

/-- Math Workspace anchor: h-91d2ebfa888bfd97 derives_preserved_by_sorted_substitution. -/
theorem derives_preserved_by_sorted_substitution (E : Set (Equation.{u,v,q} sig))
    (σ : ∀ s, X s → Term sig Y s) {s : S} {t r : Term sig X s}
    (h : Derives E X s t r) :
    Derives E Y s (substitute σ t) (substitute σ r) := by
  apply (free_class_eq_iff (E:=E) (substitute σ t) (substitute σ r)).mp
  exact free_substitution_respects_classes E σ ((free_class_eq_iff (E:=E) t r).mpr h)

/-- Math Workspace anchor: h-91d2ebfa888bfd97 free_substitution_unique_hom. -/
theorem free_substitution_unique_hom (E : Set (Equation.{u,v,q} sig))
    (σ : ∀ s, X s → Term sig Y s) (h : Hom (freeAlgebra E X) (freeAlgebra E Y))
    (hgen : ∀ s x, h.map s (freeGenerator E s x) = freeClass E (σ s x)) :
    h = freeSubstitutionHom E σ := by
  exact free_evaluation_unique E (freeAlgebra E Y) (free_models E Y)
    (fun s x => freeClass E (σ s x)) h hgen

/-- Math Workspace anchor: h-91d2ebfa888bfd97 free_substitution_composition. -/
theorem free_substitution_composition (E : Set (Equation.{u,v,q} sig))
    (σ : ∀ s, X s → Term sig Y s) (τ : ∀ s, Y s → Term sig Z s) :
    compHom (freeSubstitutionHom E τ) (freeSubstitutionHom E σ) =
      freeSubstitutionHom E (fun s x => substitute τ (σ s x)) := by
  apply free_substitution_unique_hom
  intro s x
  change (freeSubstitutionHom E τ).map s (freeClass E (σ s x)) =
    freeClass E (substitute τ (σ s x))
  exact free_substitution_on_class E τ _

/-- Math Workspace anchor: h-91d2ebfa888bfd97 free_substitution_comp_on_elements. -/
theorem free_substitution_comp_on_elements (E : Set (Equation.{u,v,q} sig))
    (σ : ∀ s, X s → Term sig Y s) (τ : ∀ s, Y s → Term sig Z s)
    (s : S) (a : termFamily E X s) :
    (freeSubstitutionHom E τ).map s ((freeSubstitutionHom E σ).map s a) =
      (freeSubstitutionHom E (fun s x => substitute τ (σ s x))).map s a :=
  congrArg (fun h => h.map s a) (free_substitution_composition E σ τ)

/-- Math Workspace anchor: h-91d2ebfa888bfd97 free_substitution_comp_on_classes. -/
theorem free_substitution_comp_on_classes (E : Set (Equation.{u,v,q} sig))
    (σ : ∀ s, X s → Term sig Y s) (τ : ∀ s, Y s → Term sig Z s)
    {s : S} (t : Term sig X s) :
    (freeSubstitutionHom E τ).map s ((freeSubstitutionHom E σ).map s (freeClass E t)) =
      freeClass E (substitute (fun s x => substitute τ (σ s x)) t) := by
  rw [free_substitution_comp_on_elements,free_substitution_on_class]

end MathLibrary.UniversalAlgebra.ManySorted
