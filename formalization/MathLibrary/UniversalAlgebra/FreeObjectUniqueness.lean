import MathLibrary.UniversalAlgebra.SyntacticFreeQuotient

namespace MathLibrary.UniversalAlgebra.FreeObjectUniqueness
open FirstOrder HSPPreservation SyntacticFreeQuotient SemanticFreeQuotient
universe u v x y w z
attribute [local instance] termAlgebraStructure languageQuotientStructure
variable {L : Language.{u,v}} {X : Type x} {Y : Type y}

/-- Math Workspace anchor: h-41afd99ac5fc3d24 FixedFreeExtensionProperty. -/
def FixedFreeExtensionProperty (E : FixedEquations L Y) {F : Type w} [L.Structure F]
    (i : X → F) : Prop :=
  ∀ (A : Type z) [L.Structure A] [Nonempty A], ModelsFixedEquations E A →
    ∀ q : X → A, ∃! f : F →[L] A, ∀ j, f (i j) = q j

/-- Math Workspace anchor: h-41afd99ac5fc3d24 free_hom_eq_of_generators. -/
theorem free_hom_eq_of_generators (E : FixedEquations L Y)
    {F : Type w} {A : Type z} [L.Structure F] [L.Structure A] [Nonempty A]
    (i : X → F) (hF : FixedFreeExtensionProperty.{u,v,x,y,w,z} E i)
    (hA : ModelsFixedEquations E A) (q : X → A)
    (f g : F →[L] A) (hf : ∀ j, f (i j) = q j) (hg : ∀ j, g (i j) = q j) :
    f=g := by
  obtain ⟨k,hk,hu⟩ := hF A hA q
  exact (hu f hf).trans (hu g hg).symm

/-- Math Workspace anchor: h-41afd99ac5fc3d24 free_hom_inverses. -/
theorem free_hom_inverses (E : FixedEquations L Y)
    {F G : Type w} [L.Structure F] [L.Structure G] [Nonempty F] [Nonempty G]
    (i : X → F) (j : X → G)
    (hFm : ModelsFixedEquations E F) (hGm : ModelsFixedEquations E G)
    (hF : FixedFreeExtensionProperty.{u,v,x,y,w,w} E i)
    (hG : FixedFreeExtensionProperty.{u,v,x,y,w,w} E j)
    (f : F →[L] G) (g : G →[L] F)
    (hf : ∀ a, f (i a) = j a) (hg : ∀ a, g (j a) = i a) :
    g.comp f = Language.Hom.id L F ∧ f.comp g = Language.Hom.id L G := by
  constructor
  · apply free_hom_eq_of_generators E i hF hFm i
    · intro a
      change g (f (i a)) = i a
      rw [hf a,hg a]
    · intro a; rfl
  · apply free_hom_eq_of_generators E j hG hGm j
    · intro a
      change f (g (j a)) = j a
      rw [hg a,hf a]
    · intro a; rfl

/-- Math Workspace anchor: h-41afd99ac5fc3d24 free_objects_unique_isomorphism. -/
theorem free_objects_unique_isomorphism (E : FixedEquations L Y) (hL : L.IsAlgebraic)
    {F G : Type w} [L.Structure F] [L.Structure G] [Nonempty F] [Nonempty G]
    (i : X → F) (j : X → G)
    (hFm : ModelsFixedEquations E F) (hGm : ModelsFixedEquations E G)
    (hF : FixedFreeExtensionProperty.{u,v,x,y,w,w} E i)
    (hG : FixedFreeExtensionProperty.{u,v,x,y,w,w} E j) :
    ∃! e : F ≃[L] G, ∀ a, e (i a) = j a := by
  obtain ⟨f,hf,uf⟩ := hF G hGm j
  obtain ⟨g,hg,_⟩ := hG F hFm i
  obtain ⟨hl,hr⟩ := free_hom_inverses E i j hFm hGm hF hG f g hf hg
  have hleft (a : F) : g (f a) = a :=
    congrArg (fun k : F →[L] F => k a) hl
  have hright (b : G) : f (g b) = b :=
    congrArg (fun k : G →[L] G => k b) hr
  let e := algebraHomEquivOfBijective hL f ⟨Function.LeftInverse.injective hleft,
    Function.RightInverse.surjective hright⟩
  refine ⟨e,hf,?_⟩
  intro k hk
  have hke : k.toHom = f := uf k.toHom hk
  ext a
  exact congrArg (fun k : F →[L] G => k a) hke

/-- Math Workspace anchor: h-41afd99ac5fc3d24 free_generators_injective_with_separating_model. -/
theorem free_generators_injective_with_separating_model (E : FixedEquations L Y)
    {F : Type w} [L.Structure F] (i : X → F)
    (hF : FixedFreeExtensionProperty.{u,v,x,y,w,z} E i)
    {A : Type z} [L.Structure A] [Nonempty A] (hA : ModelsFixedEquations E A)
    {a b : A} (hab : a ≠ b) : Function.Injective i := by
  classical
  intro p q hpq
  by_contra h
  let v : X → A := fun x => if x=q then b else a
  obtain ⟨f,hf,_⟩ := hF A hA v
  have hsep : v p = v q := by
    rw [← hf p,← hf q,hpq]
  exact hab (by simpa [v,h] using hsep)

/-- Math Workspace anchor: h-41afd99ac5fc3d24 syntactic_free_has_extension_property. -/
theorem syntactic_free_has_extension_property (E : FixedEquations L Y) (hL : L.IsAlgebraic) :
    FixedFreeExtensionProperty.{u,v,x,y,max u x,z} E (syntacticGenerator (X:=X) E) :=
  fun _ _ _ hA q => syntactic_free_universal E hL hA q

/-- Math Workspace anchor: h-41afd99ac5fc3d24 ConstantSymbol. -/
inductive ConstantSymbol : ℕ → Type
  | e : ConstantSymbol 0

/-- Math Workspace anchor: h-41afd99ac5fc3d24 constantLanguage. -/
def constantLanguage : Language where
  Functions := ConstantSymbol
  Relations := fun _ => Empty

/-- Math Workspace anchor: h-41afd99ac5fc3d24 constant_language_algebraic. -/
theorem constant_language_algebraic : constantLanguage.IsAlgebraic :=
  fun _ => inferInstanceAs (IsEmpty Empty)

/-- Math Workspace anchor: h-41afd99ac5fc3d24 collapseEquation. -/
def collapseEquation : FixedEquations constantLanguage Bool :=
  {(.var false,.var true)}

/-- Math Workspace anchor: h-41afd99ac5fc3d24 collapse_equation_iff_subsingleton. -/
theorem collapse_equation_iff_subsingleton (A : Type z) [constantLanguage.Structure A] :
    ModelsFixedEquations collapseEquation A ↔ Subsingleton A := by
  constructor
  · intro h
    constructor
    intro a b
    exact h (.var false) (.var true) (by simp [collapseEquation]) (fun x => if x then b else a)
  · intro h s t _ q
    exact h.elim _ _

/-- Math Workspace anchor: h-41afd99ac5fc3d24 CollapseFree. -/
abbrev CollapseFree := SyntacticFree collapseEquation Bool

/-- Math Workspace anchor: h-41afd99ac5fc3d24 collapse_free_nonempty. -/
theorem collapse_free_nonempty : Nonempty CollapseFree :=
  ⟨syntacticGenerator collapseEquation false⟩

/-- Math Workspace anchor: h-41afd99ac5fc3d24 collapse_free_models. -/
theorem collapse_free_models : ModelsFixedEquations collapseEquation CollapseFree :=
  syntactic_quotient_models collapseEquation constant_language_algebraic Bool

/-- Math Workspace anchor: h-41afd99ac5fc3d24 collapse_free_subsingleton. -/
theorem collapse_free_subsingleton : Subsingleton CollapseFree :=
  (collapse_equation_iff_subsingleton _).1 collapse_free_models

/-- Math Workspace anchor: h-41afd99ac5fc3d24 collapse_generators_equal. -/
theorem collapse_generators_equal :
    syntacticGenerator collapseEquation false = syntacticGenerator collapseEquation true :=
  collapse_free_subsingleton.elim _ _

/-- Math Workspace anchor: h-41afd99ac5fc3d24 collapse_generators_not_injective. -/
theorem collapse_generators_not_injective :
    ¬ Function.Injective (syntacticGenerator collapseEquation (X:=Bool)) :=
  fun h => Bool.false_ne_true (h collapse_generators_equal)

/-- Math Workspace anchor: h-41afd99ac5fc3d24 collapse_free_has_extension_property. -/
theorem collapse_free_has_extension_property :
    FixedFreeExtensionProperty.{0,0,0,0,0,z} collapseEquation
      (syntacticGenerator collapseEquation (X:=Bool)) :=
  syntactic_free_has_extension_property collapseEquation constant_language_algebraic

end MathLibrary.UniversalAlgebra.FreeObjectUniqueness
