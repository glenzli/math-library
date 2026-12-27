import MathLibrary.UniversalAlgebra.BirkhoffSubdirect

namespace MathLibrary.UniversalAlgebra
open FirstOrder
universe u v w z
variable {L : Language.{u,v}} {A : Type w} [L.Structure A]
attribute [local instance] languageQuotientStructure coordinate_structure

/-- Math Workspace anchor: h-ca9f65d077c9a4a4 LanguageIdentityHolds. -/
def LanguageIdentityHolds (A : Type w) {L : Language.{u,v}} [L.Structure A]
    {n : ℕ} (s t : L.Term (Fin n)) : Prop :=
  ∀ x : Fin n → A, s.realize x = t.realize x

/-- Math Workspace anchor: h-ca9f65d077c9a4a4 identity_holds_of_surjective_hom. -/
theorem identity_holds_of_surjective_hom {B : Type z} [L.Structure B]
    (f : A →[L] B) (hf : Function.Surjective f)
    {n : ℕ} {s t : L.Term (Fin n)}
    (h : LanguageIdentityHolds A s t) : LanguageIdentityHolds B s t := by
  intro y
  let x : Fin n → A := Function.surjInv hf ∘ y
  have hx : f ∘ x = y := funext fun i => Function.surjInv_eq hf (y i)
  rw [← hx,Language.HomClass.realize_term f,Language.HomClass.realize_term f,h x]

/-- Math Workspace anchor: h-ca9f65d077c9a4a4 identity_holds_of_injective_hom. -/
theorem identity_holds_of_injective_hom {B : Type z} [L.Structure B]
    (f : A →[L] B) (hf : Function.Injective f)
    {n : ℕ} {s t : L.Term (Fin n)}
    (h : LanguageIdentityHolds B s t) : LanguageIdentityHolds A s t := by
  intro x
  apply hf
  rw [← Language.HomClass.realize_term f,← Language.HomClass.realize_term f]
  exact h (f ∘ x)

/-- Math Workspace anchor: h-ca9f65d077c9a4a4 identity_holds_in_dependent_product. -/
theorem identity_holds_in_dependent_product {I : Type z} {B : I → Type w}
    [∀ i, L.Structure (B i)] {n : ℕ} {s t : L.Term (Fin n)}
    (h : ∀ i, LanguageIdentityHolds (B i) s t) :
    LanguageIdentityHolds (∀ i, B i) s t := by
  intro x
  funext i
  rw [coordinate_term_realize (L:=L) B s x i,
    coordinate_term_realize (L:=L) B t x i]
  exact h i (fun v => x v i)

/-- Math Workspace anchor: h-ca9f65d077c9a4a4 equational_theory_of_surjective_hom. -/
theorem equational_theory_of_surjective_hom {B : Type z} [L.Structure B]
    (E : EquationalTheory L) (f : A →[L] B) (hf : Function.Surjective f)
    (h : SatisfiesEquations E A) : SatisfiesEquations E B := by
  intro n s t hm
  exact identity_holds_of_surjective_hom f hf (h n s t hm)

/-- Math Workspace anchor: h-ca9f65d077c9a4a4 identity_holds_in_subsingleton. -/
theorem identity_holds_in_subsingleton [Subsingleton A]
    {n : ℕ} (s t : L.Term (Fin n)) : LanguageIdentityHolds A s t :=
  fun _ => Subsingleton.elim _ _

/-- Math Workspace anchor: h-ca9f65d077c9a4a4 equation_detected_by_subdirectly_irreducible_members. -/
theorem equation_detected_by_subdirectly_irreducible_members (hL : L.IsAlgebraic)
    (E : EquationalTheory L) {n : ℕ} (s t : L.Term (Fin n)) :
    (∀ (A : Type w) [L.Structure A], Nonempty A → SatisfiesEquations E A →
      LanguageIdentityHolds A s t) ↔
    (∀ (A : Type w) [L.Structure A], SatisfiesEquations E A →
      IsLanguageSubdirectlyIrreducible L A → LanguageIdentityHolds A s t) := by
  constructor
  · intro h A _ hE hSI
    letI := hSI.1
    exact h A inferInstance hE
  · intro h A _ _ hE
    classical
    by_cases hss : Subsingleton A
    · letI := hss
      exact identity_holds_in_subsingleton s t
    · let C : SeparatingCongruenceFamily L A →
          AlgebraCongruence (interpretedFinitaryOperations L A) := Subtype.val
      have hrep := birkhoff_subdirect_representation (L:=L) (A:=A) hL
      have hfactor (i : SeparatingCongruenceFamily L A) :
          LanguageIdentityHolds (Quotient (C i).val) s t := by
        apply h (Quotient (C i).val)
        · exact equational_theory_of_surjective_hom E
            (languageQuotientProjection hL (C i).property)
            (language_quotient_projection_surjective hL (C i).property) hE
        · exact hrep.1 i
      exact identity_holds_of_injective_hom (quotientFamilyMap hL C) hrep.2.1
        (identity_holds_in_dependent_product hfactor)

end MathLibrary.UniversalAlgebra
