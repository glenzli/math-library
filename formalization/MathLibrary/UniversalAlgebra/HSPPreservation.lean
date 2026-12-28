import MathLibrary.UniversalAlgebra.JonssonConverse
import MathLibrary.UniversalAlgebra.NearUnanimitySubproducts

namespace MathLibrary.UniversalAlgebra.HSPPreservation

open FirstOrder
attribute [local instance] coordinate_structure
universe u v a b i x w

variable {L : Language.{u,v}} {X : Type x}

/-- Math Workspace anchor: h-6983920b598f5f10 IdentityHolds. -/
def IdentityHolds (s t : L.Term X) (A : Type a) [L.Structure A] : Prop :=
  ∀ q : X → A, s.realize q = t.realize q

/-- Math Workspace anchor: h-6983920b598f5f10 identity_surjective_image. -/
theorem identity_surjective_image {A : Type a} {B : Type b}
    [L.Structure A] [L.Structure B] (s t : L.Term X)
    (f : A →[L] B) (hf : Function.Surjective f) (h : IdentityHolds s t A) :
    IdentityHolds s t B := by
  intro q
  choose r hr using fun j => hf (q j)
  have he : f ∘ r = q := funext hr
  rw [← he,Language.HomClass.realize_term f,Language.HomClass.realize_term f,h r]

/-- Math Workspace anchor: h-6983920b598f5f10 identity_injective_hom_pullback. -/
theorem identity_injective_hom_pullback {A : Type a} {B : Type b}
    [L.Structure A] [L.Structure B] (s t : L.Term X)
    (f : A →[L] B) (hf : Function.Injective f) (h : IdentityHolds s t B) :
    IdentityHolds s t A := by
  intro q
  apply hf
  rw [← Language.HomClass.realize_term f,← Language.HomClass.realize_term f]
  exact h (f ∘ q)

/-- Math Workspace anchor: h-6983920b598f5f10 identity_substructure. -/
theorem identity_substructure {A : Type a} [L.Structure A] (s t : L.Term X)
    (S : L.Substructure A) (h : IdentityHolds s t A) :
    IdentityHolds s t S :=
  identity_injective_hom_pullback s t S.subtype.toHom S.subtype.injective h

/-- Math Workspace anchor: h-6983920b598f5f10 identity_isomorphic. -/
theorem identity_isomorphic {A : Type a} {B : Type b}
    [L.Structure A] [L.Structure B] (s t : L.Term X) (e : A ≃[L] B) :
    IdentityHolds s t A ↔ IdentityHolds s t B :=
  ⟨identity_surjective_image s t e.toHom e.surjective,
    identity_surjective_image s t e.symm.toHom e.symm.surjective⟩

/-- Math Workspace anchor: h-6983920b598f5f10 identity_coordinate_product. -/
theorem identity_coordinate_product {I : Type i} (A : I → Type a)
    [∀ j,L.Structure (A j)] (s t : L.Term X) (h : ∀ j, IdentityHolds s t (A j)) :
    IdentityHolds s t (∀ j,A j) := by
  intro q
  funext j
  rw [coordinate_term_realize (L:=L) A s q j,coordinate_term_realize (L:=L) A t q j]
  exact h j _

/-- Math Workspace anchor: h-6983920b598f5f10 identity_subsingleton. -/
theorem identity_subsingleton {A : Type a} [L.Structure A] [Subsingleton A]
    (s t : L.Term X) : IdentityHolds s t A := fun _ => Subsingleton.elim _ _

/-- Math Workspace anchor: h-6983920b598f5f10 equations_surjective_image. -/
theorem equations_surjective_image {A : Type a} {B : Type b}
    [L.Structure A] [L.Structure B] (E : EquationalTheory L)
    (f : A →[L] B) (hf : Function.Surjective f) (h : SatisfiesEquations E A) :
    SatisfiesEquations E B :=
  fun n s t hst => identity_surjective_image s t f hf (h n s t hst)

/-- Math Workspace anchor: h-6983920b598f5f10 equations_injective_hom_pullback. -/
theorem equations_injective_hom_pullback {A : Type a} {B : Type b}
    [L.Structure A] [L.Structure B] (E : EquationalTheory L)
    (f : A →[L] B) (hf : Function.Injective f) (h : SatisfiesEquations E B) :
    SatisfiesEquations E A :=
  fun n s t hst => identity_injective_hom_pullback s t f hf (h n s t hst)

/-- Math Workspace anchor: h-6983920b598f5f10 equations_substructure. -/
theorem equations_substructure {A : Type a} [L.Structure A]
    (E : EquationalTheory L) (S : L.Substructure A) (h : SatisfiesEquations E A) :
    SatisfiesEquations E S :=
  equations_injective_hom_pullback E S.subtype.toHom S.subtype.injective h

/-- Math Workspace anchor: h-6983920b598f5f10 equations_isomorphic. -/
theorem equations_isomorphic {A : Type a} {B : Type b}
    [L.Structure A] [L.Structure B] (E : EquationalTheory L) (e : A ≃[L] B) :
    SatisfiesEquations E A ↔ SatisfiesEquations E B :=
  ⟨equations_surjective_image E e.toHom e.surjective,
    equations_surjective_image E e.symm.toHom e.symm.surjective⟩

/-- Math Workspace anchor: h-6983920b598f5f10 equations_coordinate_product. -/
theorem equations_coordinate_product {I : Type i} (A : I → Type a)
    [∀ j,L.Structure (A j)] (E : EquationalTheory L)
    (h : ∀ j, SatisfiesEquations E (A j)) : SatisfiesEquations E (∀ j,A j) :=
  fun n s t hst => identity_coordinate_product A s t (fun j => h j n s t hst)

/-- Math Workspace anchor: h-6983920b598f5f10 equations_subsingleton. -/
theorem equations_subsingleton {A : Type a} [L.Structure A] [Subsingleton A]
    (E : EquationalTheory L) : SatisfiesEquations E A :=
  fun _ s t _ => identity_subsingleton s t

/-- Math Workspace anchor: h-6983920b598f5f10 AlgebraObject. -/
structure AlgebraObject (L : Language.{u,v}) where
  Carrier : Type w
  struc : L.Structure Carrier
  inhabited : Nonempty Carrier

attribute [instance] AlgebraObject.struc

/-- Math Workspace anchor: h-6983920b598f5f10 algebraObjectProduct. -/
noncomputable def algebraObjectProduct {I : Type w}
    (A : I → AlgebraObject.{u,v,w} L) : AlgebraObject.{u,v,w} L where
  Carrier := ∀ j,A j |>.Carrier
  struc := coordinate_structure (L:=L) (fun j => (A j).Carrier)
  inhabited := ⟨fun j => Classical.choice (A j).inhabited⟩

/-- Math Workspace anchor: h-6983920b598f5f10 algebraObjectSubalgebra. -/
def algebraObjectSubalgebra (A : AlgebraObject.{u,v,w} L)
    (S : L.Substructure A.Carrier) (hS : Nonempty S) : AlgebraObject.{u,v,w} L where
  Carrier := S
  struc := inferInstance
  inhabited := hS

/-- Math Workspace anchor: h-6983920b598f5f10 ModelsClass. -/
def ModelsClass (E : EquationalTheory L) : AlgebraObject.{u,v,w} L → Prop :=
  fun A => SatisfiesEquations E A.Carrier

/-- Math Workspace anchor: h-6983920b598f5f10 HSPClosed. -/
structure HSPClosed (C : AlgebraObject.{u,v,w} L → Prop) : Prop where
  H : ∀ (A B : AlgebraObject.{u,v,w} L), C A →
    ∀ f : A.Carrier →[L] B.Carrier, Function.Surjective f → C B
  S : ∀ (A B : AlgebraObject.{u,v,w} L), C B →
    (A.Carrier ↪[L] B.Carrier) → C A
  P : ∀ {I : Type w} (A : I → AlgebraObject.{u,v,w} L),
    (∀ j,C (A j)) → C (algebraObjectProduct A)

/-- Math Workspace anchor: h-6983920b598f5f10 models_class_hsp_closed. -/
theorem models_class_hsp_closed (E : EquationalTheory L) :
    HSPClosed (ModelsClass.{u,v,w} E) where
  H _A _B h f hf := equations_surjective_image E f hf h
  S _A _B h e := equations_injective_hom_pullback E e.toHom e.injective h
  P A h := equations_coordinate_product (fun j => (A j).Carrier) E h

/-- Math Workspace anchor: h-6983920b598f5f10 hsp_closed_under_isomorphisms. -/
theorem hsp_closed_under_isomorphisms {C : AlgebraObject.{u,v,w} L → Prop}
    (h : HSPClosed C) {A B : AlgebraObject.{u,v,w} L} (e : A.Carrier ≃[L] B.Carrier) :
    C A ↔ C B :=
  ⟨fun hA => h.H A B hA e.toHom e.surjective,
    fun hB => h.H B A hB e.symm.toHom e.symm.surjective⟩

/-- Math Workspace anchor: h-6983920b598f5f10 hsp_closed_contains_actual_subalgebra. -/
theorem hsp_closed_contains_actual_subalgebra {C : AlgebraObject.{u,v,w} L → Prop}
    (h : HSPClosed C) {A : AlgebraObject.{u,v,w} L} (hA : C A)
    (S : L.Substructure A.Carrier) (hS : Nonempty S) :
    C (algebraObjectSubalgebra A S hS) :=
  h.S _ A hA S.subtype

/-- Math Workspace anchor: h-6983920b598f5f10 empty_product_subsingleton. -/
theorem empty_product_subsingleton {I : Type i} [IsEmpty I] (A : I → Type a) :
    Subsingleton (∀ j,A j) :=
  ⟨fun _ _ => funext fun j => isEmptyElim j⟩

/-- Math Workspace anchor: h-6983920b598f5f10 hsp_closed_contains_empty_product. -/
theorem hsp_closed_contains_empty_product {C : AlgebraObject.{u,v,w} L → Prop}
    (h : HSPClosed C) (A : PEmpty.{w+1} → AlgebraObject.{u,v,w} L) :
    C (algebraObjectProduct A) :=
  h.P A (fun j => isEmptyElim j)

/-- Math Workspace anchor: h-6983920b598f5f10 empty_product_satisfies_all_equations. -/
theorem empty_product_satisfies_all_equations {I : Type i} [IsEmpty I] (A : I → Type a)
    [∀ j,L.Structure (A j)] (E : EquationalTheory L) : SatisfiesEquations E (∀ j,A j) :=
  equations_coordinate_product A E (fun j => isEmptyElim j)

end MathLibrary.UniversalAlgebra.HSPPreservation
