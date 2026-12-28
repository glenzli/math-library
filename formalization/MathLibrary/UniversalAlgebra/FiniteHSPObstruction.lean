import MathLibrary.UniversalAlgebra.EmptySignatureCongruence
import MathLibrary.UniversalAlgebra.BirkhoffHSP
import Mathlib.Data.Fintype.Pi

namespace MathLibrary.UniversalAlgebra.FiniteHSPObstruction
open FirstOrder HSPPreservation SemanticFreeQuotient BirkhoffHSP EmptySignatureCongruence
universe w v u
attribute [local instance] Language.emptyStructure

variable {L : Language.{w,v}}

/-- Math Workspace anchor: h-9b8cde972d9debde FiniteHSPClosed. -/
structure FiniteHSPClosed (C : AlgebraObject.{w,v,w} L → Prop) : Prop where
  H : ∀ (A B : AlgebraObject.{w,v,w} L), C A →
    ∀ f : A.Carrier →[L] B.Carrier, Function.Surjective f → C B
  S : ∀ (A B : AlgebraObject.{w,v,w} L), C B →
    (A.Carrier ↪[L] B.Carrier) → C A
  P : ∀ {I : Type w} [Finite I] (A : I → AlgebraObject.{w,v,w} L),
    (∀ j,C (A j)) → C (algebraObjectProduct A)

/-- Math Workspace anchor: h-9b8cde972d9debde FiniteHSPClosure. -/
def FiniteHSPClosure (C : AlgebraObject.{w,v,w} L → Prop) :
    AlgebraObject.{w,v,w} L → Prop :=
  fun A => ∀ W : AlgebraObject.{w,v,w} L → Prop,
    FiniteHSPClosed W → (∀ B, C B → W B) → W A

/-- Math Workspace anchor: h-9b8cde972d9debde finite_hsp_closure_contains. -/
theorem finite_hsp_closure_contains {C : AlgebraObject.{w,v,w} L → Prop}
    {A : AlgebraObject.{w,v,w} L} (hA : C A) : FiniteHSPClosure C A :=
  fun _ _ hW => hW A hA

/-- Math Workspace anchor: h-9b8cde972d9debde finite_hsp_closure_closed. -/
theorem finite_hsp_closure_closed (C : AlgebraObject.{w,v,w} L → Prop) :
    FiniteHSPClosed (FiniteHSPClosure C) where
  H A B h f hf := fun W hW hCW => hW.H A B (h W hW hCW) f hf
  S A B h e := fun W hW hCW => hW.S A B (h W hW hCW) e
  P A h := fun W hW hCW => hW.P A (fun j => h j W hW hCW)

/-- Math Workspace anchor: h-9b8cde972d9debde hsp_closed_implies_finite_hsp_closed. -/
theorem hsp_closed_implies_finite_hsp_closed {C : AlgebraObject.{w,v,w} L → Prop}
    (h : HSPClosed C) : FiniteHSPClosed C where
  H := h.H
  S := h.S
  P A hA := h.P A hA

/-- Math Workspace anchor: h-9b8cde972d9debde finite_hsp_closure_le_hsp_closure. -/
theorem finite_hsp_closure_le_hsp_closure (C : AlgebraObject.{w,v,w} L → Prop)
    (A : AlgebraObject.{w,v,w} L) (hA : FiniteHSPClosure C A) : HSPClosure C A :=
  fun W hW hCW => hA W (hsp_closed_implies_finite_hsp_closed hW) hCW

/-- Math Workspace anchor: h-9b8cde972d9debde finite_algebra_class_finite_hsp_closed. -/
theorem finite_algebra_class_finite_hsp_closed :
    FiniteHSPClosed (L:=L) (fun A => Finite A.Carrier) where
  H A B h f hf := by
    letI : Finite A.Carrier := h
    exact Finite.of_surjective f hf
  S A B h e := by
    letI : Finite B.Carrier := h
    exact Finite.of_injective e e.injective
  P {I} hI A hA := by
    letI : ∀ j, Finite ((A j).Carrier) := hA
    change Finite (∀ j,(A j).Carrier)
    infer_instance

/-- Math Workspace anchor: h-9b8cde972d9debde finite_hsp_of_finite_generating_class. -/
theorem finite_hsp_of_finite_generating_class (C : AlgebraObject.{w,v,w} L → Prop)
    (hC : ∀ B, C B → Finite B.Carrier) (A : AlgebraObject.{w,v,w} L)
    (hA : FiniteHSPClosure C A) : Finite A.Carrier :=
  hA (fun B => Finite B.Carrier) finite_algebra_class_finite_hsp_closed hC

/-- Math Workspace anchor: h-9b8cde972d9debde emptyAlgebra. -/
def emptyAlgebra (A : Type) [Nonempty A] : AlgebraObject.{0,0,0} Language.empty where
  Carrier := A
  struc := Language.emptyStructure
  inhabited := inferInstance

/-- Math Workspace anchor: h-9b8cde972d9debde twoPointClass. -/
def twoPointClass : AlgebraObject.{0,0,0} Language.empty → Prop :=
  fun A => A = emptyAlgebra Bool

/-- Math Workspace anchor: h-9b8cde972d9debde two_point_finite_hsp_is_finite. -/
theorem two_point_finite_hsp_is_finite (A : AlgebraObject.{0,0,0} Language.empty)
    (hA : FiniteHSPClosure twoPointClass A) : Finite A.Carrier := by
  refine finite_hsp_of_finite_generating_class _ ?_ A hA
  intro B hB
  change B = emptyAlgebra Bool at hB
  subst B
  exact inferInstanceAs (Finite Bool)

/-- Math Workspace anchor: h-9b8cde972d9debde two_point_class_identities_eq. -/
theorem two_point_class_identities_eq :
    classIdentities twoPointClass = twoPointEquationalTheory := by
  funext n
  ext p
  simp only [classIdentities,twoPointEquationalTheory,Set.mem_setOf_eq]
  constructor
  · intro h
    exact h (emptyAlgebra Bool) rfl
  · intro h A hA
    change A = emptyAlgebra Bool at hA
    subst A
    exact h

/-- Math Workspace anchor: h-9b8cde972d9debde every_nonempty_empty_structure_models_the_class_identities. -/
theorem every_nonempty_empty_structure_models_the_class_identities
    (A : AlgebraObject.{0,0,0} Language.empty) :
    ModelsClass (classIdentities twoPointClass) A := by
  rw [two_point_class_identities_eq]
  unfold ModelsClass
  intro n s t h q
  rw [(two_point_theory_only_tautologies n s t).1 h]

/-- Math Workspace anchor: h-9b8cde972d9debde singletonSequence. -/
def singletonSequence (n : ℕ) : ℕ → Bool := fun m => decide (n=m)

/-- Math Workspace anchor: h-9b8cde972d9debde singleton_sequence_at_self. -/
theorem singleton_sequence_at_self (n : ℕ) : singletonSequence n n = true := by
  simp [singletonSequence]

/-- Math Workspace anchor: h-9b8cde972d9debde singleton_sequence_at_other. -/
theorem singleton_sequence_at_other {n m : ℕ} (h : n ≠ m) :
    singletonSequence n m = false := by
  simp [singletonSequence,h]

/-- Math Workspace anchor: h-9b8cde972d9debde singleton_sequence_injective. -/
theorem singleton_sequence_injective : Function.Injective singletonSequence := by
  intro n m h
  by_contra hn
  have he := congrFun h n
  rw [singleton_sequence_at_self,singleton_sequence_at_other (Ne.symm hn)] at he
  cases he

/-- Math Workspace anchor: h-9b8cde972d9debde naturalEmptyEmbedding. -/
def naturalEmptyEmbedding : ℕ ↪[Language.empty] (ℕ → Bool) where
  toFun := singletonSequence
  inj' := singleton_sequence_injective

/-- Math Workspace anchor: h-9b8cde972d9debde natural_empty_embedding_apply. -/
theorem natural_empty_embedding_apply (n m : ℕ) :
    naturalEmptyEmbedding n m = decide (n=m) := rfl

/-- Math Workspace anchor: h-9b8cde972d9debde natural_empty_embedding_range_nonempty. -/
theorem natural_empty_embedding_range_nonempty :
    Nonempty naturalEmptyEmbedding.toHom.range :=
  ⟨⟨naturalEmptyEmbedding 0,naturalEmptyEmbedding.toHom.mem_range_self 0⟩⟩

/-- Math Workspace anchor: h-9b8cde972d9debde naturalEmptyRangeEquiv. -/
noncomputable def naturalEmptyRangeEquiv :
    @Language.Equiv Language.empty ℕ naturalEmptyEmbedding.toHom.range Language.emptyStructure
      naturalEmptyEmbedding.toHom.range.inducedStructure :=
  naturalEmptyEmbedding.equivRange

/-- Math Workspace anchor: h-9b8cde972d9debde countableTwoPointEmbedding. -/
def countableTwoPointEmbedding {X D : Type*} (eX : X ≃ ℕ) (eD : D ≃ Bool) :
    X ↪[Language.empty] (ℕ → D) where
  toFun := fun x m => eD.symm (singletonSequence (eX x) m)
  inj' := by
    intro x y h
    apply eX.injective
    apply singleton_sequence_injective
    funext m
    exact eD.symm.injective (congrFun h m)

/-- Math Workspace anchor: h-9b8cde972d9debde countable_two_point_embedding_apply. -/
theorem countable_two_point_embedding_apply {X D : Type*} (eX : X ≃ ℕ) (eD : D ≃ Bool)
    (x : X) (m : ℕ) :
    countableTwoPointEmbedding eX eD x m = eD.symm (decide (eX x=m)) := rfl

/-- Math Workspace anchor: h-9b8cde972d9debde countable_empty_algebra_not_in_finite_hsp. -/
theorem countable_empty_algebra_not_in_finite_hsp :
    ¬ FiniteHSPClosure twoPointClass (emptyAlgebra ℕ) := by
  intro h
  letI : Finite ℕ := two_point_finite_hsp_is_finite _ h
  exact not_finite ℕ

/-- Math Workspace anchor: h-9b8cde972d9debde countable_empty_algebra_in_full_hsp. -/
theorem countable_empty_algebra_in_full_hsp :
    HSPClosure twoPointClass (emptyAlgebra ℕ) := by
  intro W hW hCW
  let B := fun _ : ℕ => emptyAlgebra Bool
  have hP := hW.P B (fun _ => hCW _ rfl)
  letI : Language.empty.Structure (algebraObjectProduct B).Carrier := (algebraObjectProduct B).struc
  letI : Language.empty.Structure (emptyAlgebra ℕ).Carrier := (emptyAlgebra ℕ).struc
  let e : (emptyAlgebra ℕ).Carrier ↪[Language.empty] (algebraObjectProduct B).Carrier :=
    { toFun := singletonSequence, inj' := singleton_sequence_injective }
  exact hW.S _ _ hP e

/-- Math Workspace anchor: h-9b8cde972d9debde finite_hsp_strictly_smaller_than_full_hsp. -/
theorem finite_hsp_strictly_smaller_than_full_hsp :
    ∃ A : AlgebraObject.{0,0,0} Language.empty,
      HSPClosure twoPointClass A ∧ ¬ FiniteHSPClosure twoPointClass A :=
  ⟨emptyAlgebra ℕ,countable_empty_algebra_in_full_hsp,countable_empty_algebra_not_in_finite_hsp⟩

end MathLibrary.UniversalAlgebra.FiniteHSPObstruction
