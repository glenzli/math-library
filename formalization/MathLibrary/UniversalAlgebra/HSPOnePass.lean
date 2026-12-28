import MathLibrary.UniversalAlgebra.BirkhoffHSP
import Mathlib.Logic.Small.Basic

namespace MathLibrary.UniversalAlgebra.HSPOnePass

open FirstOrder HSPPreservation SemanticFreeQuotient BirkhoffHSP
attribute [local instance] coordinate_structure languageQuotientStructure termAlgebraStructure

universe w v
variable {L : Language.{w,v}}

/-- Math Workspace anchor: h-99d6c0dbc4175187 HSPOnce. -/
def HSPOnce (C : AlgebraObject.{w,v,w} L → Prop) (A : AlgebraObject.{w,v,w} L) : Prop :=
  ∃ (J : Type w) (B : J → AlgebraObject.{w,v,w} L),
    (∀ j,C (B j)) ∧
      ∃ S : L.Substructure (algebraObjectProduct B).Carrier, ∃ _hS : Nonempty S,
        ∃ f : S →[L] A.Carrier, Function.Surjective f

/-- Math Workspace anchor: h-99d6c0dbc4175187 one_pass_models. -/
theorem one_pass_models (C : AlgebraObject.{w,v,w} L → Prop)
    (A : AlgebraObject.{w,v,w} L) (h : HSPOnce C A) :
    ModelsClass (classIdentities C) A := by
  obtain ⟨J,B,hB,S,_,f,hf⟩ := h
  have hp := equations_coordinate_product (fun j => (B j).Carrier) (classIdentities C)
    (fun j => class_member_models_own_identities C (hB j))
  exact equations_surjective_image (classIdentities C) f hf
    (equations_substructure _ S hp)

/-- Math Workspace anchor: h-99d6c0dbc4175187 indexedFamilyClass. -/
def indexedFamilyClass {I : Type w} (B : I → AlgebraObject.{w,v,w} L) :
    AlgebraObject.{w,v,w} L → Prop :=
  fun A => A ∈ Set.range B

/-- Math Workspace anchor: h-99d6c0dbc4175187 indexed_family_member. -/
theorem indexed_family_member {I : Type w} (B : I → AlgebraObject.{w,v,w} L) (i : I) :
    indexedFamilyClass B (B i) := ⟨i,rfl⟩

section KernelChoice
variable {I : Type w} (B : I → AlgebraObject.{w,v,w} L) {X : Type w}

/-- Math Workspace anchor: h-99d6c0dbc4175187 indexedEvaluationWitnesses. -/
def indexedEvaluationWitnesses (k : EvaluationKernelIndex (indexedFamilyClass B) X) :
    Set (Σ i : I, X → (B i).Carrier) :=
  {p | k.val = languageHomKernel (termEvaluationHom p.2)}

/-- Math Workspace anchor: h-99d6c0dbc4175187 indexed_evaluation_witnesses_nonempty. -/
theorem indexed_evaluation_witnesses_nonempty
    (k : EvaluationKernelIndex (indexedFamilyClass B) X) :
    Nonempty ↥(indexedEvaluationWitnesses B k) := by
  obtain ⟨A,⟨i,rfl⟩,q,hq⟩ := k.property
  exact ⟨⟨⟨i,q⟩,hq⟩⟩

/-- Math Workspace anchor: h-99d6c0dbc4175187 selectedEvaluation. -/
noncomputable def selectedEvaluation (k : EvaluationKernelIndex (indexedFamilyClass B) X) :
    ↥(indexedEvaluationWitnesses B k) :=
  Classical.choice (indexed_evaluation_witnesses_nonempty B k)

/-- Math Workspace anchor: h-99d6c0dbc4175187 selectedFactorIndex. -/
noncomputable def selectedFactorIndex (k : EvaluationKernelIndex (indexedFamilyClass B) X) : I :=
  (selectedEvaluation B k).val.1

/-- Math Workspace anchor: h-99d6c0dbc4175187 selectedFactorAssignment. -/
noncomputable def selectedFactorAssignment
    (k : EvaluationKernelIndex (indexedFamilyClass B) X) : X → (B (selectedFactorIndex B k)).Carrier :=
  (selectedEvaluation B k).val.2

/-- Math Workspace anchor: h-99d6c0dbc4175187 selected_factor_kernel. -/
theorem selected_factor_kernel (k : EvaluationKernelIndex (indexedFamilyClass B) X) :
    k.val = languageHomKernel (termEvaluationHom (selectedFactorAssignment B k)) :=
  (selectedEvaluation B k).property

/-- Math Workspace anchor: h-99d6c0dbc4175187 selectedKernelHom. -/
noncomputable def selectedKernelHom (k : EvaluationKernelIndex (indexedFamilyClass B) X) :
    Quotient k.val.val →[L] (B (selectedFactorIndex B k)).Carrier :=
  quotientFactorHom k.val (termEvaluationHom (selectedFactorAssignment B k))
    (selected_factor_kernel B k).le

/-- Math Workspace anchor: h-99d6c0dbc4175187 selected_kernel_hom_on_term. -/
theorem selected_kernel_hom_on_term (k : EvaluationKernelIndex (indexedFamilyClass B) X)
    (t : L.Term X) :
    selectedKernelHom B k (Quotient.mk _ t) = t.realize (selectedFactorAssignment B k) := rfl

/-- Math Workspace anchor: h-99d6c0dbc4175187 selected_kernel_hom_injective. -/
theorem selected_kernel_hom_injective (k : EvaluationKernelIndex (indexedFamilyClass B) X) :
    Function.Injective (selectedKernelHom B k) := by
  intro q r h
  obtain ⟨t,rfl⟩ := Quotient.exists_rep q
  obtain ⟨s,rfl⟩ := Quotient.exists_rep r
  apply Quotient.sound
  rw [selected_factor_kernel B k]
  exact h

/-- Math Workspace anchor: h-99d6c0dbc4175187 selectedProductHom. -/
noncomputable def selectedProductHom (X : Type w) :
    SemanticFree (indexedFamilyClass B) X →[L]
      (∀ k : EvaluationKernelIndex (indexedFamilyClass B) X, (B (selectedFactorIndex B k)).Carrier) :=
  familyProductHom (fun k => (selectedKernelHom B k).comp (semanticCoordinateHom _ k))

/-- Math Workspace anchor: h-99d6c0dbc4175187 selected_product_hom_on_term. -/
theorem selected_product_hom_on_term (t : L.Term X) :
    selectedProductHom B X (Quotient.mk _ t) =
      fun k : EvaluationKernelIndex (indexedFamilyClass B) X =>
        t.realize (selectedFactorAssignment B k) := rfl

/-- Math Workspace anchor: h-99d6c0dbc4175187 selected_product_hom_injective. -/
theorem selected_product_hom_injective (X : Type w) :
    Function.Injective (selectedProductHom B X) := by
  intro q r h
  apply semantic_diagonal_injective (indexedFamilyClass B) X
  funext k
  apply selected_kernel_hom_injective B k
  exact congrFun h k

/-- Math Workspace anchor: h-99d6c0dbc4175187 selectedProductEmbedding. -/
noncomputable def selectedProductEmbedding (hL : L.IsAlgebraic) (X : Type w) :
    SemanticFree (indexedFamilyClass B) X ↪[L]
      (∀ k : EvaluationKernelIndex (indexedFamilyClass B) X, (B (selectedFactorIndex B k)).Carrier) where
  toFun := selectedProductHom B X
  inj' := selected_product_hom_injective B X
  map_fun' := (selectedProductHom B X).map_fun'
  map_rel' := fun r _ => (hL _).elim r

end KernelChoice

/-- Math Workspace anchor: h-99d6c0dbc4175187 indexed_family_models_one_pass. -/
theorem indexed_family_models_one_pass (hL : L.IsAlgebraic) {I : Type w}
    (B : I → AlgebraObject.{w,v,w} L) (A : AlgebraObject.{w,v,w} L)
    (hA : ModelsClass (classIdentities (indexedFamilyClass B)) A) :
    HSPOnce (indexedFamilyClass B) A := by
  let C := indexedFamilyClass B
  let J := EvaluationKernelIndex C A.Carrier
  let D : J → AlgebraObject.{w,v,w} L := fun k => B (selectedFactorIndex B k)
  let e := selectedProductEmbedding B hL A.Carrier
  let f := semanticExtensionHom C A hA id
  let S := e.toHom.range
  letI : Nonempty A.Carrier := A.inhabited
  letI : Nonempty (SemanticFree C A.Carrier) := semantic_free_nonempty C
  have hS : Nonempty S := ⟨⟨e (Classical.choice inferInstance),
    e.toHom.mem_range_self _⟩⟩
  have hf : Function.Surjective f :=
    semantic_extension_surjective_of_generators_surjective C A hA id Function.surjective_id
  refine ⟨J,D,fun k => indexed_family_member B (selectedFactorIndex B k),S,hS,
    f.comp e.equivRange.symm.toHom,?_⟩
  exact hf.comp e.equivRange.symm.surjective

/-- Math Workspace anchor: h-99d6c0dbc4175187 indexed_family_models_iff_one_pass. -/
theorem indexed_family_models_iff_one_pass (hL : L.IsAlgebraic) {I : Type w}
    (B : I → AlgebraObject.{w,v,w} L) (A : AlgebraObject.{w,v,w} L) :
    ModelsClass (classIdentities (indexedFamilyClass B)) A ↔
      HSPOnce (indexedFamilyClass B) A :=
  ⟨indexed_family_models_one_pass hL B A,one_pass_models _ A⟩

/-- Math Workspace anchor: h-99d6c0dbc4175187 smallSetFamily. -/
noncomputable def smallSetFamily (K : Set (AlgebraObject.{w,v,w} L)) [Small.{w} ↥K] :
    Shrink ↥K → AlgebraObject.{w,v,w} L :=
  fun i => ((equivShrink ↥K).symm i).val

/-- Math Workspace anchor: h-99d6c0dbc4175187 small_set_family_class. -/
theorem small_set_family_class (K : Set (AlgebraObject.{w,v,w} L)) [Small.{w} ↥K] :
    indexedFamilyClass (smallSetFamily K) = K := by
  funext A
  apply propext
  change (∃ i, smallSetFamily K i = A) ↔ A ∈ K
  constructor
  · rintro ⟨i,rfl⟩
    exact ((equivShrink ↥K).symm i).property
  · intro h
    exact ⟨equivShrink ↥K ⟨A,h⟩,by simp [smallSetFamily]⟩

/-- Math Workspace anchor: h-99d6c0dbc4175187 small_set_models_eq_one_pass. -/
theorem small_set_models_eq_one_pass (hL : L.IsAlgebraic)
    (K : Set (AlgebraObject.{w,v,w} L)) [Small.{w} ↥K] :
    ModelsClass (classIdentities K) = HSPOnce K := by
  funext A
  apply propext
  rw [← small_set_family_class K]
  exact indexed_family_models_iff_one_pass hL (smallSetFamily K) A

/-- Math Workspace anchor: h-99d6c0dbc4175187 small_set_hsp_closure_eq_one_pass. -/
theorem small_set_hsp_closure_eq_one_pass (hL : L.IsAlgebraic)
    (K : Set (AlgebraObject.{w,v,w} L)) [Small.{w} ↥K] :
    HSPClosure K = HSPOnce K := by
  rw [← class_models_eq_hsp_closure hL,small_set_models_eq_one_pass hL]

/-- Math Workspace anchor: h-99d6c0dbc4175187 empty_family_one_pass_iff_singleton. -/
theorem empty_family_one_pass_iff_singleton (hL : L.IsAlgebraic)
    {I : Type w} [IsEmpty I] (B : I → AlgebraObject.{w,v,w} L)
    (A : AlgebraObject.{w,v,w} L) :
    HSPOnce (indexedFamilyClass B) A ↔ Subsingleton A.Carrier := by
  rw [← indexed_family_models_iff_one_pass hL B]
  have he : indexedFamilyClass B = emptyAlgebraClass := by
    funext A
    exact propext ⟨fun h => by obtain ⟨i,_⟩ := h; exact isEmptyElim i,False.elim⟩
  rw [he]
  exact empty_class_models_iff_subsingleton A

end MathLibrary.UniversalAlgebra.HSPOnePass
