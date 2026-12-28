import MathLibrary.UniversalAlgebra.SemanticFreeQuotient

namespace MathLibrary.UniversalAlgebra.BirkhoffHSP

open FirstOrder HSPPreservation SemanticFreeQuotient
attribute [local instance] coordinate_structure languageQuotientStructure

universe w v

variable {L : Language.{w,v}}

/-- Math Workspace anchor: h-34441ca0836e7f22 HSPClosure. -/
def HSPClosure (C : (AlgebraObject.{w,v,w} L) → Prop) : (AlgebraObject.{w,v,w} L) → Prop :=
  fun A => ∀ W : (AlgebraObject.{w,v,w} L) → Prop, HSPClosed W → (∀ B, C B → W B) → W A

/-- Math Workspace anchor: h-34441ca0836e7f22 IsEquationalClass. -/
def IsEquationalClass (C : (AlgebraObject.{w,v,w} L) → Prop) : Prop :=
  ∃ E : EquationalTheory L, C = ModelsClass.{w,v,w} E

/-- Math Workspace anchor: h-34441ca0836e7f22 hsp_closed_iff_concrete_subalgebras. -/
theorem hsp_closed_iff_concrete_subalgebras (C : (AlgebraObject.{w,v,w} L) → Prop) :
    HSPClosed C ↔
      (∀ (A B : (AlgebraObject.{w,v,w} L)), C A →
        ∀ f : A.Carrier →[L] B.Carrier, Function.Surjective f → C B) ∧
      (∀ (A : (AlgebraObject.{w,v,w} L)), C A → ∀ (S : L.Substructure A.Carrier) (hS : Nonempty S),
        C (algebraObjectSubalgebra A S hS)) ∧
      (∀ {I : Type w} (A : I → (AlgebraObject.{w,v,w} L)), (∀ j,C (A j)) → C (algebraObjectProduct A)) := by
  constructor
  · intro h
    exact ⟨h.H,fun _ hA S hS => hsp_closed_contains_actual_subalgebra h hA S hS,h.P⟩
  · rintro ⟨hH,hS,hP⟩
    refine ⟨hH,?_,hP⟩
    intro A B hB e
    let S := e.toHom.range
    let a : A.Carrier := Classical.choice A.inhabited
    have hn : Nonempty S := ⟨⟨e a,e.toHom.mem_range_self a⟩⟩
    let d : A.Carrier ≃[L] (algebraObjectSubalgebra B S hn).Carrier := e.equivRange
    exact hH _ A (hS B hB S hn) d.symm.toHom d.symm.surjective

/-- Math Workspace anchor: h-34441ca0836e7f22 hsp_closure_contains. -/
theorem hsp_closure_contains (C : (AlgebraObject.{w,v,w} L) → Prop) {A : (AlgebraObject.{w,v,w} L)} (hA : C A) :
    HSPClosure C A := by
  intro W hW hCW
  exact hCW A hA

/-- Math Workspace anchor: h-34441ca0836e7f22 class_subset_models_of_identities. -/
theorem class_subset_models_of_identities (C : (AlgebraObject.{w,v,w} L) → Prop) (A : (AlgebraObject.{w,v,w} L)) (hA : C A) :
    ModelsClass (classIdentities C) A :=
  class_member_models_own_identities C hA

/-- Math Workspace anchor: h-34441ca0836e7f22 semantic_factor_in_hsp_superset. -/
theorem semantic_factor_in_hsp_superset (hL : L.IsAlgebraic) {C W : (AlgebraObject.{w,v,w} L) → Prop}
    (hW : HSPClosed W) (hCW : ∀ B, C B → W B)
    {X : Type w} [Nonempty X] (k : EvaluationKernelIndex C X) :
    W (semanticFactorObject C k) := by
  obtain ⟨B,hB,S,hS,⟨e⟩⟩ := evaluation_kernel_factor_is_subalgebra C hL k.val k.property
  have hsub := hsp_closed_contains_actual_subalgebra hW (hCW B hB) S hS
  exact (hsp_closed_under_isomorphisms hW e).2 hsub

/-- Math Workspace anchor: h-34441ca0836e7f22 semantic_free_in_hsp_superset. -/
theorem semantic_free_in_hsp_superset (hL : L.IsAlgebraic) {C W : (AlgebraObject.{w,v,w} L) → Prop}
    (hW : HSPClosed W) (hCW : ∀ B, C B → W B)
    (X : Type w) [Nonempty X] : W (semanticFreeObject C X) := by
  let A := fun k : EvaluationKernelIndex C X => semanticFactorObject C k
  have hp : W (algebraObjectProduct A) :=
    hW.P A (semantic_factor_in_hsp_superset hL hW hCW)
  exact hW.S _ _ hp (semanticDiagonalEmbedding C hL X)

/-- Math Workspace anchor: h-34441ca0836e7f22 class_models_minimal_hsp_superset. -/
theorem class_models_minimal_hsp_superset (hL : L.IsAlgebraic) {C W : (AlgebraObject.{w,v,w} L) → Prop}
    (hW : HSPClosed W) (hCW : ∀ B, C B → W B)
    (A : (AlgebraObject.{w,v,w} L)) (hA : ModelsClass (classIdentities C) A) : W A := by
  letI : Nonempty A.Carrier := A.inhabited
  have hF := semantic_free_in_hsp_superset hL hW hCW A.Carrier
  exact hW.H (semanticFreeObject C A.Carrier) A hF (semanticExtensionHom C A hA id)
    (semantic_extension_surjective_of_generators_surjective C A hA id Function.surjective_id)

/-- Math Workspace anchor: h-34441ca0836e7f22 class_models_eq_hsp_closure. -/
theorem class_models_eq_hsp_closure (hL : L.IsAlgebraic) (C : (AlgebraObject.{w,v,w} L) → Prop) :
    ModelsClass (classIdentities C) = HSPClosure C := by
  funext A
  apply propext
  constructor
  · intro hA W hW hCW
    exact class_models_minimal_hsp_superset hL hW hCW A hA
  · intro hA
    exact hA (ModelsClass (classIdentities C)) (models_class_hsp_closed _)
      (class_subset_models_of_identities C)

/-- Math Workspace anchor: h-34441ca0836e7f22 hsp_closure_hsp_closed. -/
theorem hsp_closure_hsp_closed (hL : L.IsAlgebraic) (C : (AlgebraObject.{w,v,w} L) → Prop) :
    HSPClosed (HSPClosure C) := by
  rw [← class_models_eq_hsp_closure hL C]
  exact models_class_hsp_closed _

/-- Math Workspace anchor: h-34441ca0836e7f22 hsp_closure_least. -/
theorem hsp_closure_least (hL : L.IsAlgebraic) (C : (AlgebraObject.{w,v,w} L) → Prop) :
    (∀ A, C A → HSPClosure C A) ∧ HSPClosed (HSPClosure C) ∧
      (∀ W : (AlgebraObject.{w,v,w} L) → Prop, HSPClosed W → (∀ B, C B → W B) →
        ∀ A, HSPClosure C A → W A) :=
  ⟨fun _ h => hsp_closure_contains C h,hsp_closure_hsp_closed hL C,
    fun W hW hCW _ hA => hA W hW hCW⟩

/-- Math Workspace anchor: h-34441ca0836e7f22 hsp_closed_class_eq_models. -/
theorem hsp_closed_class_eq_models (hL : L.IsAlgebraic) {C : (AlgebraObject.{w,v,w} L) → Prop}
    (h : HSPClosed C) : C = ModelsClass (classIdentities C) := by
  funext A
  exact propext ⟨class_subset_models_of_identities C A,
    class_models_minimal_hsp_superset hL h (fun _ hB => hB) A⟩

/-- Math Workspace anchor: h-34441ca0836e7f22 equational_class_iff_hsp_closed. -/
theorem equational_class_iff_hsp_closed (hL : L.IsAlgebraic) (C : (AlgebraObject.{w,v,w} L) → Prop) :
    IsEquationalClass C ↔ HSPClosed C := by
  constructor
  · rintro ⟨E,rfl⟩
    exact models_class_hsp_closed E
  · intro h
    exact ⟨classIdentities C,hsp_closed_class_eq_models hL h⟩

/-- Math Workspace anchor: h-34441ca0836e7f22 emptyAlgebraClass. -/
def emptyAlgebraClass : (AlgebraObject.{w,v,w} L) → Prop := fun _ => False

/-- Math Workspace anchor: h-34441ca0836e7f22 empty_class_all_identities. -/
theorem empty_class_all_identities :
    classIdentities (emptyAlgebraClass (L:=L)) = fun _ => Set.univ := by
  funext n
  ext st
  exact ⟨fun _ => trivial,fun _ _ h => False.elim h⟩

/-- Math Workspace anchor: h-34441ca0836e7f22 empty_class_models_iff_subsingleton. -/
theorem empty_class_models_iff_subsingleton (A : (AlgebraObject.{w,v,w} L)) :
    ModelsClass (classIdentities (emptyAlgebraClass (L:=L))) A ↔ Subsingleton A.Carrier := by
  constructor
  · intro h
    constructor
    intro x y
    have he : (Language.Term.var (L:=L) (0:Fin 2),Language.Term.var (1:Fin 2)) ∈
        classIdentities (emptyAlgebraClass (L:=L)) 2 := by
      rw [empty_class_all_identities]
      trivial
    exact h _ _ _ he ![x,y]
  · intro h
    letI := h
    exact equations_subsingleton _

/-- Math Workspace anchor: h-34441ca0836e7f22 emptyProductObject. -/
noncomputable def emptyProductObject : (AlgebraObject.{w,v,w} L) :=
  algebraObjectProduct (fun i : PEmpty.{w+1} => isEmptyElim i)

/-- Math Workspace anchor: h-34441ca0836e7f22 empty_product_object_subsingleton. -/
theorem empty_product_object_subsingleton :
    Subsingleton (emptyProductObject (L:=L)).Carrier :=
  empty_product_subsingleton (fun i : PEmpty.{w+1} => (isEmptyElim i : (AlgebraObject.{w,v,w} L)).Carrier)

/-- Math Workspace anchor: h-34441ca0836e7f22 empty_product_object_in_every_hsp_closed_class. -/
theorem empty_product_object_in_every_hsp_closed_class {C : (AlgebraObject.{w,v,w} L) → Prop}
    (h : HSPClosed C) : C (emptyProductObject (L:=L)) :=
  hsp_closed_contains_empty_product h _

/-- Math Workspace anchor: h-34441ca0836e7f22 singletonEmptyProductEquiv. -/
noncomputable def singletonEmptyProductEquiv (hL : L.IsAlgebraic) (A : (AlgebraObject.{w,v,w} L))
    (hA : Subsingleton A.Carrier) : A.Carrier ≃[L] (emptyProductObject (L:=L)).Carrier := by
  let B := emptyProductObject (L:=L)
  letI : Subsingleton B.Carrier := empty_product_object_subsingleton
  let f : A.Carrier →[L] B.Carrier := {
    toFun := fun _ => Classical.choice B.inhabited
    map_fun' := fun _ _ => Subsingleton.elim _ _
    map_rel' := fun r _ _ => (hL _).elim r }
  exact algebraHomEquivOfBijective hL f
    ⟨fun _ _ _ => hA.elim _ _,fun b => ⟨Classical.choice A.inhabited,Subsingleton.elim _ _⟩⟩

/-- Math Workspace anchor: h-34441ca0836e7f22 empty_hsp_closure_iff_singleton. -/
theorem empty_hsp_closure_iff_singleton (hL : L.IsAlgebraic) (A : (AlgebraObject.{w,v,w} L)) :
    HSPClosure (emptyAlgebraClass (L:=L)) A ↔ Subsingleton A.Carrier := by
  rw [← class_models_eq_hsp_closure hL]
  exact empty_class_models_iff_subsingleton A

end MathLibrary.UniversalAlgebra.BirkhoffHSP
