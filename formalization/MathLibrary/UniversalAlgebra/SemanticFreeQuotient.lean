import MathLibrary.UniversalAlgebra.HSPPreservation
import MathLibrary.UniversalAlgebra.SubdirectIrreducible

namespace MathLibrary.UniversalAlgebra.SemanticFreeQuotient

open FirstOrder HSPPreservation
attribute [local instance] coordinate_structure languageQuotientStructure

universe u v a b x w

section General
variable {L : Language.{u,v}}

/-- Math Workspace anchor: h-3933f0ac7c67ad53 termAlgebraStructure. -/
@[reducible] def termAlgebraStructure (X : Type x) : L.Structure (L.Term X) where
  funMap f ts := Language.Term.func f ts
  RelMap _ _ := False

attribute [local instance] termAlgebraStructure

/-- Math Workspace anchor: h-3933f0ac7c67ad53 termEvaluationHom. -/
def termEvaluationHom {X : Type x} {A : Type a} [L.Structure A] (q : X → A) :
    L.Term X →[L] A where
  toFun := fun t => t.realize q
  map_fun' := fun _ _ => rfl
  map_rel' := fun _ _ h => False.elim h

/-- Math Workspace anchor: h-3933f0ac7c67ad53 term_evaluation_generator. -/
theorem term_evaluation_generator {X : Type x} {A : Type a} [L.Structure A]
    (q : X → A) (j : X) : termEvaluationHom q (Language.Term.var (L:=L) j) = q j := rfl

/-- Math Workspace anchor: h-3933f0ac7c67ad53 term_hom_eq_of_generators. -/
theorem term_hom_eq_of_generators {X : Type x} {A : Type a} [L.Structure A]
    (f g : L.Term X →[L] A)
    (h : ∀ j, f (Language.Term.var j) = g (Language.Term.var j)) : f=g := by
  ext t
  induction t with
  | var j => exact h j
  | func s ts ih =>
    change f.toFun (Language.Structure.funMap s ts) = g.toFun (Language.Structure.funMap s ts)
    rw [f.map_fun',g.map_fun']
    exact congrArg (Language.Structure.funMap s) (funext ih)

local notation "ConL" A => AlgebraCongruence (interpretedFinitaryOperations L A)

/-- Math Workspace anchor: h-3933f0ac7c67ad53 quotientFactorHom. -/
noncomputable def quotientFactorHom {A : Type a} {B : Type b} [L.Structure A] [L.Structure B]
    (r : ConL A) (f : A →[L] B) (h : r ≤ languageHomKernel f) :
    Quotient r.val →[L] B where
  toFun := Quotient.lift (fun a => f a) (fun x y hxy => (AlgebraCongruence.le_iff _).1 h x y hxy)
  map_fun' := by
    intro n g qs
    let xs := fun i => (qs i).out
    have he : qs = fun i => Quotient.mk r.val (xs i) :=
      funext fun i => (Quotient.out_eq (qs i)).symm
    rw [he,language_quotient_funMap_mk r.property]
    exact f.map_fun' g xs
  map_rel' := fun _ _ h => False.elim h

/-- Math Workspace anchor: h-3933f0ac7c67ad53 quotient_factor_hom_apply. -/
theorem quotient_factor_hom_apply {A : Type a} {B : Type b} [L.Structure A] [L.Structure B]
    (r : ConL A) (f : A →[L] B) (h : r ≤ languageHomKernel f) (z : A) :
    quotientFactorHom r f h (Quotient.mk r.val z) = f z := rfl

/-- Math Workspace anchor: h-3933f0ac7c67ad53 evaluationRangeHom. -/
def evaluationRangeHom {A : Type a} {B : Type b} [L.Structure A] [L.Structure B]
    (f : A →[L] B) : A →[L] f.range :=
  Language.Hom.codRestrict f.range f f.mem_range_self

/-- Math Workspace anchor: h-3933f0ac7c67ad53 evaluation_range_kernel. -/
theorem evaluation_range_kernel {A : Type a} {B : Type b} [L.Structure A] [L.Structure B]
    (f : A →[L] B) : languageHomKernel f = languageHomKernel (evaluationRangeHom f) := by
  apply Subtype.ext
  ext x y
  change f x = f y ↔ evaluationRangeHom f x = evaluationRangeHom f y
  exact ⟨fun h => Subtype.ext h,fun h => congrArg Subtype.val h⟩

/-- Math Workspace anchor: h-3933f0ac7c67ad53 kernelRangeHom. -/
noncomputable def kernelRangeHom {A : Type a} {B : Type b} [L.Structure A] [L.Structure B]
    (f : A →[L] B) : Quotient (languageHomKernel f).val →[L] f.range :=
  quotientFactorHom (languageHomKernel f) (evaluationRangeHom f)
    (evaluation_range_kernel f).le

/-- Math Workspace anchor: h-3933f0ac7c67ad53 kernel_range_hom_bijective. -/
theorem kernel_range_hom_bijective {A : Type a} {B : Type b} [L.Structure A] [L.Structure B]
    (f : A →[L] B) : Function.Bijective (kernelRangeHom f) := by
  constructor
  · intro q r hr
    obtain ⟨x,rfl⟩ := Quotient.exists_rep q
    obtain ⟨y,rfl⟩ := Quotient.exists_rep r
    exact Quotient.sound (congrArg Subtype.val hr)
  · intro z
    obtain ⟨x,hx⟩ := z.property
    exact ⟨Quotient.mk _ x,Subtype.ext hx⟩

/-- Math Workspace anchor: h-3933f0ac7c67ad53 kernelRangeEquiv. -/
noncomputable def kernelRangeEquiv {A : Type a} {B : Type b} [L.Structure A] [L.Structure B]
    (hL : L.IsAlgebraic) (f : A →[L] B) :
    Quotient (languageHomKernel f).val ≃[L] f.range :=
  algebraHomEquivOfBijective hL (kernelRangeHom f) (kernel_range_hom_bijective f)

end General

attribute [local instance] termAlgebraStructure

section Semantic
variable {L : Language.{w,v}} (C : AlgebraObject.{w,v,w} L → Prop)

/-- Math Workspace anchor: h-3933f0ac7c67ad53 classIdentities. -/
def classIdentities : EquationalTheory L :=
  fun _n => {st | ∀ A : AlgebraObject.{w,v,w} L, C A → IdentityHolds st.1 st.2 A.Carrier}

/-- Math Workspace anchor: h-3933f0ac7c67ad53 class_member_models_own_identities. -/
theorem class_member_models_own_identities {A : AlgebraObject.{w,v,w} L} (hA : C A) :
    ModelsClass (classIdentities C) A :=
  fun _ _ _ h => h A hA

/-- Math Workspace anchor: h-3933f0ac7c67ad53 common_identity_transfers. -/
theorem common_identity_transfers {X : Type w} {s t : L.Term X}
    (A : AlgebraObject.{w,v,w} L) (hA : ModelsClass (classIdentities C) A)
    (h : ∀ B : AlgebraObject.{w,v,w} L, C B → IdentityHolds s t B.Carrier) :
    IdentityHolds s t A.Carrier := by
  classical
  let F := s.varFinset ∪ t.varFinset
  let e : ↥F ≃ Fin (Fintype.card ↥F) := Fintype.equivFin ↥F
  let fs : s.varFinset → Fin (Fintype.card ↥F) := fun i => e ⟨i,Finset.mem_union_left _ i.property⟩
  let ft : t.varFinset → Fin (Fintype.card ↥F) := fun i => e ⟨i,Finset.mem_union_right _ i.property⟩
  let s' := s.restrictVar fs
  let t' := t.restrictVar ft
  have hst : (s',t') ∈ classIdentities C (Fintype.card ↥F) := by
    intro B hB q
    let r : X → B.Carrier := fun i =>
      if hi : i ∈ F then q (e ⟨i,hi⟩) else Classical.choice B.inhabited
    have hs : s'.realize q = s.realize r :=
      Language.Term.realize_restrictVar r (by
        intro i
        have hi : (i:X) ∈ F := Finset.mem_union_left _ i.property
        simp [r,fs,hi])
    have ht : t'.realize q = t.realize r :=
      Language.Term.realize_restrictVar r (by
        intro i
        have hi : (i:X) ∈ F := Finset.mem_union_right _ i.property
        simp [r,ft,hi])
    exact hs.trans ((h B hB r).trans ht.symm)
  intro q
  let r : Fin (Fintype.card ↥F) → A.Carrier := fun i => q (e.symm i)
  have hs : s'.realize r = s.realize q :=
    Language.Term.realize_restrictVar q (by intro i; simp [r,fs])
  have ht : t'.realize r = t.realize q :=
    Language.Term.realize_restrictVar q (by intro i; simp [r,ft])
  exact hs.symm.trans ((hA _ s' t' hst r).trans ht)

local notation "TermCon" X => AlgebraCongruence (interpretedFinitaryOperations L (L.Term X))

/-- Math Workspace anchor: h-3933f0ac7c67ad53 evaluationKernels. -/
def evaluationKernels (X : Type w) : Set (TermCon X) :=
  {k | ∃ B : AlgebraObject.{w,v,w} L, C B ∧
    ∃ q : X → B.Carrier, k = languageHomKernel (termEvaluationHom q)}

/-- Math Workspace anchor: h-3933f0ac7c67ad53 semanticCongruence. -/
def semanticCongruence (X : Type w) : TermCon X := sInf (evaluationKernels C X)

/-- Math Workspace anchor: h-3933f0ac7c67ad53 semantic_congruence_rel_iff. -/
theorem semantic_congruence_rel_iff {X : Type w} (s t : L.Term X) :
    (semanticCongruence C X).val.r s t ↔
      ∀ B : AlgebraObject.{w,v,w} L, C B → IdentityHolds s t B.Carrier := by
  rw [semanticCongruence,AlgebraCongruence.sInf_rel_iff]
  constructor
  · intro h B hB q
    exact h (languageHomKernel (termEvaluationHom q)) ⟨B,hB,q,rfl⟩
  · intro h k hk
    obtain ⟨B,hB,q,rfl⟩ := hk
    exact h B hB q

/-- Math Workspace anchor: h-3933f0ac7c67ad53 SemanticFree. -/
abbrev SemanticFree (X : Type w) : Type w := Quotient (semanticCongruence C X).val

/-- Math Workspace anchor: h-3933f0ac7c67ad53 semanticGenerator. -/
def semanticGenerator {X : Type w} (j : X) : SemanticFree C X :=
  Quotient.mk _ (Language.Term.var j)

/-- Math Workspace anchor: h-3933f0ac7c67ad53 semantic_free_nonempty. -/
theorem semantic_free_nonempty {X : Type w} [Nonempty X] : Nonempty (SemanticFree C X) :=
  ⟨semanticGenerator C (Classical.choice inferInstance)⟩

/-- Math Workspace anchor: h-3933f0ac7c67ad53 semanticProjection. -/
noncomputable def semanticProjection (hL : L.IsAlgebraic) (X : Type w) :
    (L.Term X) →[L] SemanticFree C X :=
  languageQuotientProjection hL (semanticCongruence C X).property

/-- Math Workspace anchor: h-3933f0ac7c67ad53 semantic_projection_surjective. -/
theorem semantic_projection_surjective (hL : L.IsAlgebraic) (X : Type w) :
    Function.Surjective (semanticProjection C hL X) :=
  language_quotient_projection_surjective hL (semanticCongruence C X).property

/-- Math Workspace anchor: h-3933f0ac7c67ad53 EvaluationKernelIndex. -/
abbrev EvaluationKernelIndex (X : Type w) : Type w := ↥(evaluationKernels C X)

/-- Math Workspace anchor: h-3933f0ac7c67ad53 semanticFactorObject. -/
noncomputable def semanticFactorObject {X : Type w} [Nonempty X]
    (k : EvaluationKernelIndex C X) : AlgebraObject.{w,v,w} L where
  Carrier := Quotient k.val.val
  struc := languageQuotientStructure k.val.val
  inhabited := ⟨Quotient.mk _ (Language.Term.var (Classical.choice inferInstance))⟩

/-- Math Workspace anchor: h-3933f0ac7c67ad53 semanticFreeObject. -/
noncomputable def semanticFreeObject (X : Type w) [Nonempty X] : AlgebraObject.{w,v,w} L where
  Carrier := SemanticFree C X
  struc := languageQuotientStructure (semanticCongruence C X).val
  inhabited := semantic_free_nonempty C

/-- Math Workspace anchor: h-3933f0ac7c67ad53 evaluation_kernel_factor_is_subalgebra. -/
theorem evaluation_kernel_factor_is_subalgebra (hL : L.IsAlgebraic)
    {X : Type w} [Nonempty X] (k : TermCon X) (hk : k ∈ evaluationKernels C X) :
    ∃ B : AlgebraObject.{w,v,w} L, C B ∧
      ∃ S : L.Substructure B.Carrier, ∃ hS : Nonempty S,
        Nonempty (Quotient k.val ≃[L] (algebraObjectSubalgebra B S hS).Carrier) := by
  obtain ⟨B,hB,q,rfl⟩ := hk
  let f : (L.Term X) →[L] B.Carrier := termEvaluationHom q
  let S := f.range
  let x : X := Classical.choice inferInstance
  have hS : Nonempty S := ⟨evaluationRangeHom f (Language.Term.var x)⟩
  exact ⟨B,hB,S,hS,⟨kernelRangeEquiv hL f⟩⟩

/-- Math Workspace anchor: h-3933f0ac7c67ad53 semanticCoordinateHom. -/
noncomputable def semanticCoordinateHom {X : Type w} (k : EvaluationKernelIndex C X) :
    SemanticFree C X →[L] Quotient k.val.val :=
  quotientCoarseningHom (semanticCongruence C X).property k.val.property
    (sInf_le k.property)

/-- Math Workspace anchor: h-3933f0ac7c67ad53 semanticDiagonalHom. -/
noncomputable def semanticDiagonalHom (X : Type w) :
    SemanticFree C X →[L] (∀ k : EvaluationKernelIndex C X, Quotient k.val.val) :=
  familyProductHom (semanticCoordinateHom C)

/-- Math Workspace anchor: h-3933f0ac7c67ad53 semantic_diagonal_apply. -/
theorem semantic_diagonal_apply {X : Type w} (t : L.Term X) :
    semanticDiagonalHom C X (Quotient.mk _ t) =
      fun k : EvaluationKernelIndex C X => Quotient.mk k.val.val t := rfl

/-- Math Workspace anchor: h-3933f0ac7c67ad53 semantic_diagonal_injective. -/
theorem semantic_diagonal_injective (X : Type w) :
    Function.Injective (semanticDiagonalHom C X) := by
  intro q r h
  obtain ⟨s,rfl⟩ := Quotient.exists_rep q
  obtain ⟨t,rfl⟩ := Quotient.exists_rep r
  apply Quotient.sound
  apply (AlgebraCongruence.sInf_rel_iff _ _ s t).2
  intro D hD
  exact Quotient.exact (congrFun h ⟨D,hD⟩)

/-- Math Workspace anchor: h-3933f0ac7c67ad53 semanticDiagonalEmbedding. -/
noncomputable def semanticDiagonalEmbedding (hL : L.IsAlgebraic) (X : Type w) :
    SemanticFree C X ↪[L] (∀ k : EvaluationKernelIndex C X, Quotient k.val.val) where
  toFun := semanticDiagonalHom C X
  inj' := semantic_diagonal_injective C X
  map_fun' := (semanticDiagonalHom C X).map_fun'
  map_rel' := fun r _ => (hL _).elim r

/-- Math Workspace anchor: h-3933f0ac7c67ad53 semantic_factor_models. -/
theorem semantic_factor_models (hL : L.IsAlgebraic) {X : Type w} [Nonempty X]
    (k : EvaluationKernelIndex C X) : ModelsClass (classIdentities C) (semanticFactorObject C k) := by
  obtain ⟨B,hB,S,hS,⟨e⟩⟩ := evaluation_kernel_factor_is_subalgebra C hL k.val k.property
  exact (equations_isomorphic (classIdentities C) e).2
    (equations_substructure _ S (class_member_models_own_identities C hB))

/-- Math Workspace anchor: h-3933f0ac7c67ad53 semantic_free_models. -/
theorem semantic_free_models (hL : L.IsAlgebraic) (X : Type w) [Nonempty X] :
    ModelsClass (classIdentities C) (semanticFreeObject C X) := by
  have hp : SatisfiesEquations (classIdentities C)
      (∀ k : EvaluationKernelIndex C X, Quotient k.val.val) :=
    equations_coordinate_product _ _ (semantic_factor_models C hL)
  exact equations_injective_hom_pullback (classIdentities C)
    (semanticDiagonalHom C X) (semantic_diagonal_injective C X) hp

/-- Math Workspace anchor: h-3933f0ac7c67ad53 evaluation_index_empty_of_empty_class. -/
theorem evaluation_index_empty_of_empty_class (X : Type w)
    (h : ∀ B : AlgebraObject.{w,v,w} L, ¬ C B) : IsEmpty (EvaluationKernelIndex C X) := by
  constructor
  intro k
  obtain ⟨B,hB,q,hk⟩ := k.property
  exact h B hB

/-- Math Workspace anchor: h-3933f0ac7c67ad53 semantic_free_empty_class_subsingleton. -/
theorem semantic_free_empty_class_subsingleton (X : Type w)
    (h : ∀ B : AlgebraObject.{w,v,w} L, ¬ C B) : Subsingleton (SemanticFree C X) := by
  constructor
  intro q r
  obtain ⟨s,rfl⟩ := Quotient.exists_rep q
  obtain ⟨t,rfl⟩ := Quotient.exists_rep r
  exact Quotient.sound ((semantic_congruence_rel_iff C s t).2
    (fun B hB => False.elim (h B hB)))

/-- Math Workspace anchor: h-3933f0ac7c67ad53 semantic_congruence_le_evaluation_kernel. -/
theorem semantic_congruence_le_evaluation_kernel {X : Type w}
    (A : AlgebraObject.{w,v,w} L) (hA : ModelsClass (classIdentities C) A)
    (q : X → A.Carrier) : semanticCongruence C X ≤ languageHomKernel (termEvaluationHom q) := by
  apply (AlgebraCongruence.le_iff _).2
  intro s t hst
  exact common_identity_transfers C A hA ((semantic_congruence_rel_iff C s t).1 hst) q

/-- Math Workspace anchor: h-3933f0ac7c67ad53 semanticExtensionHom. -/
noncomputable def semanticExtensionHom {X : Type w}
    (A : AlgebraObject.{w,v,w} L) (hA : ModelsClass (classIdentities C) A)
    (q : X → A.Carrier) : SemanticFree C X →[L] A.Carrier :=
  quotientFactorHom (semanticCongruence C X) (termEvaluationHom q)
    (semantic_congruence_le_evaluation_kernel C A hA q)

/-- Math Workspace anchor: h-3933f0ac7c67ad53 semantic_extension_on_term. -/
theorem semantic_extension_on_term {X : Type w}
    (A : AlgebraObject.{w,v,w} L) (hA : ModelsClass (classIdentities C) A)
    (q : X → A.Carrier) (t : L.Term X) :
    semanticExtensionHom C A hA q (Quotient.mk _ t) = t.realize q := rfl

/-- Math Workspace anchor: h-3933f0ac7c67ad53 semantic_extension_on_generator. -/
theorem semantic_extension_on_generator {X : Type w}
    (A : AlgebraObject.{w,v,w} L) (hA : ModelsClass (classIdentities C) A)
    (q : X → A.Carrier) (j : X) :
    semanticExtensionHom C A hA q (semanticGenerator C j) = q j := rfl

/-- Math Workspace anchor: h-3933f0ac7c67ad53 semantic_extension_unique. -/
theorem semantic_extension_unique (hL : L.IsAlgebraic) {X : Type w}
    (A : AlgebraObject.{w,v,w} L) (hA : ModelsClass (classIdentities C) A)
    (q : X → A.Carrier) (f : SemanticFree C X →[L] A.Carrier)
    (hf : ∀ j, f (semanticGenerator C j) = q j) :
    f = semanticExtensionHom C A hA q := by
  have hcomp : f.comp (semanticProjection C hL X) =
      (semanticExtensionHom C A hA q).comp (semanticProjection C hL X) :=
    term_hom_eq_of_generators _ _ hf
  ext z
  obtain ⟨t,rfl⟩ := Quotient.exists_rep z
  exact congrArg (fun g : (L.Term X) →[L] A.Carrier => g t) hcomp

/-- Math Workspace anchor: h-3933f0ac7c67ad53 semantic_extension_exists_unique. -/
theorem semantic_extension_exists_unique (hL : L.IsAlgebraic) {X : Type w}
    (A : AlgebraObject.{w,v,w} L) (hA : ModelsClass (classIdentities C) A)
    (q : X → A.Carrier) :
    ∃! f : SemanticFree C X →[L] A.Carrier, ∀ j, f (semanticGenerator C j) = q j :=
  ⟨semanticExtensionHom C A hA q,semantic_extension_on_generator C A hA q,
    fun f hf => semantic_extension_unique C hL A hA q f hf⟩

/-- Math Workspace anchor: h-3933f0ac7c67ad53 semantic_extension_surjective_of_generators_surjective. -/
theorem semantic_extension_surjective_of_generators_surjective {X : Type w}
    (A : AlgebraObject.{w,v,w} L) (hA : ModelsClass (classIdentities C) A)
    (q : X → A.Carrier) (hq : Function.Surjective q) :
    Function.Surjective (semanticExtensionHom C A hA q) := by
  intro a
  obtain ⟨x,rfl⟩ := hq a
  exact ⟨semanticGenerator C x,semantic_extension_on_generator C A hA q x⟩

end Semantic

end MathLibrary.UniversalAlgebra.SemanticFreeQuotient

