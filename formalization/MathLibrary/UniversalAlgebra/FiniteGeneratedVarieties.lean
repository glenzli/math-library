import MathLibrary.UniversalAlgebra.SemanticFreeQuotient
import MathLibrary.UniversalAlgebra.LeftCancelMonoids
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Pi

namespace MathLibrary.UniversalAlgebra.FiniteGeneratedVarieties

open FirstOrder HSPPreservation SemanticFreeQuotient BoolJoinIdentities LeftCancelMonoids
open scoped BigOperators
universe w v

attribute [local instance] languageQuotientStructure termAlgebraStructure

section General
variable {L : Language.{w,v}}

/-- Math Workspace anchor: h-bea8d2ff4c4d133c singletonClass. -/
def singletonClass (B : AlgebraObject.{w,v,w} L) : AlgebraObject.{w,v,w} L → Prop :=
  fun A => A=B

/-- Math Workspace anchor: h-bea8d2ff4c4d133c singleton_semantic_congruence_iff. -/
theorem singleton_semantic_congruence_iff (B : AlgebraObject.{w,v,w} L)
    {X : Type w} (s t : L.Term X) :
    (semanticCongruence (singletonClass B) X).val.r s t ↔ IdentityHolds s t B.Carrier := by
  rw [semantic_congruence_rel_iff]
  constructor
  · intro h; exact h B rfl
  · intro h A ha
    change A=B at ha
    subst A
    exact h

/-- Math Workspace anchor: h-bea8d2ff4c4d133c freeTermTable. -/
def freeTermTable (B : AlgebraObject.{w,v,w} L) (X : Type w) :
    SemanticFree (singletonClass B) X → (X → B.Carrier) → B.Carrier :=
  Quotient.lift (fun t q => t.realize q)
    (fun s t h => funext ((singleton_semantic_congruence_iff B s t).1 h))

/-- Math Workspace anchor: h-bea8d2ff4c4d133c free_term_table_apply. -/
theorem free_term_table_apply (B : AlgebraObject.{w,v,w} L) {X : Type w}
    (t : L.Term X) (q : X → B.Carrier) :
    freeTermTable B X (Quotient.mk _ t) q = t.realize q := rfl

/-- Math Workspace anchor: h-bea8d2ff4c4d133c free_term_table_injective. -/
theorem free_term_table_injective (B : AlgebraObject.{w,v,w} L) (X : Type w) :
    Function.Injective (freeTermTable B X) := by
  intro q r h
  obtain ⟨s,rfl⟩ := Quotient.exists_rep q
  obtain ⟨t,rfl⟩ := Quotient.exists_rep r
  exact Quotient.sound ((singleton_semantic_congruence_iff B s t).2 (congrFun h))

/-- Math Workspace anchor: h-bea8d2ff4c4d133c free_finite_of_finite_algebra_and_variables. -/
theorem free_finite_of_finite_algebra_and_variables (B : AlgebraObject.{w,v,w} L)
    [Finite B.Carrier] (X : Type w) [Finite X] :
    Finite (SemanticFree (singletonClass B) X) :=
  Finite.of_injective (freeTermTable B X) (free_term_table_injective B X)

/-- Math Workspace anchor: h-bea8d2ff4c4d133c free_card_le_function_tables. -/
theorem free_card_le_function_tables (B : AlgebraObject.{w,v,w} L)
    [Finite B.Carrier] (X : Type w) [Finite X] :
    Nat.card (SemanticFree (singletonClass B) X) ≤
      Nat.card B.Carrier ^ (Nat.card B.Carrier ^ Nat.card X) := by
  classical
  letI : Fintype B.Carrier := Fintype.ofFinite _
  letI : Fintype X := Fintype.ofFinite _
  letI : DecidableEq X := Classical.decEq _
  letI : Finite (SemanticFree (singletonClass B) X) := free_finite_of_finite_algebra_and_variables B _
  letI : Fintype (SemanticFree (singletonClass B) X) := Fintype.ofFinite _
  have h := Fintype.card_le_of_injective (freeTermTable B X) (free_term_table_injective B X)
  simpa only [Nat.card_eq_fintype_card,Fintype.card_fun,Fintype.card_fin] using h

/-- Math Workspace anchor: h-bea8d2ff4c4d133c generated_semantic_extension_surjective. -/
theorem generated_semantic_extension_surjective (B A : AlgebraObject.{w,v,w} L)
    (hA : ModelsClass (classIdentities (singletonClass B)) A) {X : Type w}
    (q : X → A.Carrier) (hgen : Language.Substructure.closure L (Set.range q) = ⊤) :
    Function.Surjective (semanticExtensionHom (singletonClass B) A hA q) := by
  let f := semanticExtensionHom (singletonClass B) A hA q
  have hR : Set.range q ⊆ (f.range : Set A.Carrier) := by
    rintro a ⟨j,rfl⟩
    exact ⟨semanticGenerator (singletonClass B) j,
      semantic_extension_on_generator (singletonClass B) A hA q j⟩
  have hle := Language.Substructure.closure_le.2 hR
  rw [hgen] at hle
  intro a
  exact hle (show a ∈ (⊤ : L.Substructure A.Carrier) from trivial)

/-- Math Workspace anchor: h-bea8d2ff4c4d133c finitely_generated_model_card_bound. -/
theorem finitely_generated_model_card_bound (B A : AlgebraObject.{w,v,w} L)
    [Finite B.Carrier] {X : Type w} [Finite X] (hA : ModelsClass (classIdentities (singletonClass B)) A)
    (q : X → A.Carrier) (hgen : Language.Substructure.closure L (Set.range q) = ⊤) :
    Finite A.Carrier ∧ Nat.card A.Carrier ≤ Nat.card B.Carrier ^ (Nat.card B.Carrier ^ Nat.card X) := by
  letI : Finite (SemanticFree (singletonClass B) X) := free_finite_of_finite_algebra_and_variables B _
  let f := semanticExtensionHom (singletonClass B) A hA q
  have hf := generated_semantic_extension_surjective B A hA q hgen
  exact ⟨Finite.of_surjective f hf,
    (Nat.card_le_card_of_surjective f hf).trans (free_card_le_function_tables B X)⟩

end General

section Binary
attribute [local instance] additiveMonoidStructure

/-- Math Workspace anchor: h-bea8d2ff4c4d133c binaryAddObject. -/
@[reducible] def binaryAddObject : AlgebraObject.{0,0,0} joinLanguage where
  Carrier := ZMod 2
  struc := additiveMonoidStructure _
  inhabited := inferInstance

/-- Math Workspace anchor: h-bea8d2ff4c4d133c binaryVectorObject. -/
@[reducible] def binaryVectorObject (n : ℕ) : AlgebraObject.{0,0,0} joinLanguage where
  Carrier := Fin n → ZMod 2
  struc := additiveMonoidStructure _
  inhabited := inferInstance

/-- Math Workspace anchor: h-bea8d2ff4c4d133c unitVector. -/
noncomputable def unitVector {n : ℕ} (i : Fin n) : Fin n → ZMod 2 :=
  fun j => if j=i then 1 else 0

/-- Math Workspace anchor: h-bea8d2ff4c4d133c binaryCoefficient. -/
noncomputable def binaryCoefficient {n : ℕ} (t : joinLanguage.Term (Fin n)) : Fin n → ZMod 2 :=
  t.realize unitVector

/-- Math Workspace anchor: h-bea8d2ff4c4d133c binary_coefficient_zero. -/
theorem binary_coefficient_zero {n : ℕ} : binaryCoefficient (zeroTerm : joinLanguage.Term (Fin n)) = 0 := rfl

/-- Math Workspace anchor: h-bea8d2ff4c4d133c binary_coefficient_var. -/
theorem binary_coefficient_var {n : ℕ} (i : Fin n) :
    binaryCoefficient (.var i) = unitVector i := rfl

/-- Math Workspace anchor: h-bea8d2ff4c4d133c binary_coefficient_add. -/
theorem binary_coefficient_add {n : ℕ} (s t : joinLanguage.Term (Fin n)) :
    binaryCoefficient (joinTerm s t) = binaryCoefficient s + binaryCoefficient t := rfl

/-- Math Workspace anchor: h-bea8d2ff4c4d133c binaryDotHom. -/
def binaryDotHom {n : ℕ} (q : Fin n → ZMod 2) : (Fin n → ZMod 2) →+ ZMod 2 where
  toFun c := ∑ i, c i * q i
  map_zero' := by simp
  map_add' a b := by simp [add_mul,Finset.sum_add_distrib]

/-- Math Workspace anchor: h-bea8d2ff4c4d133c binary_dot_unit. -/
theorem binary_dot_unit {n : ℕ} (q : Fin n → ZMod 2) (i : Fin n) :
    binaryDotHom q (unitVector i) = q i := by
  simp [binaryDotHom,unitVector]

/-- Math Workspace anchor: h-bea8d2ff4c4d133c binaryDotLanguageHom. -/
def binaryDotLanguageHom {n : ℕ} (q : Fin n → ZMod 2) :
    (Fin n → ZMod 2) →[joinLanguage] ZMod 2 where
  toFun := binaryDotHom q
  map_fun' := by
    intro m f r
    cases f with
    | zero => exact map_zero (binaryDotHom q)
    | join => exact map_add (binaryDotHom q) _ _
  map_rel' := fun r _ _ => Empty.elim r

/-- Math Workspace anchor: h-bea8d2ff4c4d133c binary_term_evaluation. -/
theorem binary_term_evaluation {n : ℕ} (t : joinLanguage.Term (Fin n)) (q : Fin n → ZMod 2) :
    t.realize q = ∑ i, binaryCoefficient t i * q i := by
  have he : binaryDotLanguageHom q ∘ unitVector = q :=
    funext (binary_dot_unit q)
  have ht := Language.HomClass.realize_term (binaryDotLanguageHom q) (t:=t) (v:=unitVector)
  rw [he] at ht
  exact ht

/-- Math Workspace anchor: h-bea8d2ff4c4d133c binary_coefficient_probe. -/
theorem binary_coefficient_probe {n : ℕ} (t : joinLanguage.Term (Fin n)) (i : Fin n) :
    t.realize (unitVector i) = binaryCoefficient t i := by
  rw [binary_term_evaluation]
  simp [unitVector,apply_ite]

/-- Math Workspace anchor: h-bea8d2ff4c4d133c binary_identity_iff_coefficients. -/
theorem binary_identity_iff_coefficients {n : ℕ} (s t : joinLanguage.Term (Fin n)) :
    IdentityHolds s t (ZMod 2) ↔ binaryCoefficient s = binaryCoefficient t := by
  constructor
  · intro h
    funext i
    rw [← binary_coefficient_probe s i,← binary_coefficient_probe t i]
    exact h (unitVector i)
  · intro h q
    rw [binary_term_evaluation,binary_term_evaluation,h]

/-- Math Workspace anchor: h-bea8d2ff4c4d133c binary_coefficients_surjective. -/
theorem binary_coefficients_surjective (n : ℕ) :
    Function.Surjective (@binaryCoefficient n) := by
  classical
  intro c
  have hS (S : Finset (Fin n)) : ∃ t, binaryCoefficient t = ∑ j ∈ S, (fun k => c j * unitVector j k) := by
    induction S using Finset.induction_on with
    | empty =>
      exact ⟨zeroTerm,by simp [binary_coefficient_zero]⟩
    | @insert i S hi ih =>
      obtain ⟨t,ht⟩ := ih
      have hc : c i = 0 ∨ c i = 1 := by
        generalize c i = z
        fin_cases z
        · exact Or.inl rfl
        · exact Or.inr rfl
      rcases hc with h|h
      · refine ⟨t,?_⟩
        rw [Finset.sum_insert hi,h,ht]
        funext k
        simp
      · refine ⟨joinTerm (.var i) t,?_⟩
        rw [binary_coefficient_add,binary_coefficient_var,ht,Finset.sum_insert hi,h]
        funext k
        simp
  obtain ⟨t,ht⟩ := hS Finset.univ
  refine ⟨t,ht.trans ?_⟩
  funext i
  simp [unitVector,Finset.sum_apply,apply_ite]

/-- Math Workspace anchor: h-bea8d2ff4c4d133c binary_vector_models. -/
theorem binary_vector_models (n : ℕ) :
    ModelsClass (classIdentities (singletonClass binaryAddObject)) (binaryVectorObject n) := by
  intro k s t h q
  change (∀ A : AlgebraObject.{0,0,0} joinLanguage, singletonClass binaryAddObject A →
    IdentityHolds s t A.Carrier) at h
  have hB : IdentityHolds s t (ZMod 2) := h binaryAddObject rfl
  let q' : Fin k → Fin n → ZMod 2 := q
  change s.realize q' = t.realize q'
  funext i
  let f : (Fin n → ZMod 2) →[joinLanguage] ZMod 2 :=
    { toFun := fun r => r i
      map_fun' := by intro m g r; cases g <;> rfl
      map_rel' := fun r _ _ => Empty.elim r }
  exact (Language.HomClass.realize_term f (t:=s) (v:=q')).symm.trans
    ((hB (f ∘ q')).trans (Language.HomClass.realize_term f (t:=t) (v:=q')))

/-- Math Workspace anchor: h-bea8d2ff4c4d133c binaryFreeHom. -/
noncomputable def binaryFreeHom (n : ℕ) :
    SemanticFree (singletonClass binaryAddObject) (Fin n) →[joinLanguage]
      (binaryVectorObject n).Carrier :=
  semanticExtensionHom (singletonClass binaryAddObject) (binaryVectorObject n) (binary_vector_models n) unitVector

/-- Math Workspace anchor: h-bea8d2ff4c4d133c binary_free_hom_apply. -/
theorem binary_free_hom_apply {n : ℕ} (t : joinLanguage.Term (Fin n)) :
    binaryFreeHom n (Quotient.mk _ t) = binaryCoefficient t := rfl

/-- Math Workspace anchor: h-bea8d2ff4c4d133c binary_free_hom_bijective. -/
theorem binary_free_hom_bijective (n : ℕ) : Function.Bijective (binaryFreeHom n) := by
  constructor
  · intro q r h
    obtain ⟨s,rfl⟩ := Quotient.exists_rep q
    obtain ⟨t,rfl⟩ := Quotient.exists_rep r
    apply Quotient.sound
    apply (singleton_semantic_congruence_iff binaryAddObject s t).2
    exact (binary_identity_iff_coefficients s t).2 h
  · intro c
    obtain ⟨t,ht⟩ := binary_coefficients_surjective n c
    exact ⟨Quotient.mk _ t,ht⟩

/-- Math Workspace anchor: h-bea8d2ff4c4d133c binaryFreeEquiv. -/
noncomputable def binaryFreeEquiv (n : ℕ) :
    SemanticFree (singletonClass binaryAddObject) (Fin n) ≃[joinLanguage]
      (binaryVectorObject n).Carrier :=
  algebraHomEquivOfBijective (fun _ => inferInstanceAs (IsEmpty Empty)) _ (binary_free_hom_bijective n)

/-- Math Workspace anchor: h-bea8d2ff4c4d133c binary_free_equiv_generator. -/
theorem binary_free_equiv_generator {n : ℕ} (i : Fin n) :
    binaryFreeEquiv n (semanticGenerator (singletonClass binaryAddObject) i) = unitVector i :=
  rfl

/-- Math Workspace anchor: h-bea8d2ff4c4d133c binary_vector_free_universal. -/
theorem binary_vector_free_universal {n : ℕ} (A : AlgebraObject.{0,0,0} joinLanguage)
    (hA : ModelsClass (classIdentities (singletonClass binaryAddObject)) A)
    (q : Fin n → A.Carrier) :
    ∃! f : (binaryVectorObject n).Carrier →[joinLanguage] A.Carrier,
      ∀ i : Fin n, f (unitVector i) = q i := by
  let C := singletonClass binaryAddObject
  let e := binaryFreeEquiv n
  let g := semanticExtensionHom C A hA q
  let f := g.comp e.symm.toHom
  refine ⟨f,?_,?_⟩
  · intro i
    change g (e.symm (unitVector i)) = q i
    rw [← binary_free_equiv_generator i]
    change g (e.symm (e (semanticGenerator C i))) = q i
    rw [Language.Equiv.symm_apply_apply]
    exact semantic_extension_on_generator C A hA q i
  · intro h hh
    have he : h.comp e.toHom = g := by
      apply semantic_extension_unique C (fun _ => inferInstanceAs (IsEmpty Empty)) A hA q
      intro i
      change h (e (semanticGenerator C i)) = q i
      exact hh i
    ext v
    change h v = g (e.symm v)
    have hev := congrArg (fun k : SemanticFree C (Fin n) →[joinLanguage] A.Carrier => k (e.symm v)) he
    change h (e (e.symm v)) = g (e.symm v) at hev
    rwa [Language.Equiv.apply_symm_apply] at hev

/-- Math Workspace anchor: h-bea8d2ff4c4d133c binary_term_table_formula. -/
theorem binary_term_table_formula {n : ℕ}
    (z : SemanticFree (singletonClass binaryAddObject) (Fin n)) (q : Fin n → ZMod 2) :
    freeTermTable binaryAddObject (Fin n) z q = binaryDotHom q (binaryFreeEquiv n z) := by
  obtain ⟨t,rfl⟩ := Quotient.exists_rep z
  exact binary_term_evaluation t q

/-- Math Workspace anchor: h-bea8d2ff4c4d133c binary_term_table_addition. -/
theorem binary_term_table_addition {n : ℕ} (c d : Fin n → ZMod 2) (q : Fin n → ZMod 2) :
    freeTermTable binaryAddObject (Fin n) ((binaryFreeEquiv n).symm (c+d)) q =
      (freeTermTable binaryAddObject (Fin n) ((binaryFreeEquiv n).symm c) q : ZMod 2) +
        freeTermTable binaryAddObject (Fin n) ((binaryFreeEquiv n).symm d) q := by
  simp only [binary_term_table_formula,Language.Equiv.apply_symm_apply,map_add]

/-- Math Workspace anchor: h-bea8d2ff4c4d133c binary_free_card. -/
theorem binary_free_card (n : ℕ) :
    Nat.card (SemanticFree (singletonClass binaryAddObject) (Fin n)) = 2^n := by
  classical
  rw [Nat.card_congr (binaryFreeEquiv n).toEquiv]
  change Nat.card (Fin n → ZMod 2) = _
  rw [Nat.card_eq_fintype_card,Fintype.card_pi_const,ZMod.card]

end Binary
end MathLibrary.UniversalAlgebra.FiniteGeneratedVarieties
