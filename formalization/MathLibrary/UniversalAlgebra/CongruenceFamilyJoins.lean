import MathLibrary.UniversalAlgebra.CompactCongruences
import Mathlib.Data.List.Chain

namespace MathLibrary.UniversalAlgebra

universe u
variable {A : Type u} {S : FinitaryOperations A}

/-- Math Workspace anchor: h-0930fc25f9325984 CongruenceFamilyEdge. -/
def CongruenceFamilyEdge (D : Set (AlgebraCongruence S)) (a b : A) : Prop :=
  ∃ C ∈ D, C.val.r a b

/-- Math Workspace anchor: h-0930fc25f9325984 CongruenceFamilyChain. -/
def CongruenceFamilyChain (D : Set (AlgebraCongruence S)) : A → A → Prop :=
  Relation.ReflTransGen (CongruenceFamilyEdge D)

/-- Math Workspace anchor: h-0930fc25f9325984 congruence_family_edge_symmetric. -/
theorem congruence_family_edge_symmetric (D : Set (AlgebraCongruence S)) :
    Symmetric (CongruenceFamilyEdge D) := by
  rintro a b ⟨C,hC,h⟩
  exact ⟨C,hC,C.property.equivalence.symm h⟩

/-- Math Workspace anchor: h-0930fc25f9325984 congruence_family_chain_is_congruence. -/
theorem congruence_family_chain_is_congruence (D : Set (AlgebraCongruence S)) :
    IsAlgebraCongruence S (CongruenceFamilyChain D) := by
  have heq : Equivalence (CongruenceFamilyChain D) :=
    ⟨fun _ => .refl, fun {_ _} h => Relation.ReflTransGen.symmetric (congruence_family_edge_symmetric D) h,
      fun h h' => h.trans h'⟩
  apply (algebra_congruence_iff_preserves_polynomials heq).2
  intro p hp a b hab
  induction hab with
  | refl => exact .refl
  | tail h h' ih =>
    obtain ⟨C,hC,hCxy⟩ := h'
    exact ih.tail ⟨C,hC,algebra_congruence_preserves_polynomials C.property p hp _ _ hCxy⟩

/-- Math Workspace anchor: h-0930fc25f9325984 congruenceFamilyJoin. -/
def congruenceFamilyJoin (D : Set (AlgebraCongruence S)) : AlgebraCongruence S :=
  AlgebraCongruence.of_relation S (congruence_family_chain_is_congruence D)

/-- Math Workspace anchor: h-0930fc25f9325984 congruence_family_join_isLUB. -/
theorem congruence_family_join_isLUB (D : Set (AlgebraCongruence S)) :
    IsLUB D (congruenceFamilyJoin D) := by
  constructor
  · intro C hC
    apply (AlgebraCongruence.le_iff S).2
    intro a b hab
    exact Relation.ReflTransGen.single ⟨C,hC,hab⟩
  · intro C hC
    apply (AlgebraCongruence.le_iff S).2
    intro a b h
    change CongruenceFamilyChain D a b at h
    induction h with
    | refl => exact C.property.equivalence.refl _
    | tail _ hxy ih =>
      obtain ⟨B,hB,hBxy⟩ := hxy
      exact C.property.equivalence.trans ih ((AlgebraCongruence.le_iff S).1 (hC hB) _ _ hBxy)

/-- Math Workspace anchor: h-0930fc25f9325984 congruence_family_join_eq_sSup. -/
theorem congruence_family_join_eq_sSup (D : Set (AlgebraCongruence S)) :
    congruenceFamilyJoin D = sSup D :=
  (congruence_family_join_isLUB D).sSup_eq.symm

/-- Math Workspace anchor: h-0930fc25f9325984 congruence_sSup_iff_family_chain. -/
theorem congruence_sSup_iff_family_chain (D : Set (AlgebraCongruence S)) (a b : A) :
    (sSup D).val.r a b ↔ CongruenceFamilyChain D a b := by
  rw [← congruence_family_join_eq_sSup D]
  rfl

/-- Math Workspace anchor: h-0930fc25f9325984 congruence_sSup_iff_finite_list_chain. -/
theorem congruence_sSup_iff_finite_list_chain (D : Set (AlgebraCongruence S)) (a b : A) :
    (sSup D).val.r a b ↔
      ∃ l : List A, (a :: l).IsChain (CongruenceFamilyEdge D) ∧
        (a :: l).getLast (List.cons_ne_nil _ _) = b := by
  rw [congruence_sSup_iff_family_chain]
  constructor
  · exact List.exists_isChain_cons_of_relationReflTransGen
  · rintro ⟨l,hl,hl'⟩
    exact List.relationReflTransGen_of_exists_isChain_cons l hl hl'

/-- Math Workspace anchor: h-0930fc25f9325984 congruence_top_rel. -/
theorem congruence_top_rel (a b : A) : (⊤ : AlgebraCongruence S).val.r a b := by
  rw [← sInf_empty,AlgebraCongruence.sInf_rel_iff]
  simp

/-- Math Workspace anchor: h-0930fc25f9325984 congruence_lattice_family_description. -/
theorem congruence_lattice_family_description (D : Set (AlgebraCongruence S)) (a b : A) :
    ((sInf D).val.r a b ↔ ∀ C ∈ D, C.val.r a b) ∧
    ((sSup D).val.r a b ↔ ∃ l : List A, (a :: l).IsChain (CongruenceFamilyEdge D) ∧
      (a :: l).getLast (List.cons_ne_nil _ _) = b) ∧
    (((⊥ : AlgebraCongruence S).val.r a b) ↔ a=b) ∧
    (⊤ : AlgebraCongruence S).val.r a b :=
  ⟨AlgebraCongruence.sInf_rel_iff S D a b,congruence_sSup_iff_finite_list_chain D a b,
    AlgebraCongruence.bot_rel_iff S a b,congruence_top_rel a b⟩

/-- Math Workspace anchor: h-0930fc25f9325984 congruence_generation_of_family_union. -/
theorem congruence_generation_of_family_union (D : Set (AlgebraCongruence S)) :
    AlgebraCongruence.generated S (CongruenceFamilyEdge D) = sSup D := by
  apply le_antisymm
  · apply (AlgebraCongruence.generated_le_iff S _ _).2
    intro a b h
    obtain ⟨C,hC,hab⟩ := h
    exact (AlgebraCongruence.le_iff S).1 (le_sSup hC) _ _ hab
  · apply sSup_le
    intro C hC
    apply (AlgebraCongruence.le_iff S).2
    intro a b h
    exact (AlgebraCongruence.generated_le_iff S _ _).1
      (le_rfl : AlgebraCongruence.generated S _ ≤ AlgebraCongruence.generated S _) _ _ ⟨C,hC,h⟩

end MathLibrary.UniversalAlgebra
