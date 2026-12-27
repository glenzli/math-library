import MathLibrary.UniversalAlgebra.SeparatingQuotient
import Mathlib.Data.Finset.Powerset

namespace MathLibrary.UniversalAlgebra
open FirstOrder
universe u v w z
variable {L : Language.{u,v}} {A : Type w} [L.Structure A]
attribute [local instance] languageQuotientStructure coordinate_structure
local notation "Con(" M ")" => AlgebraCongruence (interpretedFinitaryOperations L M)

/-- Math Workspace anchor: h-0e14a02732df4a1a quotientFamilyMap. -/
noncomputable def quotientFamilyMap {I : Type z} (hL : L.IsAlgebraic) (C : I → Con(A)) :
    A →[L] (∀ i : I, Quotient (C i).val) :=
  familyProductHom (fun i => languageQuotientProjection hL (C i).property)

/-- Math Workspace anchor: h-0e14a02732df4a1a quotient_family_surjective_coordinate. -/
theorem quotient_family_surjective_coordinate {I : Type z}
    (hL : L.IsAlgebraic) (C : I → Con(A)) (i : I) :
    Function.Surjective (productCoordinateHom (quotientFamilyMap hL C) i) :=
  Quotient.mk_surjective

/-- Math Workspace anchor: h-0e14a02732df4a1a quotient_family_injective_of_separates. -/
theorem quotient_family_injective_of_separates {I : Type z}
    (hL : L.IsAlgebraic) (C : I → Con(A))
    (hsep : ∀ a b : A, a ≠ b → ∃ i, ¬ (C i).val.r a b) :
    Function.Injective (quotientFamilyMap hL C) := by
  intro a b h
  by_contra hn
  obtain ⟨i,hi⟩ := hsep a b hn
  have hq : Quotient.mk (C i).val a = Quotient.mk (C i).val b := congrFun h i
  exact hi (Quotient.exact hq)

/-- Math Workspace anchor: h-0e14a02732df4a1a quotient_family_inf_eq_bot. -/
theorem quotient_family_inf_eq_bot {I : Type z}
    (C : I → Con(A))
    (hsep : ∀ a b : A, a ≠ b → ∃ i, ¬ (C i).val.r a b) :
    sInf (Set.range C) = (⊥ : Con(A)) := by
  apply le_antisymm _ bot_le
  apply (AlgebraCongruence.le_iff _).2
  intro a b h
  apply (AlgebraCongruence.bot_rel_iff _ a b).2
  by_contra hn
  obtain ⟨i,hi⟩ := hsep a b hn
  exact hi ((AlgebraCongruence.sInf_rel_iff _ _ a b).1 h (C i) ⟨i,rfl⟩)

/-- Math Workspace anchor: h-0e14a02732df4a1a SeparatingCongruenceFamily. -/
abbrev SeparatingCongruenceFamily (L : Language.{u,v}) (A : Type w) [L.Structure A] :=
  {C : AlgebraCongruence (interpretedFinitaryOperations L A) // ∃ a b : A, MaximalSeparatingCongruence (L:=L) a b C}

/-- Math Workspace anchor: h-0e14a02732df4a1a separating_family_separates. -/
theorem separating_family_separates (a b : A) (hne : a ≠ b) :
    ∃ i : SeparatingCongruenceFamily L A, ¬ i.val.val.r a b := by
  obtain ⟨C,hC⟩ := exists_maximal_separating_congruence (L:=L) hne
  exact ⟨⟨C,⟨a,b,hC⟩⟩,hC.1⟩

/-- Math Workspace anchor: h-0e14a02732df4a1a birkhoff_subdirect_representation. -/
theorem birkhoff_subdirect_representation (hL : L.IsAlgebraic) :
    let C : SeparatingCongruenceFamily L A → Con(A) := Subtype.val
    (∀ i, IsLanguageSubdirectlyIrreducible L (Quotient (C i).val)) ∧
      Function.Injective (quotientFamilyMap hL C) ∧
      (∀ i, Function.Surjective (productCoordinateHom (quotientFamilyMap hL C) i)) ∧
      sInf (Set.range C) = ⊥ := by
  dsimp only
  refine ⟨?_,quotient_family_injective_of_separates hL _ separating_family_separates,
    quotient_family_surjective_coordinate hL _,quotient_family_inf_eq_bot _ separating_family_separates⟩
  rintro ⟨C,a,b,hC⟩
  exact maximal_separating_quotient_subdirectly_irreducible hL hC

/-- Math Workspace anchor: h-0e14a02732df4a1a UnorderedDistinctPairs. -/
abbrev UnorderedDistinctPairs (A : Type w) [Fintype A] [DecidableEq A] :=
  {p : Finset A // p ∈ (Finset.univ : Finset A).powersetCard 2}

/-- Math Workspace anchor: h-0e14a02732df4a1a unordered_distinct_pairs_card. -/
theorem unordered_distinct_pairs_card [Fintype A] [DecidableEq A] :
    Fintype.card (UnorderedDistinctPairs A) = (Fintype.card A).choose 2 := by
  rw [Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ]

/-- Math Workspace anchor: h-0e14a02732df4a1a finite_pair_separator_exists. -/
theorem finite_pair_separator_exists [Fintype A] [DecidableEq A]
    (p : UnorderedDistinctPairs A) :
    ∃ C : Con(A), (∃ a b : A, MaximalSeparatingCongruence a b C) ∧
      ∀ a b : A, a ∈ p.val → b ∈ p.val → a ≠ b → ¬ C.val.r a b := by
  obtain ⟨x,y,hxy,hp⟩ := Finset.card_eq_two.1 (Finset.mem_powersetCard.1 p.property).2
  obtain ⟨C,hC⟩ := exists_maximal_separating_congruence (L:=L) hxy
  refine ⟨C,⟨x,y,hC⟩,?_⟩
  intro a b ha hb hab
  rw [hp] at ha hb
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl
  · exact False.elim (hab rfl)
  · exact hC.1
  · exact fun h => hC.1 (C.val.symm h)
  · exact False.elim (hab rfl)

/-- Math Workspace anchor: h-0e14a02732df4a1a birkhoff_finite_subdirect_representation. -/
theorem birkhoff_finite_subdirect_representation (hL : L.IsAlgebraic)
    [Fintype A] [DecidableEq A] :
    ∃ C : UnorderedDistinctPairs A → Con(A),
      (∀ i, IsLanguageSubdirectlyIrreducible L (Quotient (C i).val)) ∧
      Function.Injective (quotientFamilyMap hL C) ∧
      (∀ i, Function.Surjective (productCoordinateHom (quotientFamilyMap hL C) i)) ∧
      sInf (Set.range C) = ⊥ := by
  classical
  choose C hC using fun p : UnorderedDistinctPairs A => finite_pair_separator_exists (L:=L) p
  have hsep (a b : A) (hne : a ≠ b) : ∃ i, ¬ (C i).val.r a b := by
    let p : UnorderedDistinctPairs A := ⟨{a,b},Finset.mem_powersetCard.2
      ⟨Finset.subset_univ _, Finset.card_eq_two.2 ⟨a,b,hne,rfl⟩⟩⟩
    exact ⟨p,(hC p).2 a b (by simp [p]) (by simp [p]) hne⟩
  refine ⟨C,?_,quotient_family_injective_of_separates hL _ hsep,
    quotient_family_surjective_coordinate hL _,quotient_family_inf_eq_bot _ hsep⟩
  intro i
  obtain ⟨a,b,hi⟩ := (hC i).1
  exact maximal_separating_quotient_subdirectly_irreducible hL hi

/-- Math Workspace anchor: h-0e14a02732df4a1a separating_family_is_empty_of_subsingleton. -/
theorem separating_family_is_empty_of_subsingleton [Subsingleton A] :
    IsEmpty (SeparatingCongruenceFamily L A) := by
  refine ⟨?_⟩
  rintro ⟨C,a,b,h⟩
  have hab : a = b := Subsingleton.elim _ _
  subst b
  exact h.1 (C.val.refl a)

/-- Math Workspace anchor: h-0e14a02732df4a1a singleton_empty_subdirect_product. -/
noncomputable def singleton_empty_subdirect_product (hL : L.IsAlgebraic)
    [Subsingleton A] [Nonempty A] :
    A ≃[L] (∀ i : SeparatingCongruenceFamily L A, Quotient i.val.val) := by
  letI := separating_family_is_empty_of_subsingleton (L:=L) (A:=A)
  apply algebraHomEquivOfBijective hL (quotientFamilyMap hL Subtype.val)
  exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun x => ⟨Classical.choice inferInstance,
    funext fun i => isEmptyElim i⟩⟩

end MathLibrary.UniversalAlgebra
