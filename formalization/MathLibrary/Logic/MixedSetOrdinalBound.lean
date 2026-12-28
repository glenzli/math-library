import Mathlib.SetTheory.ZFC.Ordinal

namespace MathLibrary.Logic.MixedSetOrdinalBound
open ZFSet Ordinal
universe u

/-- Actual separation of the ordinal members of an arbitrary actual set. -/
def ordinalPart (S : ZFSet.{u}) : ZFSet.{u} := S.sep IsOrdinal

/-- Actual union, then the actual von Neumann successor. -/
def ordinalUnion (S : ZFSet.{u}) : ZFSet.{u} := ⋃₀ ordinalPart S

def ordinalBound (S : ZFSet.{u}) : ZFSet.{u} := insert (ordinalUnion S) (ordinalUnion S)

theorem mem_ordinalPart (S x : ZFSet.{u}) :
    x ∈ ordinalPart S ↔ x ∈ S ∧ IsOrdinal x :=
  mem_sep

theorem ordinalUnion_isOrdinal (S : ZFSet.{u}) : IsOrdinal (ordinalUnion S) := by
  apply isOrdinal_iff_forall_mem_isOrdinal.mpr
  refine ⟨?_,?_⟩
  · exact IsTransitive.sUnion' fun x hx => ((mem_ordinalPart S x).mp hx).2.isTransitive
  · intro x hx
    obtain ⟨y,hy,hxy⟩ := mem_sUnion.mp hx
    exact ((mem_ordinalPart S y).mp hy).2.mem hxy

theorem ordinalBound_isOrdinal (S : ZFSet.{u}) : IsOrdinal (ordinalBound S) :=
  isOrdinal_succ (ordinalUnion_isOrdinal S)

theorem ordinal_member_subset_union (S β : ZFSet.{u}) (hβ : β ∈ S) (ho : IsOrdinal β) :
    β ⊆ ordinalUnion S := by
  intro x hx
  exact mem_sUnion_of_mem hx ((mem_ordinalPart S β).mpr ⟨hβ,ho⟩)

theorem ordinal_member_lt_bound (S β : ZFSet.{u}) (hβ : β ∈ S) (ho : IsOrdinal β) :
    β ∈ ordinalBound S := by
  have hsub := ordinal_member_subset_union S β hβ ho
  rcases (ho.subset_iff_eq_or_mem (ordinalUnion_isOrdinal S)).mp hsub with h | h
  · exact mem_insert_iff.mpr (Or.inl h)
  · exact mem_insert_iff.mpr (Or.inr h)

theorem ordinalBound_outside (S : ZFSet.{u}) : ordinalBound S ∉ S := by
  intro h
  exact mem_irrefl _ (ordinal_member_lt_bound S _ h (ordinalBound_isOrdinal S))

theorem ordinalBound_empty_part (S : ZFSet.{u}) (he : ordinalPart S = ∅) :
    ordinalBound S = (1 : Ordinal.{u}).toZFSet := by
  unfold ordinalBound ordinalUnion
  rw [he,sUnion_empty,show (1 : Ordinal.{u}) = 0+1 by simp,toZFSet_add_one,toZFSet_zero]

/-- Direct transitivity argument of the original exercise: a purported set of
exactly all ordinals is itself a transitive set of ordinals, hence an ordinal. -/
private theorem no_exact_set_of_ordinals :
    ¬ ∃ O : ZFSet.{u}, ∀ x : ZFSet.{u}, x ∈ O ↔ IsOrdinal x := by
  rintro ⟨O,hO⟩
  have ht : IsTransitive O := by
    intro y hy x hx
    exact (hO x).mpr (((hO y).mp hy).mem hx)
  have ho : IsOrdinal O := isOrdinal_iff_forall_mem_isOrdinal.mpr ⟨ht,fun x hx => (hO x).mp hx⟩
  exact mem_irrefl O ((hO O).mpr ho)

/-- Math Workspace anchor: h-4935df5a6970b71c
The explicit separation, union and successor construction for arbitrary
actual mixed sets, together with the universal ordinal set contradiction. -/
theorem mixed_set_ordinal_bound :
    (¬ ∃ O : ZFSet.{u}, ∀ x : ZFSet.{u}, x ∈ O ↔ IsOrdinal x) ∧
    ∀ S : ZFSet.{u},
      IsOrdinal (ordinalUnion S) ∧ IsOrdinal (ordinalBound S) ∧
      ordinalUnion S ∈ ordinalBound S ∧
      (∀ x, x ∈ ordinalPart S ↔ x ∈ S ∧ IsOrdinal x) ∧
      (∀ β ∈ S, IsOrdinal β → β ⊆ ordinalUnion S ∧ β ∈ ordinalBound S) ∧
      ordinalBound S ∉ S ∧
      (ordinalPart S = ∅ → ordinalBound S = (1 : Ordinal.{u}).toZFSet) := by
  refine ⟨no_exact_set_of_ordinals,fun S => ?_⟩
  exact ⟨ordinalUnion_isOrdinal S,ordinalBound_isOrdinal S,mem_insert _ _,
    mem_ordinalPart S,fun β hβ ho => ⟨ordinal_member_subset_union S β hβ ho,
      ordinal_member_lt_bound S β hβ ho⟩,ordinalBound_outside S,ordinalBound_empty_part S⟩

end MathLibrary.Logic.MixedSetOrdinalBound
