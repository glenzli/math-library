import MathLibrary.Combinatorics.FiniteClosures.ExtremeGenerators.MinimalGenerators

/-! # Intervals formed by keeping or deleting independent extreme points -/

namespace MathLibrary.Combinatorics.FiniteClosures.ExtremeIntervals

open ExtremeGenerators

variable {α : Type*} [DecidableEq α]

private theorem extreme_within (c : ClosureOperator (Finset α)) (C : Finset α) :
    extremePoints c C ⊆ C := fun x h => ((mem_extremePoints c C x).mp h).1

/-- Removing any subset of the extreme points preserves closedness. -/
theorem closed_delete_extremes (c : ClosureOperator (Finset α)) {C S : Finset α}
    (closed : c.IsClosed C) (extreme : S ⊆ extremePoints c C) : c.IsClosed (C \ S) := by
  apply c.isClosed_iff.mpr
  refine Finset.Subset.antisymm ?_ (c.le_closure _)
  intro x generated
  have xInC := c.closure_min Finset.sdiff_subset closed generated
  refine Finset.mem_sdiff.mpr ⟨xInC, ?_⟩
  intro removed
  have cannotRegenerate := ((mem_extremePoints c C x).mp (extreme removed)).2
  have included : C \ S ⊆ C.erase x := by
    intro y present
    obtain ⟨inC, inS⟩ := Finset.mem_sdiff.mp present
    exact Finset.mem_erase.mpr ⟨fun equal => inS (equal.symm ▸ removed), inC⟩
  exact cannotRegenerate (c.monotone included generated)

/-- The closed subset obtained by deleting all extreme points. -/
noncomputable def extremeIntervalBottom (c : ClosureOperator (Finset α)) (C : c.Closeds) : c.Closeds :=
  ⟨C.1 \ extremePoints c C.1, closed_delete_extremes c C.2 (fun _ h => h)⟩

theorem closed_between_extremes (c : ClosureOperator (Finset α)) {C D : Finset α}
    (closed : c.IsClosed C) (above : C \ extremePoints c C ⊆ D) (below : D ⊆ C) :
    c.IsClosed D := by
  have removeOnlyExtremes : C \ D ⊆ extremePoints c C := by
    intro x present
    obtain ⟨inC, outside⟩ := Finset.mem_sdiff.mp present
    by_contra inextreme
    exact outside (above (Finset.mem_sdiff.mpr ⟨inC, inextreme⟩))
  have remaining := closed_delete_extremes c closed removeOnlyExtremes
  rwa [Finset.sdiff_sdiff_eq_self below] at remaining

/-- The closed interval is order-isomorphic to the powerset of the extreme points. -/
noncomputable def extremeIntervalOrderIso (c : ClosureOperator (Finset α)) (C : c.Closeds) :
    Set.Iic (extremePoints c C.1) ≃o Set.Icc (extremeIntervalBottom c C) C where
  toFun S := by
    have lower : (extremeIntervalBottom c C).1 ⊆ (extremeIntervalBottom c C).1 ∪ S.1 :=
      Finset.subset_union_left
    have within : S.1 ⊆ extremePoints c C.1 := S.2
    have upper : (extremeIntervalBottom c C).1 ∪ S.1 ⊆ C.1 :=
      Finset.union_subset Finset.sdiff_subset (within.trans (extreme_within c C.1))
    exact ⟨⟨_, closed_between_extremes c C.2 lower upper⟩, lower, upper⟩
  invFun D := ⟨D.1.1 ∩ extremePoints c C.1, Finset.inter_subset_right⟩
  left_inv S := by
    apply Subtype.ext
    ext x
    change x ∈ ((C.1 \ extremePoints c C.1) ∪ S.1) ∩ extremePoints c C.1 ↔ x ∈ S.1
    rw [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]
    refine ⟨?_, fun present => ⟨Or.inr present, S.2 present⟩⟩
    rintro ⟨inBase | inS, extreme⟩
    · exact (inBase.2 extreme).elim
    · exact inS
  right_inv D := by
    apply Subtype.ext
    apply Subtype.ext
    ext x
    change x ∈ (C.1 \ extremePoints c C.1) ∪ (D.1.1 ∩ extremePoints c C.1) ↔ x ∈ D.1.1
    rw [Finset.mem_union, Finset.mem_inter]
    constructor
    · rintro (inBase | ⟨inD, _⟩)
      · exact D.2.1 inBase
      · exact inD
    · intro inD
      by_cases extreme : x ∈ extremePoints c C.1
      · exact Or.inr ⟨inD, extreme⟩
      · exact Or.inl (Finset.mem_sdiff.mpr ⟨D.2.2 inD, extreme⟩)
  map_rel_iff' := by
    intro S T
    change ((C.1 \ extremePoints c C.1) ∪ S.1 ⊆ (C.1 \ extremePoints c C.1) ∪ T.1) ↔ S.1 ⊆ T.1
    constructor
    · intro incl x inS
      rcases Finset.mem_union.mp (incl (Finset.mem_union.mpr (Or.inr inS))) with base | inT
      · exact ((Finset.mem_sdiff.mp base).2 (S.2 inS)).elim
      · exact inT
    · intro incl
      exact Finset.union_subset_union (fun _ h => h) incl

end MathLibrary.Combinatorics.FiniteClosures.ExtremeIntervals
