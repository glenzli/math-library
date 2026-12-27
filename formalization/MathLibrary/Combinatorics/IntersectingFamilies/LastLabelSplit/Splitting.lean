import Mathlib.Combinatorics.SetFamily.Intersecting
import Mathlib.Data.Finset.Slice

namespace MathLibrary.Combinatorics.IntersectingFamilies

open Finset

variable {α : Type*} [DecidableEq α]

/-- Closure under replacing a label by a smaller label that is absent from the set. -/
def DownwardShiftClosed [LT α] (family : Finset (Finset α)) : Prop :=
  ∀ ⦃i j : α⦄, i < j → ∀ A ∈ family, j ∈ A → i ∉ A → insert i (A.erase j) ∈ family

/-- Members of the family not containing the last label. -/
def without_last (family : Finset (Finset α)) (last : α) : Finset (Finset α) :=
  family.filter (fun A => last ∉ A)

/-- Members containing the last label, with that label erased. -/
def erase_last (family : Finset (Finset α)) (last : α) : Finset (Finset α) :=
  (family.filter (fun A => last ∈ A)).image (fun A => A.erase last)

@[simp]
theorem mem_without_last {family : Finset (Finset α)} {last : α} {s : Finset α} :
    s ∈ without_last family last ↔ s ∈ family ∧ last ∉ s :=
  mem_filter

@[simp]
theorem mem_erase_last {family : Finset (Finset α)} {last : α} {s : Finset α} :
    s ∈ erase_last family last ↔ last ∉ s ∧ insert last s ∈ family := by
  constructor
  · intro hs
    obtain ⟨A, ha, rfl⟩ := mem_image.mp hs
    obtain ⟨ha, hlast⟩ := mem_filter.mp ha
    exact ⟨notMem_erase _ _, by simpa [insert_erase hlast] using ha⟩
  · rintro ⟨hnot, hs⟩
    exact mem_image.mpr ⟨insert last s, mem_filter.mpr ⟨hs, mem_insert_self _ _⟩, erase_insert hnot⟩

/-- The two branches retain all original members exactly once. -/
theorem last_label_split_card (family : Finset (Finset α)) (last : α) :
    (without_last family last).card + (erase_last family last).card = family.card := by
  have injective : Set.InjOn (fun A : Finset α => A.erase last)
      ↑(family.filter (fun A => last ∈ A)) := by
    intro A hA B hB eq
    have ha := (mem_filter.mp hA).2
    have hb := (mem_filter.mp hB).2
    simpa only [insert_erase ha, insert_erase hb] using congrArg (insert last) eq
  rw [without_last, erase_last, card_image_of_injOn injective, add_comm]
  exact card_filter_add_card_filter_not (s := family) (p := fun A => last ∈ A)

/-- The branches have sizes k and k−1, respectively, within the ground set with last removed. -/
theorem last_label_split_sizes {family : Finset (Finset α)} {k : ℕ}
    (sized : (family : Set (Finset α)).Sized k) (last : α) :
    (∀ s ∈ without_last family last, last ∉ s ∧ s.card = k) ∧
      (∀ s ∈ erase_last family last, last ∉ s ∧ s.card = k - 1) := by
  constructor
  · intro s hs
    obtain ⟨hf, hlast⟩ := mem_without_last.mp hs
    exact ⟨hlast, sized hf⟩
  · intro s hs
    obtain ⟨hlast, hf⟩ := mem_erase_last.mp hs
    have size := sized hf
    rw [card_insert_of_notMem hlast] at size
    exact ⟨hlast, by omega⟩

/-- Splitting a shifted, intersecting uniform family preserves intersection in both branches. -/
theorem last_label_split_intersecting [Fintype α] [LT α] {family : Finset (Finset α)} {k : ℕ}
    (sized : (family : Set (Finset α)).Sized k) (hk : 2 ≤ k) (room : 2 * k ≤ Fintype.card α)
    (intersecting : (family : Set (Finset α)).Intersecting)
    (shifted : DownwardShiftClosed family) (last : α) (largest : ∀ x ≠ last, x < last) :
    ((without_last family last : Finset (Finset α)) : Set (Finset α)).Intersecting ∧
      ((erase_last family last : Finset (Finset α)) : Set (Finset α)).Intersecting := by
  refine ⟨intersecting.mono (fun _ hs => (mem_without_last.mp hs).1), ?_⟩
  intro B hB C hC hdisjoint
  have sized_branches := (last_label_split_sizes sized last).2
  obtain ⟨last_not_B, size_B⟩ := sized_branches B hB
  obtain ⟨last_not_C, size_C⟩ := sized_branches C hC
  have unused : (insert last (B ∪ C)).card < Fintype.card α := by
    rw [card_insert_of_notMem (by simp [last_not_B, last_not_C]),
      card_union_of_disjoint hdisjoint, size_B, size_C]
    omega
  obtain ⟨fresh, _, avoids⟩ := exists_mem_notMem_of_card_lt_card
    (s := insert last (B ∪ C)) (t := univ) (by simpa only [card_univ] using unused)
  have fresh_last : fresh ≠ last := fun h => avoids (mem_insert.mpr (Or.inl h))
  have fresh_B : fresh ∉ B := fun h => avoids (mem_insert_of_mem (mem_union_left C h))
  have fresh_C : fresh ∉ C := fun h => avoids (mem_insert_of_mem (mem_union_right B h))
  have first := (mem_erase_last.mp hB).2
  have second := (mem_erase_last.mp hC).2
  have shifted_first := shifted (largest fresh fresh_last) (insert last B) first
    (mem_insert_self _ _) (by simp [fresh_last, fresh_B])
  rw [erase_insert last_not_B] at shifted_first
  have separate : Disjoint (insert fresh B) (insert last C) :=
    disjoint_insert_left.mpr
      ⟨by simp [fresh_last, fresh_C], disjoint_insert_right.mpr ⟨last_not_B, hdisjoint⟩⟩
  exact intersecting shifted_first second separate

end MathLibrary.Combinatorics.IntersectingFamilies
