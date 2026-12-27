import MathLibrary.Combinatorics.DifferenceSets.Operations.ComplementRelabel
import Mathlib.Data.ZMod.Basic

/-!
# Worked examples of cyclic difference sets

The five exercises use the actual translated subsets, counting ordered differences and
changing labels with the stated origin and cyclic generator.
-/

open scoped Pointwise

namespace MathLibrary.Combinatorics.DifferenceSets.WorkedExamples

private theorem translate_mem {G : Type*} [Fintype G] [AddCommGroup G] [DecidableEq G]
    (D : Finset G) (s : G) : s +ᵥ D ∈ development D :=
  Finset.mem_image.mpr ⟨s, Finset.mem_univ s, rfl⟩

/-- The four-point difference set in the first exercise. -/
def block13 : Finset (ZMod 13) := {0, 1, 3, 9}

theorem block13_difference_rows :
    ((block13.erase 0).image fun b => 0 - b) = {12, 10, 4} ∧
    ((block13.erase 1).image fun b => 1 - b) = {1, 11, 5} ∧
    ((block13.erase 3).image fun b => 3 - b) = {3, 2, 7} ∧
    ((block13.erase 9).image fun b => 9 - b) = {9, 8, 6} := by
  decide

theorem block13_difference_set : IsDifferenceSet block13 4 1 := by
  unfold IsDifferenceSet differenceCount
  decide

theorem block13_difference_six_pair :
    ((block13 ×ˢ block13).filter (fun p => p.1 - p.2 = 6)) = {(9, 3)} := by
  decide

theorem block13_shift_twelve : (12 : ZMod 13) +ᵥ block13 = {12, 0, 2, 8} := by
  decide

/-- The translated block through 8 and 2 is unique, and the indicated shift gives it. -/
theorem block13_through_eight_two :
    (development block13).filter (fun B => 8 ∈ B ∧ 2 ∈ B) = {{12, 0, 2, 8}} := by
  have design := (development_is_symmetric_design block13_difference_set (by decide) (by decide)).1
  have count := design.pair_degree 8 2 (by decide)
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro B hB
    rw [Finset.mem_singleton] at hB
    rw [hB, ← block13_shift_twelve]
    apply Finset.mem_filter.mpr
    exact ⟨translate_mem block13 12, by decide⟩
  · rw [count, Finset.card_singleton]

/-- The original three-point difference set from Example 1.1. -/
def block7 : Finset (ZMod 7) := {0, 1, 3}

theorem block7_difference_set : IsDifferenceSet block7 3 1 := by
  unfold IsDifferenceSet differenceCount
  decide

def complement7 : Finset (ZMod 7) := {2, 4, 5, 6}

theorem complement7_difference_set : IsDifferenceSet complement7 4 2 := by
  have complement : block7ᶜ = complement7 := by decide
  have h := (cyclic_difference_set_compl (by decide : 2 ≤ 7) block7_difference_set).2
  rwa [complement] at h

theorem complement7_difference_two :
    ((complement7 ×ˢ complement7).filter (fun p => p.1 - p.2 = 2)) = {(4, 2), (6, 4)} := by
  decide

theorem complement7_translated_blocks :
    (5 : ZMod 7) +ᵥ complement7 = {0, 2, 3, 4} ∧
    (3 : ZMod 7) +ᵥ complement7 = {0, 1, 2, 5} := by
  decide

/-- The two concrete translated blocks exhaust the blocks through the indicated points. -/
theorem complement7_through_two_zero :
    (development complement7).filter (fun B => 2 ∈ B ∧ 0 ∈ B) = {{0, 2, 3, 4}, {0, 1, 2, 5}} := by
  have design := (development_is_symmetric_design complement7_difference_set (by decide) (by decide)).1
  have count := design.pair_degree 2 0 (by decide)
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro B hB
    rw [Finset.mem_insert, Finset.mem_singleton] at hB
    rcases hB with hB | hB
    · rw [hB, ← complement7_translated_blocks.1]
      exact Finset.mem_filter.mpr ⟨translate_mem complement7 5, by decide⟩
    · rw [hB, ← complement7_translated_blocks.2]
      exact Finset.mem_filter.mpr ⟨translate_mem complement7 3, by decide⟩
  · rw [count]
    decide

theorem mod7_counterexample_ordered_pairs :
    (let A : Finset (ZMod 7) := {0, 1, 2}; (A ×ˢ A).filter (fun p => p.1 - p.2 = 1)) =
      {(1, 0), (2, 1)} := by
  decide

/-- The parameter equation does not detect these two ordered pairs of difference 1. -/
theorem mod7_parameter_counterexample :
    (3 : ℕ) * (3 - 1) = 1 * (7 - 1) ∧
    differenceCount ({0, 1, 2} : Finset (ZMod 7)) 1 = 2 ∧
    ¬ IsDifferenceSet ({0, 1, 2} : Finset (ZMod 7)) 3 1 := by
  have observed : differenceCount ({0, 1, 2} : Finset (ZMod 7)) 1 = 2 := by decide
  refine ⟨by decide, observed, ?_⟩
  intro h
  exact (by decide : (2 : ℕ) ≠ 1) (observed.symm.trans (h.2 1 (by decide)))

def even8 : Finset (ZMod 8) := {0, 2, 4, 6}

theorem even8_shifts (s : ZMod 8) :
    s +ᵥ even8 = if s.val % 2 = 0 then even8 else {1, 3, 5, 7} := by
  fin_cases s <;> decide

theorem even8_periodic_example :
    development even8 = {even8, {1, 3, 5, 7}} ∧
    (development even8).card = 2 ∧
    differenceCount even8 1 = 0 ∧ differenceCount even8 2 = 4 := by
  unfold development differenceCount
  decide

/-- Applying the two indicated unit multipliers preserves the difference set parameters. -/
theorem block7_scaled_difference_sets :
    IsDifferenceSet (block7.image fun a => 2 * a) 3 1 ∧
      IsDifferenceSet (block7.image fun a => -a) 3 1 := by
  have twoUnit : IsUnit (2 : ZMod 7) := ⟨⟨2, 4, by decide, by decide⟩, rfl⟩
  have negUnit : IsUnit (-1 : ZMod 7) := ⟨⟨-1, -1, by decide, by decide⟩, rfl⟩
  exact ⟨by simpa using cyclic_difference_set_mul_add block7_difference_set 2 twoUnit 0,
    by simpa using cyclic_difference_set_mul_add block7_difference_set (-1) negUnit 0⟩

theorem block7_double_translate : (block7.image fun a => 2 * a) = (6 : ZMod 7) +ᵥ block7 := by
  decide

theorem block7_negative_candidates (s : ZMod 7) :
    0 ∈ s +ᵥ block7 ↔ s ∈ ({0, 6, 4} : Finset (ZMod 7)) := by
  fin_cases s <;> decide

theorem block7_negative_not_translate (s : ZMod 7) : (block7.image fun a => -a) ≠ s +ᵥ block7 := by
  intro equal
  have h0 : (0 : ZMod 7) ∈ s +ᵥ block7 := by
    rw [← equal]
    decide
  have candidate := (block7_negative_candidates s).mp h0
  rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at candidate
  rcases candidate with rfl | rfl | rfl <;> exact (by decide : _ ≠ _) equal

/-- An index labels the point reached from 2 by repeatedly adding 3. -/
def new_cyclic_coordinates : ZMod 7 ≃ ZMod 7 where
  toFun i := 2 + 3 * i
  invFun x := 5 * (x - 2)
  left_inv := by intro i; fin_cases i <;> decide
  right_inv := by intro x; fin_cases x <;> decide

theorem new_cyclic_coordinates_step (i : ZMod 7) :
    new_cyclic_coordinates 0 = 2 ∧
    new_cyclic_coordinates (i + 1) = new_cyclic_coordinates i + 3 := by
  constructor
  · decide
  · change (2 : ZMod 7) + 3 * (i + 1) = (2 + 3 * i) + 3
    simp only [mul_add, mul_one, add_assoc]

/-- The actual block is translated by four before changing to the new labels. -/
def recovered_block7 : Finset (ZMod 7) :=
  ((4 : ZMod 7) +ᵥ block7).map new_cyclic_coordinates.symm.toEmbedding

theorem recovered_block7_original_block : (4 : ZMod 7) +ᵥ block7 = {4, 5, 0} := by
  decide

theorem recovered_block7_labels : recovered_block7 = {1, 3, 4} := by
  decide

theorem recovered_block7_difference_rows :
    ((recovered_block7.erase 1).image fun b => 1 - b) = {5, 4} ∧
    ((recovered_block7.erase 3).image fun b => 3 - b) = {2, 6} ∧
    ((recovered_block7.erase 4).image fun b => 4 - b) = {3, 1} := by
  decide

theorem recovered_block7_difference_set : IsDifferenceSet recovered_block7 3 1 := by
  unfold IsDifferenceSet differenceCount
  decide

end MathLibrary.Combinatorics.DifferenceSets.WorkedExamples
