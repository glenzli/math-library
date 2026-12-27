import MathLibrary.Topology.PersistenceStability.BottleneckDistance
import MathLibrary.Topology.PersistenceStability.TwoPointRipsBarcode
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Bottleneck cost for the barcodes of a three-point line and its endpoints
-/

set_option autoImplicit false
set_option warningAsError true

namespace MathLibrary.Topology.Persistence.Stability

open PersistenceStability

private def infinite_bar : Interval :=
  ⟨0, ⊤, WithTop.coe_lt_top (0 : ℝ)⟩

private def unit_length_bar : Interval :=
  ⟨0, ((1 : ℝ) : WithTop ℝ), WithTop.coe_lt_coe.mpr (by norm_num)⟩

/-- One infinite bar and two distinct labels for the bar from zero to one. -/
def three_point_line_barcode : Fin 3 → Interval :=
  ![infinite_bar, unit_length_bar, unit_length_bar]

@[simp]
theorem three_point_line_birth (i : Fin 3) :
    (three_point_line_barcode i).birth = 0 := by
  fin_cases i <;> rfl

@[simp]
theorem three_point_line_death_zero :
    (three_point_line_barcode 0).death = ⊤ :=
  rfl

theorem three_point_line_death_of_ne_zero {i : Fin 3} (hi : i ≠ 0) :
    (three_point_line_barcode i).death = ((1 : ℝ) : WithTop ℝ) := by
  fin_cases i
  · exact (hi rfl).elim
  · rfl
  · rfl

/-- Pair the two infinite bars and send all finite bars to the diagonal. -/
def three_point_line_discard_matching : PartialMatching (Fin 3) (Fin 2) where
  pairs i j := i = 0 ∧ j = 0
  left_unique := by
    intro _ _ _ h h'
    exact h.1.trans h'.1.symm
  right_unique := by
    intro _ _ _ h h'
    exact h.2.trans h'.2.symm

private theorem left_diagonal_cost {i : Fin 3} (hi : i ≠ 0) :
    (three_point_line_barcode i).diagonalCost = ((1 / 2 : ℝ) : WithTop ℝ) := by
  unfold Interval.diagonalCost
  rw [three_point_line_death_of_ne_zero hi]
  change (((1 - (three_point_line_barcode i).birth) / 2 : ℝ) : WithTop ℝ) =
    ((1 / 2 : ℝ) : WithTop ℝ)
  rw [three_point_line_birth, sub_zero]

private theorem right_diagonal_cost :
    (twoPointBarcode 2 (by norm_num) 1).diagonalCost = ((1 : ℝ) : WithTop ℝ) := by
  exact congrArg (fun x : ℝ => (x : WithTop ℝ)) (show (2 - 0 : ℝ) / 2 = 1 by norm_num)

private theorem finite_pair_cost {i : Fin 3} (hi : i ≠ 0) :
    (three_point_line_barcode i).pairCost (twoPointBarcode 2 (by norm_num) 1) =
      ((1 : ℝ) : WithTop ℝ) := by
  unfold Interval.pairCost
  rw [three_point_line_death_of_ne_zero hi]
  change ((max |(three_point_line_barcode i).birth - 0| |(1 : ℝ) - 2| : ℝ) : WithTop ℝ) =
    ((1 : ℝ) : WithTop ℝ)
  rw [three_point_line_birth]
  exact congrArg (fun x : ℝ => (x : WithTop ℝ)) (show max |(0 : ℝ) - 0| |(1 : ℝ) - 2| = 1 by norm_num)

/-- Discarding the finite bars has budget one.

Math Workspace anchor: h-09a075916603b7f2 -/
theorem three_point_line_discard_within_budget :
    three_point_line_discard_matching.WithinBudget three_point_line_barcode
      (twoPointBarcode 2 (by norm_num)) 1 := by
  refine ⟨by norm_num, ?_, ?_, ?_⟩
  · intro i j paired
    change i = 0 ∧ j = 0 at paired
    obtain ⟨rfl, rfl⟩ := paired
    change ((|(0 : ℝ) - 0| : ℝ) : WithTop ℝ) ≤ ((1 : ℝ) : WithTop ℝ)
    exact WithTop.coe_le_coe.mpr (by norm_num)
  · intro i absent
    have finite : i ≠ 0 := fun zero => absent ⟨0, ⟨zero, rfl⟩⟩
    rw [left_diagonal_cost finite]
    exact WithTop.coe_le_coe.mpr (by norm_num)
  · intro j absent
    fin_cases j
    · exact (absent ⟨0, ⟨rfl, rfl⟩⟩).elim
    · exact right_diagonal_cost.le

/-- The right finite bar costs one whether paired to a left finite bar or discarded.

Math Workspace anchor: h-09a075916603b7f2 -/
theorem three_point_line_budget_lower {M : PartialMatching (Fin 3) (Fin 2)} {ε : ℝ}
    (budget : M.WithinBudget three_point_line_barcode (twoPointBarcode 2 (by norm_num)) ε) :
    1 ≤ ε := by
  by_cases paired : ∃ i, M.pairs i 1
  · obtain ⟨i, pair⟩ := paired
    have cost := budget.matched pair
    have finite : i ≠ 0 := by
      intro zero
      subst i
      have invalid : ((2 : ℝ) : WithTop ℝ) = ⊤ :=
        (Interval.top_iff_of_pairCost_le cost).mp rfl
      simp at invalid
    rw [finite_pair_cost finite] at cost
    exact WithTop.coe_le_coe.mp cost
  · have cost := budget.right_unmatched 1 paired
    rw [right_diagonal_cost] at cost
    exact WithTop.coe_le_coe.mp cost

/-- The actual minimum cost is one, with both copies of the short left bar retained as labels.

Math Workspace anchor: h-09a075916603b7f2 -/
theorem three_point_line_bottleneck :
    bottleneck three_point_line_barcode (twoPointBarcode 2 (by norm_num)) =
      ((1 : ℝ) : WithTop ℝ) := by
  apply le_antisymm
  · exact (bottleneck_le_iff _ _ 1).mpr
      ⟨three_point_line_discard_matching, three_point_line_discard_within_budget⟩
  · cases h : bottleneck three_point_line_barcode (twoPointBarcode 2 (by norm_num))
      using WithTop.recTopCoe with
    | top => exact le_top
    | coe ε =>
        obtain ⟨_, budget⟩ := (bottleneck_le_iff _ _ ε).mp h.le
        exact WithTop.coe_le_coe.mpr (three_point_line_budget_lower budget)

end MathLibrary.Topology.Persistence.Stability
