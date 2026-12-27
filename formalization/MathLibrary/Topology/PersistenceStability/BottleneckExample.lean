import MathLibrary.Topology.PersistenceStability.BottleneckDistance
import Mathlib.Tactic.NormNum

/-!
# A sharp bottleneck triangle for two singleton barcodes and an empty barcode
-/

set_option autoImplicit false
set_option warningAsError true

namespace MathLibrary.Topology.PersistenceStability.BottleneckExample

private def interval_zero_eight : Interval where
  birth := 0
  death := ((8 : ℝ) : WithTop ℝ)
  nonempty := WithTop.coe_lt_coe.mpr (by norm_num)

private def interval_one_seven : Interval where
  birth := 1
  death := ((7 : ℝ) : WithTop ℝ)
  nonempty := WithTop.coe_lt_coe.mpr (by norm_num)

/-- The singleton barcode containing the interval from zero to eight. -/
def first_barcode : Unit → Interval := fun _ => interval_zero_eight

/-- The singleton barcode containing the interval from one to seven. -/
def second_barcode : Unit → Interval := fun _ => interval_one_seven

/-- The barcode with no labels. -/
def empty_barcode : Empty → Interval := Empty.elim

/-- Match the unique bar of the first barcode to the unique bar of the second. -/
def first_matching : PartialMatching Unit Unit where
  pairs _ _ := True
  left_unique := by
    intro _ _ _ _ _
    exact Subsingleton.elim _ _
  right_unique := by
    intro _ _ _ _ _
    exact Subsingleton.elim _ _

/-- Discard the second barcode's unique bar. -/
def second_matching : PartialMatching Unit Empty :=
  PartialMatching.empty

private theorem finite_pair_cost :
    (first_barcode ()).pairCost (second_barcode ()) = ((1 : ℝ) : WithTop ℝ) := by
  exact congrArg (fun x : ℝ => (x : WithTop ℝ))
    (show max |(0 : ℝ) - 1| |(8 : ℝ) - 7| = 1 by norm_num)

private theorem first_diagonal_cost :
    (first_barcode ()).diagonalCost = ((4 : ℝ) : WithTop ℝ) := by
  exact congrArg (fun x : ℝ => (x : WithTop ℝ)) (show (8 - 0 : ℝ) / 2 = 4 by norm_num)

private theorem second_diagonal_cost :
    (second_barcode ()).diagonalCost = ((3 : ℝ) : WithTop ℝ) := by
  exact congrArg (fun x : ℝ => (x : WithTop ℝ)) (show (7 - 1 : ℝ) / 2 = 3 by norm_num)

private theorem total_cost_ge_of_budgets {ι κ : Type*} [Fintype ι] [Fintype κ]
    (M : PartialMatching ι κ) (A : ι → Interval) (B : κ → Interval) {c : ℝ}
    (lower : ∀ ε : ℝ, M.WithinBudget A B ε → c ≤ ε) :
    (c : WithTop ℝ) ≤ M.totalCost A B := by
  cases h : M.totalCost A B using WithTop.recTopCoe with
  | top => exact le_top
  | coe ε =>
      exact WithTop.coe_le_coe.mpr (lower ε ((M.totalCost_le_iff A B ε).mp h.le))

/-- Pairing the two singleton bars gives a total cost of one.

Math Workspace anchor: h-d20eee2f7ee78822 -/
theorem first_second_paired_cost (M : PartialMatching Unit Unit) (paired : M.pairs () ()) :
    M.totalCost first_barcode second_barcode = ((1 : ℝ) : WithTop ℝ) := by
  apply le_antisymm
  · apply (M.totalCost_le_iff first_barcode second_barcode 1).mpr
    refine ⟨by norm_num, ?_, ?_, ?_⟩
    · intro i j _
      cases i
      cases j
      exact finite_pair_cost.le
    · intro i not_paired
      cases i
      exact (not_paired ⟨(), paired⟩).elim
    · intro j not_paired
      cases j
      exact (not_paired ⟨(), paired⟩).elim
  · apply total_cost_ge_of_budgets
    intro ε budget
    have bound := budget.matched paired
    rw [finite_pair_cost] at bound
    exact WithTop.coe_le_coe.mp bound

/-- Leaving both singleton bars unmatched costs the larger half-length, four.

Math Workspace anchor: h-d20eee2f7ee78822 -/
theorem first_second_unpaired_cost (M : PartialMatching Unit Unit) (unpaired : ¬ M.pairs () ()) :
    M.totalCost first_barcode second_barcode = ((4 : ℝ) : WithTop ℝ) := by
  have left_absent : ¬ ∃ j, M.pairs () j := by
    rintro ⟨⟨⟩, paired⟩
    exact unpaired paired
  apply le_antisymm
  · apply (M.totalCost_le_iff first_barcode second_barcode 4).mpr
    refine ⟨by norm_num, ?_, ?_, ?_⟩
    · intro i j paired
      cases i
      cases j
      exact (unpaired paired).elim
    · intro i _
      cases i
      exact first_diagonal_cost.le
    · intro j _
      cases j
      rw [second_diagonal_cost]
      exact WithTop.coe_le_coe.mpr (by norm_num)
  · apply total_cost_ge_of_budgets
    intro ε budget
    have bound := budget.left_unmatched () left_absent
    rw [first_diagonal_cost] at bound
    exact WithTop.coe_le_coe.mp bound

private theorem singleton_to_empty_cost (A : Unit → Interval) (M : PartialMatching Unit Empty)
    {c : ℝ} (nonnegative : 0 ≤ c) (diagonal : (A ()).diagonalCost = (c : WithTop ℝ)) :
    M.totalCost A empty_barcode = (c : WithTop ℝ) := by
  apply le_antisymm
  · apply (M.totalCost_le_iff A empty_barcode c).mpr
    refine ⟨nonnegative, ?_, ?_, ?_⟩
    · intro _ j
      exact j.elim
    · intro i _
      cases i
      exact diagonal.le
    · intro j
      exact j.elim
  · apply total_cost_ge_of_budgets
    intro ε budget
    have absent : ¬ ∃ j, M.pairs () j := by
      rintro ⟨j, _⟩
      exact j.elim
    have bound := budget.left_unmatched () absent
    rw [diagonal] at bound
    exact WithTop.coe_le_coe.mp bound

/-- The first matching is optimal because the sole alternative has cost four.

Math Workspace anchor: h-d20eee2f7ee78822 -/
theorem bottleneck_first_second :
    bottleneck first_barcode second_barcode = ((1 : ℝ) : WithTop ℝ) := by
  apply le_antisymm
  · rw [← first_second_paired_cost first_matching trivial]
    exact bottleneck_le_totalCost first_barcode second_barcode first_matching
  · obtain ⟨M, realizes⟩ := exists_totalCost_eq_bottleneck first_barcode second_barcode
    rw [← realizes]
    by_cases paired : M.pairs () ()
    · rw [first_second_paired_cost M paired]
    · rw [first_second_unpaired_cost M paired]
      exact WithTop.coe_le_coe.mpr (by norm_num)

/-- The second bar's half-length gives its distance to the empty barcode.

Math Workspace anchor: h-d20eee2f7ee78822 -/
theorem bottleneck_second_empty :
    bottleneck second_barcode empty_barcode = ((3 : ℝ) : WithTop ℝ) := by
  obtain ⟨M, realizes⟩ := exists_totalCost_eq_bottleneck second_barcode empty_barcode
  rw [← realizes]
  exact singleton_to_empty_cost second_barcode M (by norm_num) second_diagonal_cost

/-- The first bar's half-length gives its distance to the empty barcode.

Math Workspace anchor: h-d20eee2f7ee78822 -/
theorem bottleneck_first_empty :
    bottleneck first_barcode empty_barcode = ((4 : ℝ) : WithTop ℝ) := by
  obtain ⟨M, realizes⟩ := exists_totalCost_eq_bottleneck first_barcode empty_barcode
  rw [← realizes]
  exact singleton_to_empty_cost first_barcode M (by norm_num) first_diagonal_cost

/-- The two specific matchings compose to a discard and attain the triangle bound.

Math Workspace anchor: h-d20eee2f7ee78822 -/
theorem composed_matching_sharp :
    (¬ ∃ j, (first_matching.trans second_matching).pairs () j) ∧
    (first_matching.trans second_matching).totalCost first_barcode empty_barcode =
      ((1 + 3 : ℝ) : WithTop ℝ) ∧
    (first_matching.trans second_matching).totalCost first_barcode empty_barcode =
      bottleneck first_barcode second_barcode + bottleneck second_barcode empty_barcode := by
  have first_cost := first_second_paired_cost first_matching trivial
  have second_cost := singleton_to_empty_cost second_barcode second_matching
    (by norm_num) second_diagonal_cost
  have first_budget := (first_matching.totalCost_le_iff first_barcode second_barcode 1).mp
    first_cost.le
  have second_budget := (second_matching.totalCost_le_iff second_barcode empty_barcode 3).mp
    second_cost.le
  have upper := ((first_matching.trans second_matching).totalCost_le_iff
    first_barcode empty_barcode (1 + 3)).mpr (first_budget.trans second_budget)
  have lower : ((1 + 3 : ℝ) : WithTop ℝ) ≤
      (first_matching.trans second_matching).totalCost first_barcode empty_barcode := by
    have distance_le := bottleneck_le_totalCost first_barcode empty_barcode
      (first_matching.trans second_matching)
    rw [bottleneck_first_empty] at distance_le
    have sum : (1 + 3 : ℝ) = 4 := by norm_num
    rw [sum]
    exact distance_le
  have sharp := le_antisymm upper lower
  refine ⟨?_, sharp, ?_⟩
  · rintro ⟨j, _⟩
    exact j.elim
  · rw [sharp, bottleneck_first_second, bottleneck_second_empty, WithTop.coe_add]

end MathLibrary.Topology.PersistenceStability.BottleneckExample
