import MathLibrary.Topology.PersistenceStability.BottleneckDistance
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Exact bottleneck cost for the two square intervals

The input to the calculation is one interval per square, with endpoints
equal to the side length and the diagonal length.
-/

set_option autoImplicit false
set_option warningAsError true

namespace MathLibrary.Topology.Persistence.Stability

open PersistenceStability

/-- A singleton barcode whose endpoints are the positive side length and its diagonal length.

Math Workspace anchor: h-323bace5dc33a385 -/
noncomputable def square_interval_barcode (c : ℝ) (hc : 0 < c) : Unit → Interval :=
  fun _ => ⟨c, ((c * Real.sqrt 2 : ℝ) : WithTop ℝ), WithTop.coe_lt_coe.mpr
    (by simpa only [mul_one] using mul_lt_mul_of_pos_left Real.one_lt_sqrt_two hc)⟩

@[simp]
theorem square_interval_birth (c : ℝ) (hc : 0 < c) (i : Unit) :
    (square_interval_barcode c hc i).birth = c :=
  rfl

@[simp]
theorem square_interval_death (c : ℝ) (hc : 0 < c) (i : Unit) :
    (square_interval_barcode c hc i).death = ((c * Real.sqrt 2 : ℝ) : WithTop ℝ) :=
  rfl

/-- Match the sole interval from each barcode. -/
def square_pair_matching : PartialMatching Unit Unit where
  pairs _ _ := True
  left_unique := by
    intro _ _ _ _ _
    exact Subsingleton.elim _ _
  right_unique := by
    intro _ _ _ _ _
    exact Subsingleton.elim _ _

private theorem finite_pair_cost :
    (square_interval_barcode 1 (by norm_num) ()).pairCost
      (square_interval_barcode (11 / 10) (by norm_num) ()) =
      ((Real.sqrt 2 / 10 : ℝ) : WithTop ℝ) := by
  change ((max |(1 : ℝ) - 11 / 10| |1 * Real.sqrt 2 - (11 / 10) * Real.sqrt 2| : ℝ) : WithTop ℝ) =
    ((Real.sqrt 2 / 10 : ℝ) : WithTop ℝ)
  apply congrArg (fun x : ℝ => (x : WithTop ℝ))
  have birth_diff : (1 : ℝ) - 11 / 10 = -(1 / 10) := by norm_num
  have death_diff : (1 : ℝ) * Real.sqrt 2 - (11 / 10) * Real.sqrt 2 =
      -(Real.sqrt 2 / 10) := by ring
  rw [birth_diff, death_diff]
  simp only [abs_neg]
  have birth_nonnegative : 0 ≤ (1 / 10 : ℝ) := by norm_num
  have positive_ten : (0 : ℝ) < 10 := by norm_num
  have death_nonnegative : 0 ≤ Real.sqrt 2 / 10 :=
    div_nonneg (Real.sqrt_nonneg _) positive_ten.le
  rw [abs_of_nonneg birth_nonnegative, abs_of_nonneg death_nonnegative]
  exact max_eq_right
    ((div_le_div_iff_of_pos_right positive_ten).mpr Real.one_lt_sqrt_two.le)

private theorem small_diagonal_cost :
    (square_interval_barcode 1 (by norm_num) ()).diagonalCost =
      (((Real.sqrt 2 - 1) / 2 : ℝ) : WithTop ℝ) :=
  congrArg (fun x : ℝ => (x : WithTop ℝ))
    (show (1 * Real.sqrt 2 - 1) / 2 = (Real.sqrt 2 - 1) / 2 by ring)

private theorem large_diagonal_cost :
    (square_interval_barcode (11 / 10) (by norm_num) ()).diagonalCost =
      ((11 * (Real.sqrt 2 - 1) / 20 : ℝ) : WithTop ℝ) :=
  congrArg (fun x : ℝ => (x : WithTop ℝ))
    (show ((11 / 10) * Real.sqrt 2 - 11 / 10) / 2 = 11 * (Real.sqrt 2 - 1) / 20 by ring)

private theorem total_cost_eq_of_budgets (M : PartialMatching Unit Unit) (A B : Unit → Interval)
    {c : ℝ} (budget : M.WithinBudget A B c)
    (lower : ∀ ε, M.WithinBudget A B ε → c ≤ ε) :
    M.totalCost A B = (c : WithTop ℝ) := by
  refine le_antisymm ((M.totalCost_le_iff A B c).mpr budget) ?_
  cases h : M.totalCost A B using WithTop.recTopCoe with
  | top => exact le_top
  | coe ε =>
      exact WithTop.coe_le_coe.mpr (lower ε ((M.totalCost_le_iff A B ε).mp h.le))

/-- Pairing the singleton bars costs the difference of the two diagonal lengths.

Math Workspace anchor: h-323bace5dc33a385 -/
theorem square_paired_matching_cost (M : PartialMatching Unit Unit) (paired : M.pairs () ()) :
    M.totalCost (square_interval_barcode 1 (by norm_num))
      (square_interval_barcode (11 / 10) (by norm_num)) =
      ((Real.sqrt 2 / 10 : ℝ) : WithTop ℝ) := by
  apply total_cost_eq_of_budgets
  · refine ⟨div_nonneg (Real.sqrt_nonneg _) (by norm_num), ?_, ?_, ?_⟩
    · intro i j _
      cases i
      cases j
      exact finite_pair_cost.le
    · intro i absent
      cases i
      exact (absent ⟨(), paired⟩).elim
    · intro j absent
      cases j
      exact (absent ⟨(), paired⟩).elim
  · intro ε budget
    have cost := budget.matched paired
    rw [finite_pair_cost] at cost
    exact WithTop.coe_le_coe.mp cost

/-- Discarding the singleton bars costs the half-length of the larger one.

Math Workspace anchor: h-323bace5dc33a385 -/
theorem square_discarded_matching_cost (M : PartialMatching Unit Unit) (unpaired : ¬ M.pairs () ()) :
    M.totalCost (square_interval_barcode 1 (by norm_num))
      (square_interval_barcode (11 / 10) (by norm_num)) =
      ((11 * (Real.sqrt 2 - 1) / 20 : ℝ) : WithTop ℝ) := by
  have larger_nonnegative : 0 ≤ 11 * (Real.sqrt 2 - 1) / 20 := by
    linarith [Real.one_lt_sqrt_two]
  have half_length_order : (Real.sqrt 2 - 1) / 2 ≤ 11 * (Real.sqrt 2 - 1) / 20 := by
    linarith [Real.one_lt_sqrt_two]
  have right_absent : ¬ ∃ i, M.pairs i () := by
    rintro ⟨⟨⟩, paired⟩
    exact unpaired paired
  apply total_cost_eq_of_budgets
  · refine ⟨larger_nonnegative, ?_, ?_, ?_⟩
    · intro i j paired
      cases i
      cases j
      exact (unpaired paired).elim
    · intro i _
      cases i
      rw [small_diagonal_cost]
      exact WithTop.coe_le_coe.mpr half_length_order
    · intro j _
      cases j
      exact large_diagonal_cost.le
  · intro ε budget
    have cost := budget.right_unmatched () right_absent
    rw [large_diagonal_cost] at cost
    exact WithTop.coe_le_coe.mp cost

/-- Pairing the finite intervals is strictly cheaper than discarding them.

Math Workspace anchor: h-323bace5dc33a385 -/
theorem square_pair_cost_lt_discard_cost :
    Real.sqrt 2 / 10 < 11 * (Real.sqrt 2 - 1) / 20 := by
  have lower : (11 / 9 : ℝ) < Real.sqrt 2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  linarith

/-- For the two given square intervals the bottleneck minimum is attained by pairing.

Math Workspace anchor: h-323bace5dc33a385 -/
theorem square_interval_bottleneck :
    bottleneck (square_interval_barcode 1 (by norm_num))
      (square_interval_barcode (11 / 10) (by norm_num)) =
      ((Real.sqrt 2 / 10 : ℝ) : WithTop ℝ) := by
  apply le_antisymm
  · rw [← square_paired_matching_cost square_pair_matching trivial]
    exact bottleneck_le_totalCost _ _ square_pair_matching
  · obtain ⟨M, realizes⟩ := exists_totalCost_eq_bottleneck
      (square_interval_barcode 1 (by norm_num)) (square_interval_barcode (11 / 10) (by norm_num))
    rw [← realizes]
    by_cases paired : M.pairs () ()
    · rw [square_paired_matching_cost M paired]
    · rw [square_discarded_matching_cost M paired]
      exact WithTop.coe_le_coe.mpr square_pair_cost_lt_discard_cost.le

end MathLibrary.Topology.Persistence.Stability
