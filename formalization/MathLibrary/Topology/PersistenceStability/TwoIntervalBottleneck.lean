import MathLibrary.Topology.PersistenceStability.BottleneckDistance
import Mathlib.Tactic.NormNum

/-!
# Bottleneck distance with one infinite and one finite bar

Each barcode has two labels, with the infinite bar at `false` and the finite
bar at `true`. At finite cost the infinite bars have to match. The surviving
choices concern the pair of finite bars.
-/

set_option autoImplicit false
set_option warningAsError true

namespace MathLibrary.Topology.PersistenceStability

/-- The barcode with intervals from zero to infinity and from zero to `a`. -/
def two_interval_barcode (a : ℝ) (ha : 0 < a) : Bool → Interval
  | false => ⟨0, ⊤, WithTop.coe_lt_top (0 : ℝ)⟩
  | true => ⟨0, (a : WithTop ℝ), WithTop.coe_lt_coe.mpr ha⟩

@[simp]
theorem two_interval_birth (a : ℝ) (ha : 0 < a) (i : Bool) :
    (two_interval_barcode a ha i).birth = 0 := by
  cases i <;> rfl

@[simp]
theorem two_interval_death_false (a : ℝ) (ha : 0 < a) :
    (two_interval_barcode a ha false).death = ⊤ :=
  rfl

@[simp]
theorem two_interval_death_true (a : ℝ) (ha : 0 < a) :
    (two_interval_barcode a ha true).death = (a : WithTop ℝ) :=
  rfl

/-- Pair like labels on the two sides. -/
def two_interval_pair_both : PartialMatching Bool Bool where
  pairs i j := i = j
  left_unique := by
    intro _ _ _ h h'
    exact h.trans h'.symm
  right_unique := by
    intro _ _ _ h h'
    exact h.symm.trans h'

/-- Pair the infinite bars and send both finite bars to the diagonal. -/
def two_interval_keep_infinite : PartialMatching Bool Bool where
  pairs i j := i = false ∧ j = false
  left_unique := by
    intro _ _ _ h h'
    exact h.1.trans h'.1.symm
  right_unique := by
    intro _ _ _ h h'
    exact h.2.trans h'.2.symm

private theorem infinite_pair_cost {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (two_interval_barcode a ha false).pairCost (two_interval_barcode b hb false) =
      ((0 : ℝ) : WithTop ℝ) := by
  change ((|(0 : ℝ) - 0| : ℝ) : WithTop ℝ) = ((0 : ℝ) : WithTop ℝ)
  simp

private theorem finite_pair_cost {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (two_interval_barcode a ha true).pairCost (two_interval_barcode b hb true) =
      ((|a - b| : ℝ) : WithTop ℝ) := by
  change ((max |(0 : ℝ) - 0| |a - b| : ℝ) : WithTop ℝ) = ((|a - b| : ℝ) : WithTop ℝ)
  simp

private theorem finite_diagonal_cost {a : ℝ} (ha : 0 < a) :
    (two_interval_barcode a ha true).diagonalCost = ((a / 2 : ℝ) : WithTop ℝ) := by
  change (((a - 0) / 2 : ℝ) : WithTop ℝ) = ((a / 2 : ℝ) : WithTop ℝ)
  rw [sub_zero]

private theorem infinite_pair_forced {a b ε : ℝ} {ha : 0 < a} {hb : 0 < b}
    {M : PartialMatching Bool Bool}
    (budget : M.WithinBudget (two_interval_barcode a ha) (two_interval_barcode b hb) ε) :
    M.pairs false false := by
  obtain ⟨j, matched, infinite⟩ := budget.match_infinite_left false rfl
  cases j with
  | false => exact matched
  | true => simp at infinite

private theorem finite_pair_lower {a b ε : ℝ} {ha : 0 < a} {hb : 0 < b}
    {M : PartialMatching Bool Bool}
    (budget : M.WithinBudget (two_interval_barcode a ha) (two_interval_barcode b hb) ε)
    (paired : M.pairs true true) : |a - b| ≤ ε := by
  have bound := budget.matched paired
  rw [finite_pair_cost] at bound
  exact WithTop.coe_le_coe.mp bound

private theorem finite_diagonal_lower {a b ε : ℝ} {ha : 0 < a} {hb : 0 < b}
    {M : PartialMatching Bool Bool}
    (budget : M.WithinBudget (two_interval_barcode a ha) (two_interval_barcode b hb) ε)
    (unpaired : ¬ M.pairs true true) : max a b / 2 ≤ ε := by
  have infinite := infinite_pair_forced budget
  have left_absent : ¬ ∃ j, M.pairs true j := by
    rintro ⟨j, paired⟩
    cases j with
    | false => exact Bool.noConfusion (M.left_unique infinite paired)
    | true => exact unpaired paired
  have right_absent : ¬ ∃ i, M.pairs i true := by
    rintro ⟨i, paired⟩
    cases i with
    | false => exact Bool.noConfusion (M.right_unique infinite paired)
    | true => exact unpaired paired
  have left := budget.left_unmatched true left_absent
  have right := budget.right_unmatched true right_absent
  rw [finite_diagonal_cost] at left right
  rw [← max_div_div_right (by norm_num : 0 ≤ (2 : ℝ)) a b]
  exact max_le (WithTop.coe_le_coe.mp left) (WithTop.coe_le_coe.mp right)

private theorem total_cost_eq_of_budgets (M : PartialMatching Bool Bool) (A B : Bool → Interval)
    {c : ℝ} (budget : M.WithinBudget A B c)
    (lower : ∀ ε, M.WithinBudget A B ε → c ≤ ε) :
    M.totalCost A B = (c : WithTop ℝ) := by
  refine le_antisymm ((M.totalCost_le_iff A B c).mpr budget) ?_
  cases h : M.totalCost A B using WithTop.recTopCoe with
  | top => exact le_top
  | coe ε =>
      exact WithTop.coe_le_coe.mpr (lower ε ((M.totalCost_le_iff A B ε).mp h.le))

/-- Matching the finite bars charges their death-time difference.

Math Workspace anchor: h-aa03a8cd2aa3af58 -/
theorem two_interval_pair_both_cost (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    two_interval_pair_both.totalCost (two_interval_barcode a ha) (two_interval_barcode b hb) =
      ((|a - b| : ℝ) : WithTop ℝ) := by
  apply total_cost_eq_of_budgets
  · refine ⟨abs_nonneg _, ?_, ?_, ?_⟩
    · intro i j paired
      change i = j at paired
      subst j
      cases i with
      | false =>
          rw [infinite_pair_cost]
          exact WithTop.coe_le_coe.mpr (abs_nonneg _)
      | true => exact (finite_pair_cost ha hb).le
    · intro i absent
      exact (absent ⟨i, rfl⟩).elim
    · intro j absent
      exact (absent ⟨j, rfl⟩).elim
  · intro ε budget
    exact finite_pair_lower budget rfl

/-- Discarding the finite bars charges the larger of their two half-lengths.

Math Workspace anchor: h-aa03a8cd2aa3af58 -/
theorem two_interval_keep_infinite_cost (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    two_interval_keep_infinite.totalCost (two_interval_barcode a ha) (two_interval_barcode b hb) =
      ((max a b / 2 : ℝ) : WithTop ℝ) := by
  have positive_two : (0 : ℝ) < 2 := by norm_num
  have nonnegative : 0 ≤ max a b / 2 :=
    div_nonneg (ha.le.trans (le_max_left _ _)) positive_two.le
  apply total_cost_eq_of_budgets
  · refine ⟨nonnegative, ?_, ?_, ?_⟩
    · intro i j paired
      change i = false ∧ j = false at paired
      obtain ⟨rfl, rfl⟩ := paired
      rw [infinite_pair_cost]
      exact WithTop.coe_le_coe.mpr nonnegative
    · intro i absent
      cases i with
      | false => exact (absent ⟨false, ⟨rfl, rfl⟩⟩).elim
      | true =>
          rw [finite_diagonal_cost]
          exact WithTop.coe_le_coe.mpr ((div_le_div_iff_of_pos_right positive_two).mpr (le_max_left _ _))
    · intro j absent
      cases j with
      | false => exact (absent ⟨false, ⟨rfl, rfl⟩⟩).elim
      | true =>
          rw [finite_diagonal_cost]
          exact WithTop.coe_le_coe.mpr ((div_le_div_iff_of_pos_right positive_two).mpr (le_max_right _ _))
  · intro ε budget
    exact finite_diagonal_lower budget (fun paired => Bool.noConfusion paired.1)

/-- The better of the two finite-bar choices gives the exact bottleneck distance.

Math Workspace anchor: h-aa03a8cd2aa3af58 -/
theorem bottleneck_two_interval_barcodes (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    bottleneck (two_interval_barcode a ha) (two_interval_barcode b hb) =
      ((min |a - b| (max a b / 2) : ℝ) : WithTop ℝ) := by
  apply le_antisymm
  · rw [WithTop.coe_min]
    apply le_min
    · rw [← two_interval_pair_both_cost a b ha hb]
      exact bottleneck_le_totalCost _ _ two_interval_pair_both
    · rw [← two_interval_keep_infinite_cost a b ha hb]
      exact bottleneck_le_totalCost _ _ two_interval_keep_infinite
  · cases h : bottleneck (two_interval_barcode a ha) (two_interval_barcode b hb)
      using WithTop.recTopCoe with
    | top => exact le_top
    | coe ε =>
        obtain ⟨M, budget⟩ := (bottleneck_le_iff _ _ ε).mp h.le
        apply WithTop.coe_le_coe.mpr
        by_cases paired : M.pairs true true
        · exact (min_le_left _ _).trans (finite_pair_lower budget paired)
        · exact (min_le_right _ _).trans (finite_diagonal_lower budget paired)

/-- Exactness of the endpoint-difference bound is equivalent to preferring the finite pair.

Math Workspace anchor: h-aa03a8cd2aa3af58 -/
theorem bottleneck_two_intervals_eq_abs_iff (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    bottleneck (two_interval_barcode a ha) (two_interval_barcode b hb) =
      ((|a - b| : ℝ) : WithTop ℝ) ↔ |a - b| ≤ max a b / 2 := by
  rw [bottleneck_two_interval_barcodes, WithTop.coe_inj]
  constructor
  · intro h
    rw [← h]
    exact min_le_right _ _
  · exact min_eq_left

/-- At lengths four and five, the two candidate matchings cost one and five halves.

Math Workspace anchor: h-444c2634b7197ad4 -/
theorem two_interval_four_five_costs :
    two_interval_pair_both.totalCost (two_interval_barcode 4 (by norm_num))
      (two_interval_barcode 5 (by norm_num)) = ((1 : ℝ) : WithTop ℝ) ∧
    two_interval_keep_infinite.totalCost (two_interval_barcode 4 (by norm_num))
      (two_interval_barcode 5 (by norm_num)) = ((5 / 2 : ℝ) : WithTop ℝ) := by
  constructor
  · rw [two_interval_pair_both_cost]
    exact congrArg (fun x : ℝ => (x : WithTop ℝ)) (show |(4 : ℝ) - 5| = 1 by norm_num)
  · rw [two_interval_keep_infinite_cost]
    exact congrArg (fun x : ℝ => (x : WithTop ℝ))
      (show max (4 : ℝ) 5 / 2 = 5 / 2 by norm_num [max_def])

/-- The bottleneck distance for finite deaths four and five is one.

Math Workspace anchor: h-444c2634b7197ad4 -/
theorem bottleneck_four_five :
    bottleneck (two_interval_barcode 4 (by norm_num)) (two_interval_barcode 5 (by norm_num)) =
      ((1 : ℝ) : WithTop ℝ) := by
  rw [bottleneck_two_interval_barcodes]
  exact congrArg (fun x : ℝ => (x : WithTop ℝ))
    (show min |(4 : ℝ) - 5| (max 4 5 / 2) = 1 by norm_num [max_def, min_def])

end MathLibrary.Topology.PersistenceStability
