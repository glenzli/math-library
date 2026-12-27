import MathLibrary.Combinatorics.IntervalOrders.UnboundedDimension.EndpointIntervals
import Mathlib.Tactic.NormNum

namespace MathLibrary.Combinatorics.IntervalOrders.EndpointExercises

open MathLibrary.Combinatorics.OrderDimension

namespace Touching

/-- The two distinct points in the exercise. -/
inductive Point
  | x | y
  deriving DecidableEq

open Point

instance : PartialOrder Point where
  le := Eq
  le_refl _ := rfl
  le_trans _ _ _ := Eq.trans
  le_antisymm _ _ h _ := h

@[simp] theorem le_iff_eq {p q : Point} : p ≤ q ↔ p = q := Iff.rfl

theorem incomparable : Incomparable x y := by
  simp [Incomparable]

private theorem not_lt (p q : Point) : ¬ p < q := by
  intro h
  exact h.not_ge (le_iff_eq.mpr (le_iff_eq.mp h.le).symm)

private def rank : Point → ℕ
  | y => 0
  | x => 1

private theorem rank_injective : Function.Injective rank := by
  intro p q equal
  cases p <;> cases q <;> simp_all [rank]

/-- A linear extension of the two-point antichain that puts y before x. -/
def reverseOrder : ExtensionOrder Point where
  rel p q := rank p ≤ rank q
  extends_le h := (congrArg rank (le_iff_eq.mp h)).le
  trans := Nat.le_trans
  antisymm h h' := rank_injective (Nat.le_antisymm h h')
  total p q := Nat.le_total (rank p) (rank q)

theorem legal_reverse : reverseOrder.Reverses x y := by
  change rank y ≤ rank x ∧ ¬ rank x ≤ rank y
  decide

/-- The original closed intervals [0,1] and [1,2]. -/
noncomputable def original : IntervalModel Point where
  left
    | x => 0
    | y => 1
  right
    | x => 1
    | y => 2
  valid := by
    intro p
    cases p <;> norm_num
  lt_iff := by
    intro p q
    constructor
    · intro h
      exact (not_lt p q h).elim
    · cases p <;> cases q <;> norm_num

/-- The order of the new endpoints is left x, left y, right x, right y. -/
noncomputable def renumbered : IntervalModel Point where
  left
    | x => 1
    | y => 2
  right
    | x => 3
    | y => 4
  valid := by
    intro p
    cases p <;> norm_num
  lt_iff := by
    intro p q
    constructor
    · intro h
      exact (not_lt p q h).elim
    · cases p <;> cases q <;> norm_num

def closedInterval (model : IntervalModel Point) (p : Point) : Set ℝ :=
  Set.Icc (model.left p) (model.right p)

theorem original_intervals : closedInterval original x = Set.Icc (0 : ℝ) 1 ∧
    closedInterval original y = Set.Icc (1 : ℝ) 2 :=
  ⟨rfl, rfl⟩

theorem original_touch :
    closedInterval original x ∩ closedInterval original y = ({1} : Set ℝ) := by
  ext p
  change ((0 ≤ p ∧ p ≤ 1) ∧ (1 ≤ p ∧ p ≤ 2)) ↔ p = 1
  constructor
  · rintro ⟨⟨_, left⟩, ⟨right, _⟩⟩
    exact le_antisymm left right
  · rintro rfl
    norm_num

/-- All original choices put the representative of x at or before that of y. -/
theorem original_cannot_reverse {px py : ℝ}
    (hx : px ∈ closedInterval original x) (hy : py ∈ closedInterval original y) :
    px ≤ 1 ∧ 1 ≤ py ∧ ¬ py < px := by
  have upper : px ≤ 1 := hx.2
  have lower : 1 ≤ py := hy.1
  exact ⟨upper, lower, not_lt_of_ge (upper.trans lower)⟩

/-- At the shared coordinate, numbering gives the left endpoint priority. -/
theorem endpoint_numbering :
    original.left x < original.left y ∧ original.left y = original.right x ∧
    original.right x < original.right y ∧
    (renumbered.left x, renumbered.left y, renumbered.right x, renumbered.right y) = (1, 2, 3, 4) := by
  refine ⟨?_, rfl, ?_, rfl⟩ <;> norm_num [original]

theorem renumbered_intervals : closedInterval renumbered x = Set.Icc (1 : ℝ) 3 ∧
    closedInterval renumbered y = Set.Icc (2 : ℝ) 4 :=
  ⟨rfl, rfl⟩

/-- The chosen representatives lie in the new intervals and put y strictly before x. -/
theorem renumbered_witness :
    (9 / 4 : ℝ) ∈ closedInterval renumbered y ∧
    (11 / 4 : ℝ) ∈ closedInterval renumbered x ∧ (9 / 4 : ℝ) < 11 / 4 := by
  norm_num [closedInterval, renumbered, Set.mem_Icc]

end Touching

namespace Bounds

/-- The least endpoint count strictly exceeding the double-exponential estimate at d. -/
def endpointThreshold (d : ℕ) : ℕ :=
  2 ^ (2 ^ d) + 1

private theorem monotone_estimate {k d : ℕ} (bound : k ≤ d) :
    (2 : ℕ) ^ (2 ^ k) ≤ 2 ^ (2 ^ d) :=
  pow_le_pow_right' (by decide) (pow_le_pow_right' (by decide) bound)

/-- Every realizer with this exact number of endpoints has more than d extensions. -/
theorem threshold_realizer_lower_bound {d k : ℕ}
    {family : Fin k → ExtensionOrder (EndpointInterval (endpointThreshold d))}
    (realizes : Realizes family) : d < k := by
  by_contra atMost
  have impossible := (endpoint_le_double_power realizes).trans
    (monotone_estimate (Nat.le_of_not_gt atMost))
  exact Nat.not_succ_le_self _ impossible

/-- The independent estimate excludes one or two extensions when there are 17 endpoints. -/
theorem endpoint17_realizer_lower_bound {k : ℕ}
    {family : Fin k → ExtensionOrder (EndpointInterval 17)}
    (realizes : Realizes family) : 3 ≤ k :=
  threshold_realizer_lower_bound (d := 2) realizes

/-- For positive d the textbook endpoint count satisfies the finite construction's size condition. -/
theorem threshold_at_least_four {d : ℕ} (positive : 0 < d) : 4 ≤ endpointThreshold d := by
  have bound := monotone_estimate (k := 1) (d := d) positive
  norm_num at bound
  exact bound.trans (Nat.le_succ _)

/-- The least positive realizer size at the textbook endpoint count is strictly greater than d. -/
theorem threshold_dimension_lower_bound {d : ℕ} (positive : 0 < d) :
    ∃ m : ℕ, IsLeast
        {k : ℕ | 0 < k ∧ ∃ family : Fin k → ExtensionOrder (EndpointInterval (endpointThreshold d)),
          Realizes family} m ∧ d < m := by
  obtain ⟨m, least, _⟩ := endpoint_order_dimension _ (threshold_at_least_four positive)
  obtain ⟨_, ⟨family, realizes⟩⟩ := least.1
  exact ⟨m, least, threshold_realizer_lower_bound realizes⟩

theorem endpoint17_dimension_lower_bound :
    ∃ m : ℕ, IsLeast
        {k : ℕ | 0 < k ∧ ∃ family : Fin k → ExtensionOrder (EndpointInterval 17), Realizes family} m ∧
      3 ≤ m :=
  threshold_dimension_lower_bound (d := 2) (by decide)

end Bounds

end MathLibrary.Combinatorics.IntervalOrders.EndpointExercises
