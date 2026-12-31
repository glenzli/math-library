import MathLibrary.CategoryTheory.TwoPointDistanceModules
import Mathlib.Order.CompleteLattice.Lemmas
import Mathlib.Tactic.NormNum

/-!
# Two-point cost composition

Rows are sources and columns are targets. A path pays its first cost in
the first table and its second cost in the second table.
-/

open scoped ENNReal

namespace MathLibrary.CategoryTheory.TwoPointMinPlus

open TwoPointDistanceModules

noncomputable section

def isolated_distance (x y : Bool) : ℝ≥0∞ := if x = y then 0 else ⊤

/-- The two-point space has zero diagonal and infinite off-diagonal distances.

Math Workspace anchor: h-04e93e111aadf901
-/
theorem isolated_distance_lawvere :
    (∀ x, isolated_distance x x = 0) ∧
    ∀ x y z, isolated_distance x z ≤ isolated_distance x y + isolated_distance y z := by
  constructor
  · intro x
    simp [isolated_distance]
  · intro x y z
    cases x <;> cases y <;> cases z <;> simp [isolated_distance]

/-- Every table is a module between the isolated two-point spaces.

Math Workspace anchor: h-04e93e111aadf901
-/
theorem isolated_table_is_module (cost : Bool → Bool → ℝ≥0∞) :
    IsDistanceModule isolated_distance isolated_distance cost := by
  unfold IsDistanceModule
  intro x' x y y'
  by_cases hx : x' = x
  · by_cases hy : y = y'
    · subst x'
      subst y'
      simp [isolated_distance]
    · simp [isolated_distance, hy]
  · simp [isolated_distance, hx]

def first_cost : Bool → Bool → ℝ≥0∞
  | false, false => 2
  | false, true => 5
  | true, false => ⊤
  | true, true => 1

def second_cost : Bool → Bool → ℝ≥0∞
  | false, false => 4
  | false, true => 0
  | true, false => 1
  | true, true => 3

def expected_cost : Bool → Bool → ℝ≥0∞
  | false, false => 6
  | false, true => 2
  | true, false => 2
  | true, true => 4

/-- The usual-order infimum of the costs of all routes across the middle space. -/
def compose_cost {X Y Z : Type*} (p : X → Y → ℝ≥0∞) (q : Y → Z → ℝ≥0∞)
    (x : X) (z : Z) : ℝ≥0∞ :=
  ⨅ y : Y, p x y + q y z

/-- With two middle points, the route infimum is the minimum of the two route costs.

Math Workspace anchor: h-04e93e111aadf901
-/
theorem compose_cost_two_points (p q : Bool → Bool → ℝ≥0∞) (x z : Bool) :
    compose_cost p q x z = min (p x false + q false z) (p x true + q true z) := by
  rw [compose_cost, iInf_bool_eq]
  exact le_antisymm (le_min inf_le_right inf_le_left)
    (le_inf (min_le_right _ _) (min_le_left _ _))

/-- The four entries of the composite are the prescribed numbers.

Math Workspace anchor: h-04e93e111aadf901
-/
theorem composite_table : compose_cost first_cost second_cost = expected_cost := by
  funext x z
  rw [compose_cost_two_points]
  cases x <;> cases z <;> norm_num [first_cost, second_cost, expected_cost, min_def]

/-- Both different middle points attain the upper-left entry at cost six.

Math Workspace anchor: h-04e93e111aadf901
-/
theorem upper_left_two_minimizers :
    (false : Bool) ≠ true ∧
      first_cost false false + second_cost false false = compose_cost first_cost second_cost false false ∧
      first_cost false true + second_cost true false = compose_cost first_cost second_cost false false := by
  rw [composite_table]
  norm_num [first_cost, second_cost, expected_cost]

end

end MathLibrary.CategoryTheory.TwoPointMinPlus
