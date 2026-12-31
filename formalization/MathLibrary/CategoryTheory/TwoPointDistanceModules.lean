import Mathlib.Data.ENNReal.Basic

/-!
# Distance modules between a singleton and two points

The cost from zero to one is one, and the cost in the reverse direction is
three. The two orientations of a module give different propagation bounds.
-/

open scoped ENNReal

namespace MathLibrary.CategoryTheory.TwoPointDistanceModules

def two_point_distance : Bool → Bool → ℝ≥0∞
  | false, false => 0
  | false, true => 1
  | true, false => 3
  | true, true => 0

def singleton_distance (_ _ : PUnit.{1}) : ℝ≥0∞ := 0

/-- The usual-order form of the two-sided propagation condition. -/
def IsDistanceModule {X Y : Type*} (dX : X → X → ℝ≥0∞) (dY : Y → Y → ℝ≥0∞)
    (cost : X → Y → ℝ≥0∞) : Prop :=
  ∀ x' x y y', cost x' y' ≤ dX x' x + cost x y + dY y y'

/-- The prescribed two-point distance has zero diagonal and satisfies the
triangle inequality.

Math Workspace anchor: h-794c3c63228425ae
-/
theorem two_point_distance_lawvere :
    (∀ x, two_point_distance x x = 0) ∧
    ∀ x y z, two_point_distance x z ≤ two_point_distance x y + two_point_distance y z := by
  constructor
  · intro x
    cases x <;> rfl
  · intro x y z
    cases x <;> cases y <;> cases z <;> simp [two_point_distance]

/-- From a singleton, the module condition is target propagation.

Math Workspace anchor: h-794c3c63228425ae
-/
theorem from_singleton_target_propagation (cost : PUnit.{1} → Bool → ℝ≥0∞) :
    IsDistanceModule singleton_distance two_point_distance cost ↔
      ∀ y y', cost PUnit.unit y' ≤ cost PUnit.unit y + two_point_distance y y' := by
  unfold IsDistanceModule
  constructor
  · intro h y y'
    simpa only [singleton_distance, zero_add] using h PUnit.unit PUnit.unit y y'
  · intro h x' x y y'
    cases x'
    cases x
    simpa only [singleton_distance, zero_add] using h y y'

/-- To a singleton, the module condition is source propagation.

Math Workspace anchor: h-794c3c63228425ae
-/
theorem to_singleton_source_propagation (cost : Bool → PUnit.{1} → ℝ≥0∞) :
    IsDistanceModule two_point_distance singleton_distance cost ↔
      ∀ x' x, cost x' PUnit.unit ≤ two_point_distance x' x + cost x PUnit.unit := by
  unfold IsDistanceModule
  constructor
  · intro h x' x
    simpa only [singleton_distance, add_zero] using h x' x PUnit.unit PUnit.unit
  · intro h x' x y y'
    cases y
    cases y'
    simpa only [singleton_distance, add_zero] using h x' x

/-- The two target propagation bounds completely characterize the module
from the singleton, including infinite costs.

Math Workspace anchor: h-794c3c63228425ae
-/
theorem from_singleton_iff (cost : PUnit.{1} → Bool → ℝ≥0∞) :
    IsDistanceModule singleton_distance two_point_distance cost ↔
      cost PUnit.unit true ≤ cost PUnit.unit false + 1 ∧
      cost PUnit.unit false ≤ cost PUnit.unit true + 3 := by
  rw [from_singleton_target_propagation]
  constructor
  · intro h
    exact ⟨h false true, h true false⟩
  · intro h y y'
    cases y <;> cases y'
    · simp [two_point_distance]
    · exact h.1
    · exact h.2
    · simp [two_point_distance]

/-- The two source propagation bounds completely characterize the module
to the singleton, including infinite costs.

Math Workspace anchor: h-794c3c63228425ae
-/
theorem to_singleton_iff (cost : Bool → PUnit.{1} → ℝ≥0∞) :
    IsDistanceModule two_point_distance singleton_distance cost ↔
      cost false PUnit.unit ≤ 1 + cost true PUnit.unit ∧
      cost true PUnit.unit ≤ 3 + cost false PUnit.unit := by
  rw [to_singleton_source_propagation]
  constructor
  · intro h
    exact ⟨h false true, h true false⟩
  · intro h x' x
    cases x' <;> cases x
    · simp [two_point_distance]
    · exact h.1
    · exact h.2
    · simp [two_point_distance]

end MathLibrary.CategoryTheory.TwoPointDistanceModules
