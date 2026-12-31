import MathLibrary.CategoryTheory.TwoPointMinPlus

/-!
# Adjoint weights with a common zero

At a point where both weights vanish, propagation and the counit
give their outgoing and incoming distance formulas.
-/

open scoped ENNReal

namespace MathLibrary.CategoryTheory.SingletonAdjointWeights

open TwoPointDistanceModules TwoPointMinPlus

variable {X : Type*}

abbrev from_singleton (φ : X → ℝ≥0∞) : PUnit.{1} → X → ℝ≥0∞ :=
  fun _ y => φ y

abbrev to_singleton (ψ : X → ℝ≥0∞) : X → PUnit.{1} → ℝ≥0∞ :=
  fun y _ => ψ y

/-- Adjoint distance modules between a singleton and a Lawvere space.
The unit and counit are written in the usual numerical order. -/
structure SingletonModuleAdjunction
    (d : X → X → ℝ≥0∞) (φ ψ : X → ℝ≥0∞) : Prop where
  diagonal_zero : ∀ x, d x x = 0
  triangle : ∀ x y z, d x z ≤ d x y + d y z
  left_module : IsDistanceModule singleton_distance d (from_singleton φ)
  right_module : IsDistanceModule d singleton_distance (to_singleton ψ)
  unit : ∀ a b, compose_cost (from_singleton φ) (to_singleton ψ) a b ≤
    singleton_distance a b
  counit : ∀ a b, d a b ≤ compose_cost (to_singleton ψ) (from_singleton φ) a b

variable {d : X → X → ℝ≥0∞} {φ ψ : X → ℝ≥0∞}

/-- The counit bounds the distance by the cost of the route through the singleton.

Math Workspace anchor: h-363cc73c86e6ef44
-/
theorem counit_cost_bound (h : SingletonModuleAdjunction d φ ψ) (a b : X) :
    d a b ≤ ψ a + φ b := by
  have bound := h.counit a b
  change d a b ≤ (⨅ _ : PUnit.{1}, ψ a + φ b) at bound
  simpa only [iInf_const] using bound

/-- The left weight is the distance out of a common zero.

Math Workspace anchor: h-363cc73c86e6ef44
-/
theorem left_weight_eq (h : SingletonModuleAdjunction d φ ψ) (x y : X)
    (hφ : φ x = 0) (hψ : ψ x = 0) : φ y = d x y := by
  have propagation := h.left_module PUnit.unit PUnit.unit x y
  change φ y ≤ singleton_distance PUnit.unit PUnit.unit + φ x + d x y at propagation
  have upper : φ y ≤ d x y := by
    simpa only [singleton_distance, hφ, zero_add] using propagation
  have lower : d x y ≤ φ y := by
    simpa only [hψ, zero_add] using counit_cost_bound h x y
  exact le_antisymm upper lower

/-- The right weight is the distance into the same common zero.

Math Workspace anchor: h-363cc73c86e6ef44
-/
theorem right_weight_eq (h : SingletonModuleAdjunction d φ ψ) (x y : X)
    (hφ : φ x = 0) (hψ : ψ x = 0) : ψ y = d y x := by
  have propagation := h.right_module y x PUnit.unit PUnit.unit
  change ψ y ≤ d y x + ψ x + singleton_distance PUnit.unit PUnit.unit at propagation
  have upper : ψ y ≤ d y x := by
    simpa only [singleton_distance, hψ, add_zero] using propagation
  have lower : d y x ≤ ψ y := by
    simpa only [hφ, add_zero] using counit_cost_bound h y x
  exact le_antisymm upper lower

/-- Relative to one common zero, another point is a common zero exactly
when both directed distances to it vanish.

Math Workspace anchor: h-363cc73c86e6ef44
-/
theorem common_zero_iff_mutual_zero (h : SingletonModuleAdjunction d φ ψ) (x y : X)
    (hφ : φ x = 0) (hψ : ψ x = 0) :
    (φ y = 0 ∧ ψ y = 0) ↔ (d x y = 0 ∧ d y x = 0) := by
  rw [left_weight_eq h x y hφ hψ, right_weight_eq h x y hφ hψ]

/-- The zero-distance two-point space gives distinct common zeros.

Math Workspace anchor: h-363cc73c86e6ef44
-/
theorem distinct_common_zeros_exist :
    ∃ (d : Bool → Bool → ℝ≥0∞) (φ ψ : Bool → ℝ≥0∞) (x y : Bool),
      SingletonModuleAdjunction d φ ψ ∧ x ≠ y ∧
        φ x = 0 ∧ ψ x = 0 ∧ φ y = 0 ∧ ψ y = 0 := by
  refine ⟨fun _ _ => 0, fun _ => 0, fun _ => 0, false, true, ?_, by decide, rfl, rfl, rfl, rfl⟩
  refine ⟨fun _ => rfl, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b c
    exact zero_le _
  · unfold IsDistanceModule
    intro a b y z
    exact zero_le _
  · unfold IsDistanceModule
    intro a b y z
    exact zero_le _
  · intro a b
    change (⨅ _ : Bool, (0 : ℝ≥0∞) + 0) ≤ 0
    simp
  · intro a b
    exact zero_le _

end MathLibrary.CategoryTheory.SingletonAdjointWeights
