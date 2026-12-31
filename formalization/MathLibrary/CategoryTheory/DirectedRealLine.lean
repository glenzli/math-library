import Mathlib.Data.ENNReal.Real

/-!
# The directed real line

The cost of moving from one real number to another is the positive part of
the displacement. Translation preserves it. Reflection reverses its direction.
-/

open scoped ENNReal

namespace MathLibrary.CategoryTheory.DirectedRealLine

noncomputable def right_cost (x y : ℝ) : ℝ≥0∞ := ENNReal.ofReal (y - x)

def Nonexpansive (f : ℝ → ℝ) : Prop :=
  ∀ x y, right_cost (f x) (f y) ≤ right_cost x y

/-- Every cost is finite, and its real value is the prescribed positive part.

Math Workspace anchor: h-c20c4b94a18f09ae
-/
theorem right_cost_formula (x y : ℝ) :
    right_cost x y < ⊤ ∧ (right_cost x y).toReal = max 0 (y - x) :=
  ⟨ENNReal.ofReal_lt_top, ENNReal.toReal_ofReal'.trans (max_comm (y - x) 0)⟩

/-- Zero diagonal and the triangle inequality in the ordinary numerical order.

Math Workspace anchor: h-c20c4b94a18f09ae
-/
theorem right_cost_lawvere :
    (∀ x, right_cost x x = 0) ∧
    ∀ x y z, right_cost x z ≤ right_cost x y + right_cost y z := by
  constructor
  · intro x
    simp [right_cost]
  · intro x y z
    have displacement : (y - x) + (z - y) = z - x :=
      (add_comm _ _).trans (sub_add_sub_cancel z y x)
    simpa only [right_cost, displacement] using
      (ENNReal.ofReal_add_le (p := y - x) (q := z - y))

/-- Translation preserves the directed displacement and hence its cost.

Math Workspace anchor: h-c20c4b94a18f09ae
-/
theorem translation_preserves_cost (c x y : ℝ) :
    right_cost (x + c) (y + c) = right_cost x y := by
  simp only [right_cost, add_sub_add_right_eq_sub]

/-- Every translation is nonexpansive for the directed cost.

Math Workspace anchor: h-c20c4b94a18f09ae
-/
theorem translation_nonexpansive (c : ℝ) : Nonexpansive (fun x => x + c) :=
  fun x y => le_of_eq (translation_preserves_cost c x y)

/-- The pair (1, 0) has cost zero, and its reflected pair has cost one.

Math Workspace anchor: h-c20c4b94a18f09ae
-/
theorem reflection_counterexample :
    right_cost 1 0 = 0 ∧ right_cost (-1) 0 = 1 :=
  ⟨ENNReal.ofReal_of_nonpos (sub_nonpos.mpr zero_le_one), by simp [right_cost]⟩

/-- Reflection violates the nonexpansiveness inequality at the specified pair.

Math Workspace anchor: h-c20c4b94a18f09ae
-/
theorem reflection_not_nonexpansive : ¬ Nonexpansive (fun x => -x) := by
  intro h
  have cost_le : right_cost (-1) 0 ≤ right_cost 1 0 := by
    simpa only [neg_zero] using h 1 0
  rw [reflection_counterexample.2, reflection_counterexample.1] at cost_le
  exact (not_le_of_gt zero_lt_one) cost_le

end MathLibrary.CategoryTheory.DirectedRealLine
