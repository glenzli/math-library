import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum

/-!
# Occupancy readouts of the exchangeable partition model

The input for the three-sample calculation is the rising-factorial expression
in (45.1).
-/

set_option autoImplicit false

open scoped BigOperators

namespace MathLibrary.MathematicalHomogenization

noncomputable section

/-- The closed expression in (45.1) for the expected count at size `r`. -/
def expectedSizeCount (α θ : ℝ) (n r : ℕ) : ℝ :=
  (n.choose r : ℝ) *
    ((∏ j ∈ Finset.range (r - 1), ((1 - α) + (j : ℝ))) *
      (∏ j ∈ Finset.range (n - r), ((θ + α) + (j : ℝ)))) /
    (∏ j ∈ Finset.range (n - 1), ((1 + θ) + (j : ℝ)))

/-- Exercise 45.1. The three expected counts and their weighted and unweighted sums.
Math Workspace anchor: h-0089dbc8ea9f3357 -/
theorem three_sample_expected_spectrum :
    let μ := expectedSizeCount (1 / 2) 0 3
    μ 1 = 9 / 8 ∧ μ 2 = 3 / 8 ∧ μ 3 = 3 / 8 ∧
    (∑ i ∈ Finset.range 3, ((i : ℝ) + 1) * μ (i + 1)) = 3 ∧
    (∑ i ∈ Finset.range 3, μ (i + 1)) = 15 / 8 := by
  have h₁ : expectedSizeCount (1 / 2) 0 3 1 = 9 / 8 := by
    norm_num [expectedSizeCount, Nat.choose, Finset.prod_range_succ]
  have h₂ : expectedSizeCount (1 / 2) 0 3 2 = 3 / 8 := by
    norm_num [expectedSizeCount, Nat.choose, Finset.prod_range_succ]
  have h₃ : expectedSizeCount (1 / 2) 0 3 3 = 3 / 8 := by
    norm_num [expectedSizeCount, Nat.choose, Finset.prod_range_succ]
  dsimp only
  refine ⟨h₁, h₂, h₃, ?_, ?_⟩ <;>
    norm_num [Finset.sum_range_succ, h₁, h₂, h₃]


end

end MathLibrary.MathematicalHomogenization
