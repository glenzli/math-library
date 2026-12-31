import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace MathLibrary.UncertaintyQuantification

open Set
open scoped BigOperators

noncomputable section

/-- The column masses for the support in order `0, 1, 3`. -/
def threeColumnMass : Fin 3 → ℝ := ![1 / 5, 1 / 2, 3 / 10]

/-- Joint tables with the given two uniform row masses and the three given column masses. -/
def admissibleTwoThreeCoupling (π : Fin 2 → Fin 3 → ℝ) : Prop :=
  (∀ i j, 0 ≤ π i j) ∧
    (∀ i, (∑ j, π i j) = 1 / 2) ∧
    (∀ j, (∑ i, π i j) = threeColumnMass j)

/-- Deadline two on the original row and column values, in their given order. -/
def twoThreeDeadline (π : Fin 2 → Fin 3 → ℝ) : ℝ :=
  ∑ i : Fin 2, ∑ j : Fin 3,
    if (![0, 2] : Fin 2 → ℕ) i + (![0, 1, 3] : Fin 3 → ℕ) j ≤ 2 then π i j else 0

theorem twoThreeDeadline_cells (π : Fin 2 → Fin 3 → ℝ) :
    twoThreeDeadline π = π 0 0 + π 0 1 + π 1 0 := by
  norm_num [twoThreeDeadline, Fin.sum_univ_two, Fin.sum_univ_three,
    Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]

/-- Interpolate the solution's endpoint tables by their deadline probability `r`. -/
def twoThreeCouplingOfProbability (r : ℝ) : Fin 2 → Fin 3 → ℝ :=
  ![![(7 / 10 - r) * (2 / 5), r - 1 / 5, (7 / 10 - r) * (3 / 5)],
    ![(r - 1 / 5) * (2 / 5), 7 / 10 - r, (r - 1 / 5) * (3 / 5)]]

theorem twoThreeCouplingOfProbability_admissible {r : ℝ}
    (hr : r ∈ Icc (1 / 5 : ℝ) (7 / 10)) :
    admissibleTwoThreeCoupling (twoThreeCouplingOfProbability r) := by
  rcases hr with ⟨hLow, hHigh⟩
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [twoThreeCouplingOfProbability] <;> linarith
  · intro i
    fin_cases i <;> norm_num [twoThreeCouplingOfProbability, Fin.sum_univ_three, Matrix.cons_val_two,
      Matrix.vecHead, Matrix.vecTail] <;> ring
  · intro j
    fin_cases j <;> norm_num [twoThreeCouplingOfProbability, threeColumnMass, Fin.sum_univ_two] <;> ring

theorem twoThreeCouplingOfProbability_deadline (r : ℝ) :
    twoThreeDeadline (twoThreeCouplingOfProbability r) = r := by
  rw [twoThreeDeadline_cells]
  norm_num [twoThreeCouplingOfProbability]
  ring

/-- Math Workspace anchor: h-8429a1e60b2f72c5

Exercise 30.2. The exact interval and the two tables from the solution. -/
theorem two_three_deadline_interval :
    {r | ∃ π, admissibleTwoThreeCoupling π ∧ twoThreeDeadline π = r} =
      Icc (1 / 5 : ℝ) (7 / 10) ∧
    twoThreeCouplingOfProbability (1 / 5) = ![![1 / 5, 0, 3 / 10], ![0, 1 / 2, 0]] ∧
    twoThreeCouplingOfProbability (7 / 10) = ![![0, 1 / 2, 0], ![1 / 5, 0, 3 / 10]] ∧
    threeColumnMass 0 + threeColumnMass 1 = (7 / 10 : ℝ) ∧
    threeColumnMass 0 = (1 / 5 : ℝ) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · ext r
    change (∃ π, admissibleTwoThreeCoupling π ∧ twoThreeDeadline π = r) ↔
      1 / 5 ≤ r ∧ r ≤ 7 / 10
    constructor
    · rintro ⟨π, ⟨hNonneg, _, hCols⟩, rfl⟩
      have hFirst := hCols 0
      have hSecond := hCols 1
      simp [threeColumnMass, Fin.sum_univ_two] at hFirst hSecond
      rw [twoThreeDeadline_cells]
      exact ⟨by linarith [hNonneg 0 1], by linarith [hNonneg 1 1]⟩
    · intro hr
      exact ⟨twoThreeCouplingOfProbability r, twoThreeCouplingOfProbability_admissible hr,
        twoThreeCouplingOfProbability_deadline r⟩
  · funext i j
    fin_cases i <;> fin_cases j <;> norm_num [twoThreeCouplingOfProbability]
  · funext i j
    fin_cases i <;> fin_cases j <;> norm_num [twoThreeCouplingOfProbability]
  · norm_num [threeColumnMass]
  · norm_num [threeColumnMass]

end

end MathLibrary.UncertaintyQuantification
