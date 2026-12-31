import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace MathLibrary.MathematicalControl

open Matrix
open scoped Matrix

noncomputable section

section Scalar

/-- The original scalar one-round cost with its terminal state substituted.
Math Workspace anchor: h-8707b58ce2e90ff2. -/
def scalarOneStepCost (a b q r p x u : ℝ) : ℝ := q * x ^ 2 + r * u ^ 2 + p * (a * x + b * u) ^ 2

/-- The optimal scalar one-round input.
Math Workspace anchor: h-8707b58ce2e90ff2. -/
def scalarOneStepInput (a b r p x : ℝ) : ℝ := -(p * a * b / (r + p * b ^ 2)) * x

/-- The coefficient of the scalar one-round value function.
Math Workspace anchor: h-8707b58ce2e90ff2. -/
def scalarOneStepValueCoefficient (a b q r p : ℝ) : ℝ := q + p * a ^ 2 * r / (r + p * b ^ 2)

/-- Completing the square separates the scalar value and the excess cost.
Math Workspace anchor: h-8707b58ce2e90ff2. -/
theorem scalarOneStep_completion (a b q r p x u : ℝ) (hr : 0 < r) (hp : 0 ≤ p) :
    scalarOneStepCost a b q r p x u =
      scalarOneStepValueCoefficient a b q r p * x ^ 2 +
        (r + p * b ^ 2) * (u - scalarOneStepInput a b r p x) ^ 2 := by
  have hS : 0 < r + p * b ^ 2 := add_pos_of_pos_of_nonneg hr (mul_nonneg hp (sq_nonneg _))
  unfold scalarOneStepCost scalarOneStepValueCoefficient scalarOneStepInput
  field_simp [hS.ne']
  ring

/-- The scalar value is attained, and equality characterizes the unique optimum.
Math Workspace anchor: h-8707b58ce2e90ff2. -/
theorem scalarOneStep_optimal (a b q r p x u : ℝ) (hr : 0 < r) (hp : 0 ≤ p) :
    scalarOneStepValueCoefficient a b q r p * x ^ 2 ≤ scalarOneStepCost a b q r p x u ∧
      (scalarOneStepCost a b q r p x u = scalarOneStepValueCoefficient a b q r p * x ^ 2 ↔
        u = scalarOneStepInput a b r p x) := by
  have hS : 0 < r + p * b ^ 2 := add_pos_of_pos_of_nonneg hr (mul_nonneg hp (sq_nonneg _))
  rw [scalarOneStep_completion a b q r p x u hr hp]
  refine ⟨le_add_of_nonneg_right (mul_nonneg hS.le (sq_nonneg _)), ?_⟩
  constructor
  · intro h
    have hz : (r + p * b ^ 2) * (u - scalarOneStepInput a b r p x) ^ 2 = 0 := by linarith
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hz).resolve_left hS.ne'))
  · rintro rfl
    simp

/-- The optimal input vanishes when the terminal cost is zero.
Math Workspace anchor: h-8707b58ce2e90ff2. -/
theorem scalarOneStepInput_zero_terminal (a b r x : ℝ) : scalarOneStepInput a b r 0 x = 0 := by
  simp [scalarOneStepInput]

/-- The optimal input vanishes when the input does not affect the next state.
Math Workspace anchor: h-8707b58ce2e90ff2. -/
theorem scalarOneStepInput_zero_channel (a r p x : ℝ) : scalarOneStepInput a 0 r p x = 0 := by
  simp [scalarOneStepInput]

end Scalar

section TwoState

/-- The two-state transition matrix of the one-round example.
Math Workspace anchor: h-c4e9752767ddf4a0. -/
def twoStateOneStepA : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 0, 1]

/-- The input column enters only the second coordinate.
Math Workspace anchor: h-c4e9752767ddf4a0. -/
def twoStateOneStepB : Matrix (Fin 2) (Fin 1) ℝ := !![0; 1]

/-- The exact one-round feedback row.
Math Workspace anchor: h-c4e9752767ddf4a0. -/
def twoStateOneStepGain : Matrix (Fin 1) (Fin 2) ℝ := !![0, 1 / 2]

/-- The exact one-round Riccati value matrix.
Math Workspace anchor: h-c4e9752767ddf4a0. -/
def twoStateOneStepValueMatrix : Matrix (Fin 2) (Fin 2) ℝ := !![2, 1; 1, 5 / 2]

private def twoStateOneStepS : Matrix (Fin 1) (Fin 1) ℝ := 1 + twoStateOneStepBᵀ * twoStateOneStepB

/-- The intermediate terms are S = 2 and the cross-term row (0,1).
Math Workspace anchor: h-c4e9752767ddf4a0. -/
theorem twoStateOneStep_intermediates :
    twoStateOneStepS = !![2] ∧ twoStateOneStepBᵀ * twoStateOneStepA = !![0, 1] := by
  constructor
  · ext i j
    fin_cases i
    fin_cases j
    norm_num [twoStateOneStepS, twoStateOneStepB, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_two]
  · ext i j
    fin_cases i
    fin_cases j <;>
      norm_num [twoStateOneStepA, twoStateOneStepB, Matrix.mul_apply, Fin.sum_univ_two]

/-- The feedback row is the exact Riccati feedback using the inverse of S.
Math Workspace anchor: h-c4e9752767ddf4a0. -/
theorem twoStateOneStep_gain_formula :
    twoStateOneStepS⁻¹ * (twoStateOneStepBᵀ * twoStateOneStepA) = twoStateOneStepGain := by
  have hs := twoStateOneStep_intermediates
  have hk : twoStateOneStepS * twoStateOneStepGain = twoStateOneStepBᵀ * twoStateOneStepA := by
    rw [hs.1, hs.2]
    ext i j
    fin_cases i
    fin_cases j <;> norm_num [twoStateOneStepGain, Matrix.mul_apply]
  have hdet : IsUnit twoStateOneStepS.det := by
    rw [hs.1, Matrix.det_fin_one, isUnit_iff_ne_zero]
    norm_num
  rw [← hk, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul]

/-- The displayed value matrix is the output of the one-round Riccati formula.
Math Workspace anchor: h-c4e9752767ddf4a0. -/
theorem twoStateOneStep_value_formula :
    1 + twoStateOneStepAᵀ * twoStateOneStepA -
      twoStateOneStepGainᵀ * twoStateOneStepS * twoStateOneStepGain = twoStateOneStepValueMatrix := by
  rw [twoStateOneStep_intermediates.1]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [twoStateOneStepA, twoStateOneStepGain, twoStateOneStepValueMatrix,
      Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_two]

private def exampleInitial : Fin 2 → ℝ := ![1, 2]

private def exampleNext (u : ℝ) : Fin 2 → ℝ :=
  twoStateOneStepA *ᵥ exampleInitial + twoStateOneStepB *ᵥ ![u]

/-- The cost obtained directly from the coordinates, independently of the Riccati calculation.
Math Workspace anchor: h-c4e9752767ddf4a0. -/
def twoStateOneStepCost (u : ℝ) : ℝ :=
  exampleInitial ⬝ᵥ exampleInitial + u ^ 2 + exampleNext u ⬝ᵥ exampleNext u

/-- The feedback at the given initial state uses input minus one and reaches (3,1).
Math Workspace anchor: h-c4e9752767ddf4a0. -/
theorem twoStateOneStep_trajectory :
    -(twoStateOneStepGain *ᵥ exampleInitial) = ![-1] ∧ exampleNext (-1) = ![3, 1] := by
  constructor
  · funext i
    fin_cases i
    norm_num [twoStateOneStepGain, exampleInitial, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · funext i
    fin_cases i <;>
      norm_num [exampleNext, exampleInitial, twoStateOneStepA, twoStateOneStepB,
        Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- The original cost is 16 plus twice the square of the deviation from the optimal input.
Math Workspace anchor: h-c4e9752767ddf4a0. -/
theorem twoStateOneStep_cost_completion (u : ℝ) : twoStateOneStepCost u = 16 + 2 * (u + 1) ^ 2 := by
  norm_num [twoStateOneStepCost, exampleInitial, exampleNext, twoStateOneStepA, twoStateOneStepB,
    Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  ring

/-- The original cost is minimized uniquely at minus one, with the value predicted by P.
Math Workspace anchor: h-c4e9752767ddf4a0. -/
theorem twoStateOneStep_optimal_value (u : ℝ) :
    16 ≤ twoStateOneStepCost u ∧ (twoStateOneStepCost u = 16 ↔ u = -1) ∧
      exampleInitial ⬝ᵥ (twoStateOneStepValueMatrix *ᵥ exampleInitial) = 16 := by
  rw [twoStateOneStep_cost_completion]
  refine ⟨le_add_of_nonneg_right (by positivity), ?_, ?_⟩
  · constructor
    · intro h
      have hz : (u + 1) ^ 2 = 0 := by linarith
      linarith [sq_eq_zero_iff.mp hz]
    · rintro rfl
      norm_num
  · norm_num [exampleInitial, twoStateOneStepValueMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

end TwoState

end

end MathLibrary.MathematicalControl
