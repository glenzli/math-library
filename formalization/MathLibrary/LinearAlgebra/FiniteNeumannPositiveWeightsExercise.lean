import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.Tactic.FinCases

namespace MathLibrary.LinearAlgebra

open Matrix
open scoped BigOperators

/-- The exact finite Neumann sum constructs the strict positive row weights
for the specified three-by-three nonnegative matrix.
Math Workspace anchor: h-acdf500cca264e99 -/
theorem finite_neumann_positive_weights_exercise :
    let B : Matrix (Fin 3) (Fin 3) ℝ := !![0, 2, 0; 0, 0, 3; 0, 0, 0]
    let H := (1 - B)⁻¹
    let w := H *ᵥ (1 : Fin 3 → ℝ)
    (∀ i j, 0 ≤ B i j) ∧ B ^ 2 = !![0, 0, 6; 0, 0, 0; 0, 0, 0] ∧ B ^ 3 = 0 ∧
      IsUnit (1 - B) ∧ H = (∑ k ∈ Finset.range 3, B ^ k) ∧ H = 1 + B + B ^ 2 ∧
      H = !![1, 2, 6; 0, 1, 3; 0, 0, 1] ∧
      w = ![9, 4, 1] ∧ B *ᵥ w = ![8, 3, 0] ∧ B *ᵥ w = w - 1 ∧
      (∀ i, 0 < w i) ∧ ∀ i, (B *ᵥ w) i < w i := by
  intro B H w
  have hNonnegative (i j : Fin 3) : 0 ≤ B i j := by
    fin_cases i <;> fin_cases j <;> norm_num [B]
  have hSquare : B ^ 2 = !![0, 0, 6; 0, 0, 0; 0, 0, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [B, pow_two, Matrix.mul_apply, Fin.sum_univ_succ]
  have hCube : B ^ 3 = 0 := by
    rw [pow_succ, hSquare]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [B, Matrix.mul_apply, Fin.sum_univ_succ]
  have hUnit : IsUnit (1 - B) := (show IsNilpotent B from ⟨3, hCube⟩).isUnit_one_sub
  have hSeries : H = ∑ k ∈ Finset.range 3, B ^ k := by
    apply Matrix.inv_eq_right_inv
    rw [mul_neg_geom_sum, hCube, sub_zero]
  have hPolynomial : H = 1 + B + B ^ 2 := by
    rw [hSeries]
    norm_num [Finset.sum_range_succ]
  have hInverse : H = !![1, 2, 6; 0, 1, 3; 0, 0, 1] := by
    rw [hPolynomial, hSquare]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [B, Matrix.one_apply]
  have hWeights : w = ![9, 4, 1] := by
    change H *ᵥ (1 : Fin 3 → ℝ) = _
    rw [hInverse]
    funext i
    fin_cases i <;> norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  have hProduct : B *ᵥ w = ![8, 3, 0] := by
    rw [hWeights]
    funext i
    fin_cases i <;> norm_num [B, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  have hIdentity : B *ᵥ w = w - 1 := by
    rw [hProduct, hWeights]
    funext i
    fin_cases i <;> norm_num
  have hPositive (i : Fin 3) : 0 < w i := by
    rw [hWeights]
    fin_cases i <;> norm_num
  have hStrict (i : Fin 3) : (B *ᵥ w) i < w i := by
    rw [hIdentity]
    exact sub_lt_self (w i) (by norm_num)
  exact ⟨hNonnegative, hSquare, hCube, hUnit, hSeries, hPolynomial, hInverse, hWeights,
    hProduct, hIdentity, hPositive, hStrict⟩

end MathLibrary.LinearAlgebra
