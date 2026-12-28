import MathLibrary.LinearAlgebra.MatrixSquareRootNewtonError
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases

namespace MathLibrary.LinearAlgebra

open Matrix Polynomial

/-- The first Newton square-root iterate and both sides of its exact error
identity for an upper triangular two-by-two Jordan block.
Math Workspace anchor: h-16ea20e14185ed92 -/
theorem jordan_root_newton_step_exercise :
    let A : Matrix (Fin 2) (Fin 2) ℂ := !![4, 1; 0, 4]
    let S : Matrix (Fin 2) (Fin 2) ℂ := !![2, 1 / 4; 0, 2]
    let X₀ := matrix_square_root_newton_iterate A 0
    let X₁ := matrix_square_root_newton_iterate A 1
    let E : Matrix (Fin 2) (Fin 2) ℂ := !![1 / 2, 1 / 4; 0, 1 / 2]
    S ^ 2 = A ∧ (∀ z ∈ spectrum ℂ S, z = 2) ∧
      (∀ z ∈ spectrum ℂ S, 0 < z.re) ∧ X₀ = 1 ∧
      X₁ = !![5 / 2, 1 / 2; 0, 5 / 2] ∧ X₁ - S = E ∧
      (2 : ℂ)⁻¹ • (X₀⁻¹ * (X₀ - S) ^ 2) = E ∧
      X₁ - S = (2 : ℂ)⁻¹ • (X₀⁻¹ * (X₀ - S) ^ 2) := by
  intro A S X₀ X₁ E
  have hSquare : S ^ 2 = A := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [A, S, pow_two, Matrix.mul_apply, Fin.sum_univ_two]
  have hCharpoly : S.charpoly = (X - C 2) ^ 2 := by
    rw [Matrix.charpoly_fin_two]
    norm_num [S, Matrix.trace, Matrix.det_fin_two, Fin.sum_univ_two, Polynomial.C_ofNat]
    ring
  have hSpectrum (z : ℂ) (hz : z ∈ spectrum ℂ S) : z = 2 := by
    have h := Matrix.mem_spectrum_iff_isRoot_charpoly.mp hz
    rw [hCharpoly] at h
    change Polynomial.eval z ((X - C 2) ^ 2) = 0 at h
    simp only [eval_pow, eval_sub, eval_X, eval_C] at h
    exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero h)
  have hPositive (z : ℂ) (hz : z ∈ spectrum ℂ S) : 0 < z.re := by
    rw [hSpectrum z hz]
    norm_num
  have hInitial : X₀ = 1 := rfl
  have hInv : X₀⁻¹ = 1 := by
    rw [hInitial]
    exact Matrix.inv_eq_right_inv (mul_one (1 : Matrix (Fin 2) (Fin 2) ℂ))
  have hStep : X₁ = !![5 / 2, 1 / 2; 0, 5 / 2] := by
    change (2 : ℂ)⁻¹ • (X₀ + X₀⁻¹ * A) = _
    rw [hInv, hInitial, one_mul]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [A, Matrix.one_apply]
  have hLeft : X₁ - S = E := by
    rw [hStep]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [S, E]
  have hRight : (2 : ℂ)⁻¹ • (X₀⁻¹ * (X₀ - S) ^ 2) = E := by
    rw [hInv, hInitial, one_mul]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [S, E, pow_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
  have hUnit : IsUnit X₀ := hInitial ▸ isUnit_one
  have hCommute : Commute X₀ S := hInitial ▸ Commute.one_left S
  have hError : X₁ - S = (2 : ℂ)⁻¹ • (X₀⁻¹ * (X₀ - S) ^ 2) :=
    matrix_newton_square_root_step_error X₀ S A hUnit hCommute hSquare
  exact ⟨hSquare, hSpectrum, hPositive, hInitial, hStep, hLeft, hRight, hError⟩

end MathLibrary.LinearAlgebra
