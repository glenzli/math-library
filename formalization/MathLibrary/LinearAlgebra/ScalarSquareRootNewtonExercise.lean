import MathLibrary.LinearAlgebra.MatrixSquareRootNewtonError
import Mathlib.LinearAlgebra.Eigenspace.Matrix
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases

namespace MathLibrary.LinearAlgebra

open Matrix Filter
open scoped Topology

local notation "M" => Matrix (Fin 1) (Fin 1) ℂ

/-- The actual Newton square-root iteration for the one-dimensional input nine:
exact first steps, exact quadratic error, and convergence to the principal root.
Math Workspace anchor: h-f6766165835a6014 -/
theorem scalar_square_root_newton_exercise :
    let A : M := diagonal ![9]
    let S : M := diagonal ![3]
    let X := matrix_square_root_newton_iterate A
    X 0 = 1 ∧ X 1 = !![5] ∧ X 2 = !![17 / 5] ∧
      (∀ z ∈ spectrum ℂ A, 0 < z.re) ∧ S ^ 2 = A ∧ (∀ z ∈ spectrum ℂ S, 0 < z.re) ∧
      3 < ((X 1) 0 0).re ∧ 3 < ((X 2) 0 0).re ∧
      X 1 - S = !![2] ∧ X 2 - S = !![2 / 5] ∧
      X 2 - S = (2 : ℂ)⁻¹ • ((X 1)⁻¹ * (X 1 - S) ^ 2) ∧
      (X 2 - S) 0 0 = ((X 1 - S) 0 0) ^ 2 / (2 * (X 1) 0 0) ∧
      ((X 2 - S) 0 0).re < ((X 1 - S) 0 0).re ∧
      (∀ j, IsUnit (X j)) ∧ Tendsto X atTop (𝓝 S) := by
  intro A S X
  have hOneInv : (1 : M)⁻¹ = 1 := Matrix.inv_eq_right_inv (mul_one (1 : M))
  have hX₁ : X 1 = !![5] := by
    change (2 : ℂ)⁻¹ • (1 + (1 : M)⁻¹ * A) = _
    rw [hOneInv, one_mul]
    ext i j
    fin_cases i
    fin_cases j
    norm_num [A, Matrix.one_apply]
  have hInv : (X 1)⁻¹ = !![1 / 5] := by
    apply Matrix.inv_eq_right_inv
    rw [hX₁]
    ext i j
    fin_cases i
    fin_cases j
    norm_num [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_one]
  have hX₂ : X 2 = !![17 / 5] := by
    change (2 : ℂ)⁻¹ • (X 1 + (X 1)⁻¹ * A) = _
    rw [hInv, hX₁, show A = !![9] from Matrix.diagonal_fin_one _]
    ext i j
    fin_cases i
    fin_cases j
    norm_num [Matrix.mul_apply, Fin.sum_univ_one]
  have hA (z : ℂ) (hz : z ∈ spectrum ℂ A) : 0 < z.re := by
    change z ∈ spectrum ℂ (diagonal (![9] : Fin 1 → ℂ)) at hz
    rw [spectrum_diagonal] at hz
    obtain ⟨i, rfl⟩ := hz
    fin_cases i
    norm_num
  have hSquare : S ^ 2 = A := by
    ext i j
    fin_cases i
    fin_cases j
    norm_num [A, S, pow_two, Matrix.mul_apply, Fin.sum_univ_one]
  have hSpectrum : spectrum ℂ S ⊆ {z | 0 < z.re} := by
    intro z hz
    change z ∈ spectrum ℂ (diagonal (![3] : Fin 1 → ℂ)) at hz
    rw [spectrum_diagonal] at hz
    obtain ⟨i, rfl⟩ := hz
    fin_cases i
    norm_num
  have hAbove₁ : 3 < ((X 1) 0 0).re := by rw [hX₁]; norm_num
  have hAbove₂ : 3 < ((X 2) 0 0).re := by rw [hX₂]; norm_num
  have hErr₁ : X 1 - S = !![2] := by
    rw [hX₁]
    ext i j
    fin_cases i
    fin_cases j
    norm_num [S]
  have hErr₂ : X 2 - S = !![2 / 5] := by
    rw [hX₂]
    ext i j
    fin_cases i
    fin_cases j
    norm_num [S]
  have hQuadratic : X 2 - S = (2 : ℂ)⁻¹ • ((X 1)⁻¹ * (X 1 - S) ^ 2) :=
    (matrix_square_root_newton_error A S hSquare hSpectrum).1 1
  have hScalarQuadratic : (X 2 - S) 0 0 = ((X 1 - S) 0 0) ^ 2 / (2 * (X 1) 0 0) := by
    rw [hErr₂, hErr₁, hX₁]
    norm_num
  have hShrinks : ((X 2 - S) 0 0).re < ((X 1 - S) 0 0).re := by
    rw [hErr₂, hErr₁]
    norm_num
  obtain ⟨hUnits, _, hLimit⟩ := matrix_square_root_newton_converges A S hSquare hSpectrum
  exact ⟨rfl, hX₁, hX₂, hA, hSquare, fun _ hz => hSpectrum hz, hAbove₁, hAbove₂,
    hErr₁, hErr₂, hQuadratic, hScalarQuadratic, hShrinks, fun j => (hUnits j).1, hLimit⟩

end MathLibrary.LinearAlgebra
