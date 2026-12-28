import MathLibrary.LinearAlgebra.SplitSpectrumMatrixNewton
import MathLibrary.LinearAlgebra.MatrixSquareRootNewtonError
import Mathlib.Algebra.Group.Commute.Units

set_option autoImplicit false

namespace MathLibrary.LinearAlgebra

open Filter Matrix
open scoped Matrix.Norms.L2Operator Topology

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The matrix Newton sign iteration commutes with the spectral sign at every step.
Math Workspace anchor: h-0010448c8197f5d7 -/
theorem matrix_sign_newton_iterate_commute (A : Matrix ι ι ℂ)
    (hA : ∀ z : ℂ, Module.End.HasEigenvalue A.mulVecLin z → z.re ≠ 0) (j : ℕ) :
    Commute (matrix_sign_newton_iterate A j) (matrix_sign A hA) := by
  let S := matrix_sign A hA
  have hUnit := (matrix_newton_split_spectrum A hA).1
  induction j with
  | zero => exact (matrix_sign_commute A hA).symm
  | succ j ih =>
    let X := matrix_sign_newton_iterate A j
    have hComm : Commute X S := ih
    have hInv : Commute X⁻¹ S := by
      obtain ⟨u,hu⟩ := hUnit j
      change (u : Matrix ι ι ℂ) = X at hu
      rw [← hu, Matrix.nonsing_inv_eq_ringInverse, Ring.inverse_unit]
      exact Commute.units_inv_left (hu.symm ▸ hComm)
    change Commute ((2 : ℂ)⁻¹ • (X + X⁻¹)) S
    exact (hComm.add_left hInv).smul_left _

/-- The exact one-step error of Newton sign iteration, its squared norm bound, and a uniform
local bound following from convergence of the actual matrix inverses.
Math Workspace anchor: h-0010448c8197f5d7 -/
theorem matrix_sign_newton_local_quadratic (A : Matrix ι ι ℂ)
    (hA : ∀ z : ℂ, Module.End.HasEigenvalue A.mulVecLin z → z.re ≠ 0) :
    let S := matrix_sign A hA
    let X := matrix_sign_newton_iterate A
    (∀ j, X (j + 1) - S = (2 : ℂ)⁻¹ • ((X j)⁻¹ * (X j - S) ^ 2)) ∧
    (∀ j, ‖X (j + 1) - S‖ ≤ (1 / 2 : ℝ) * ‖(X j)⁻¹‖ * ‖X j - S‖ ^ 2) ∧
    Tendsto (fun j => (X j)⁻¹) atTop (𝓝 S) ∧
    (∀ᶠ j in atTop, ‖(X j)⁻¹‖ ≤ ‖S‖ + 1) ∧
    (∀ᶠ j in atTop, ‖X (j + 1) - S‖ ≤ (1 / 2 : ℝ) * (‖S‖ + 1) * ‖X j - S‖ ^ 2) := by
  intro S X
  obtain ⟨hUnit,hLimit⟩ := matrix_newton_split_spectrum A hA
  have hSS : S * S = 1 := matrix_sign_squares_to_one A hA
  have hS2 : S ^ 2 = 1 := by rw [pow_two,hSS]
  have hSUnit : IsUnit S := ⟨⟨S,S,hSS,hSS⟩,rfl⟩
  have hSinv : S⁻¹ = S := Matrix.inv_eq_right_inv hSS
  have hInverseLimit : Tendsto (fun j => (X j)⁻¹) atTop (𝓝 S) := by
    have hContinuous := (NormedRing.inverse_continuousAt hSUnit.unit).tendsto
    rw [hSUnit.unit_spec] at hContinuous
    have h := hContinuous.comp hLimit
    have hRing : Ring.inverse S = S := by rw [← Matrix.nonsing_inv_eq_ringInverse, hSinv]
    simpa only [Matrix.nonsing_inv_eq_ringInverse, hRing, Function.comp_def] using h
  have hBound : ∀ᶠ j in atTop, ‖(X j)⁻¹‖ ≤ ‖S‖ + 1 :=
    hInverseLimit.norm.eventually_le_const (lt_add_of_pos_right _ zero_lt_one)
  have hExact (j : ℕ) : X (j + 1) - S = (2 : ℂ)⁻¹ • ((X j)⁻¹ * (X j - S) ^ 2) := by
    simpa only [mul_one] using
      matrix_newton_square_root_step_error (X j) S 1 (hUnit j) (matrix_sign_newton_iterate_commute A hA j) hS2
  have hNorm (j : ℕ) : ‖X (j + 1) - S‖ ≤ (1 / 2 : ℝ) * ‖(X j)⁻¹‖ * ‖X j - S‖ ^ 2 := by
    simpa only [mul_one] using
      matrix_newton_square_root_step_error_norm (X j) S 1 (hUnit j) (matrix_sign_newton_iterate_commute A hA j) hS2
  refine ⟨hExact,hNorm,hInverseLimit,hBound,hBound.mono fun j hj => (hNorm j).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hj (by norm_num)) (sq_nonneg _)

end MathLibrary.LinearAlgebra
