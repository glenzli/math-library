import MathLibrary.LinearAlgebra.MatrixSquareRootNewton
import Mathlib.Tactic.NoncommRing

set_option autoImplicit false
set_option warningAsError true

namespace MathLibrary.LinearAlgebra

open Filter Matrix Set
open scoped Matrix.Norms.L2Operator Topology

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Math Workspace anchor: h-32faf20eae0b9ca7
The exact one-step error of the Newton square-root update with right multiplication by A. -/
theorem matrix_newton_square_root_step_error (X S A : Matrix ι ι ℂ)
    (hX : IsUnit X) (hXS : Commute X S) (hSquare : S ^ 2 = A) :
    (2 : ℂ)⁻¹ • (X + X⁻¹ * A) - S = (2 : ℂ)⁻¹ • (X⁻¹ * (X - S) ^ 2) := by
  have hInv : X⁻¹ * X = 1 := Matrix.nonsing_inv_mul X ((Matrix.isUnit_iff_isUnit_det X).mp hX)
  have hHalf : (2 : ℂ)⁻¹ • (S + S) = S := by
    rw [← two_smul ℂ S, smul_smul, inv_mul_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), one_smul]
  have hExpansion : X⁻¹ * (X - S) ^ 2 = X + X⁻¹ * A - (S + S) := by
    calc
      _ = X⁻¹ * (X * X - X * S - S * X + S * S) := by
        congr 1
        noncomm_ring
      _ = _ := by
        rw [← hXS.eq, ← pow_two S, hSquare]
        simp only [mul_add, mul_sub, ← mul_assoc, hInv, one_mul]
        abel
  rw [hExpansion, smul_sub, hHalf]

/-- Math Workspace anchor: h-32faf20eae0b9ca7
The one-step error bound in the induced L2 operator norm. -/
theorem matrix_newton_square_root_step_error_norm (X S A : Matrix ι ι ℂ)
    (hX : IsUnit X) (hXS : Commute X S) (hSquare : S ^ 2 = A) :
    ‖(2 : ℂ)⁻¹ • (X + X⁻¹ * A) - S‖ ≤ (1 / 2 : ℝ) * ‖X⁻¹‖ * ‖X - S‖ ^ 2 := by
  rw [matrix_newton_square_root_step_error X S A hX hXS hSquare,
    norm_smul, norm_inv, Complex.norm_two, one_div, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    ((norm_mul_le X⁻¹ ((X - S) ^ 2)).trans
      (mul_le_mul_of_nonneg_left (norm_pow_le' (X - S) (by decide : 0 < 2)) (norm_nonneg _)))
    (by norm_num)

 /-- Math Workspace anchor: h-32faf20eae0b9ca7
The actual identity-start iteration satisfies the exact error identity and its quadratic
bounds. Its inverse converges to the inverse square root. -/
theorem matrix_square_root_newton_error (A S : Matrix ι ι ℂ)
    (hSquare : S ^ 2 = A) (hS : spectrum ℂ S ⊆ {z | 0 < z.re}) :
    let X := matrix_square_root_newton_iterate A
    (∀ j, X (j + 1) - S = (2 : ℂ)⁻¹ • ((X j)⁻¹ * (X j - S) ^ 2)) ∧
      (∀ j, ‖X (j + 1) - S‖ ≤ (1 / 2 : ℝ) * ‖(X j)⁻¹‖ * ‖X j - S‖ ^ 2) ∧
      Tendsto (fun j => (X j)⁻¹) atTop (𝓝 S⁻¹) ∧
      (∀ᶠ j in atTop, ‖(X j)⁻¹‖ ≤ ‖S⁻¹‖ + 1) ∧
      (∀ᶠ j in atTop, ‖X (j + 1) - S‖ ≤ (1 / 2 : ℝ) * (‖S⁻¹‖ + 1) * ‖X j - S‖ ^ 2) := by
  intro X
  obtain ⟨hX, _, hLimit⟩ := matrix_square_root_newton_converges A S hSquare hS
  have hZero : (0 : ℂ) ∉ spectrum ℂ S := by
    intro h
    have hz := hS h
    change 0 < (0 : ℂ).re at hz
    norm_num at hz
  have hSUnit : IsUnit S := spectrum.isUnit_of_zero_notMem ℂ hZero
  have hInverseLimit : Tendsto (fun j => (X j)⁻¹) atTop (𝓝 S⁻¹) := by
    have hContinuous := (NormedRing.inverse_continuousAt hSUnit.unit).tendsto
    rw [hSUnit.unit_spec] at hContinuous
    simpa only [Matrix.nonsing_inv_eq_ringInverse, Function.comp_apply] using hContinuous.comp hLimit
  have hBound : ∀ᶠ j in atTop, ‖(X j)⁻¹‖ ≤ ‖S⁻¹‖ + 1 :=
    hInverseLimit.norm.eventually_le_const (lt_add_of_pos_right _ zero_lt_one)
  have hExact (j : ℕ) : X (j + 1) - S = (2 : ℂ)⁻¹ • ((X j)⁻¹ * (X j - S) ^ 2) :=
    matrix_newton_square_root_step_error (X j) S A (hX j).1 (hX j).2.1 hSquare
  have hNorm (j : ℕ) : ‖X (j + 1) - S‖ ≤ (1 / 2 : ℝ) * ‖(X j)⁻¹‖ * ‖X j - S‖ ^ 2 :=
    matrix_newton_square_root_step_error_norm (X j) S A (hX j).1 (hX j).2.1 hSquare
  refine ⟨hExact, hNorm, hInverseLimit, hBound, hBound.mono fun j hj => (hNorm j).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hj (by norm_num)) (sq_nonneg _)

end MathLibrary.LinearAlgebra
