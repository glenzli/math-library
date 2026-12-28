import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum

namespace MathLibrary.LinearAlgebra

open Matrix

private theorem commute_nonsing_inverse {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℂ} (h : Commute A B) (hB : IsUnit B) : Commute A B⁻¹ := by
  letI : Invertible B := hB.invertible
  rw [← Matrix.invOf_eq_nonsing_inv]
  exact h.invOf_right

/-- For an invertible matrix, the two shifts of the actual Newton iterate factor
through the inverse of the original matrix and the two shifted squares.
Math Workspace anchor: h-0116df9f91870a0f -/
theorem matrix_newton_step_factors {n : Type*} [Fintype n] [DecidableEq n]
    (X : Matrix n n ℂ) (hX : IsUnit X) :
    let Y := (2 : ℂ)⁻¹ • (X + X⁻¹)
    Y - 1 = (2 : ℂ)⁻¹ • (X⁻¹ * (X - 1) ^ 2) ∧
      Y + 1 = (2 : ℂ)⁻¹ • (X⁻¹ * (X + 1) ^ 2) := by
  intro Y
  have hInv : X⁻¹ * X = 1 := Matrix.nonsing_inv_mul X ((Matrix.isUnit_iff_isUnit_det _).mp hX)
  have hHalf : (2 : ℂ)⁻¹ • ((1 : Matrix n n ℂ) + 1) = 1 := by
    rw [← two_smul ℂ (1 : Matrix n n ℂ), smul_smul,
      inv_mul_cancel₀ (show (2 : ℂ) ≠ 0 by norm_num), one_smul]
  have hMinus : X⁻¹ * (X - 1) ^ 2 = (X + X⁻¹) - (1 + 1) := by
    calc
      X⁻¹ * (X - 1) ^ 2 = X⁻¹ * (X * X - X - X + 1) := by
        congr 1
        noncomm_ring
      _ = (X + X⁻¹) - (1 + 1) := by
        simp only [mul_add, mul_sub, ← mul_assoc, hInv, one_mul, mul_one]
        abel
  have hPlus : X⁻¹ * (X + 1) ^ 2 = (X + X⁻¹) + (1 + 1) := by
    calc
      X⁻¹ * (X + 1) ^ 2 = X⁻¹ * (X * X + X + X + 1) := by
        congr 1
        noncomm_ring
      _ = (X + X⁻¹) + (1 + 1) := by
        simp only [mul_add, ← mul_assoc, hInv, one_mul, mul_one]
        abel
  exact ⟨by rw [hMinus, smul_sub, hHalf], by rw [hPlus, smul_add, hHalf]⟩

/-- For the actual Newton step, invertibility of `X` and `X + 1` implies invertibility
of `Y + 1`, and the new Cayley transform is the square of the original one.
Math Workspace anchor: h-96d274240de0b8c4 -/
theorem matrix_newton_cayley_square {n : Type*} [Fintype n] [DecidableEq n]
    (X : Matrix n n ℂ) (hX : IsUnit X) (hPlus : IsUnit (X + 1)) :
    let Y := (2 : ℂ)⁻¹ • (X + X⁻¹)
    let D := (X - 1) * (X + 1)⁻¹
    IsUnit (Y + 1) ∧ (Y - 1) * (Y + 1)⁻¹ = D ^ 2 := by
  intro Y D
  let F := algebraMap ℂ (Matrix n n ℂ) ((2 : ℂ)⁻¹) * X⁻¹
  obtain ⟨hMinusFact, hPlusFact⟩ := matrix_newton_step_factors X hX
  have hFMinus : Y - 1 = F * (X - 1) ^ 2 := by
    simpa only [Y, F, Algebra.smul_def, mul_assoc] using hMinusFact
  have hFPlus : Y + 1 = F * (X + 1) ^ 2 := by
    simpa only [Y, F, Algebra.smul_def, mul_assoc] using hPlusFact
  have hScalar : IsUnit ((2 : ℂ)⁻¹) := isUnit_iff_ne_zero.mpr (by norm_num)
  have hYPlus : IsUnit (Y + 1) := by
    rw [hFPlus]
    exact ((hScalar.map (algebraMap ℂ (Matrix n n ℂ))).mul
      (Matrix.isUnit_nonsing_inv_iff.mpr hX)).mul (hPlus.pow 2)
  have hXZ : Commute X (X + 1) := (Commute.refl X).add_right (Commute.one_right X)
  have hXD : Commute X D :=
    ((Commute.refl X).sub_right (Commute.one_right X)).mul_right (commute_nonsing_inverse hXZ hPlus)
  have hDZ : Commute D (X + 1) := hXD.symm.add_right (Commute.one_right D)
  have hDF : Commute D F :=
    (Algebra.commute_algebraMap_right _ D).mul_right (commute_nonsing_inverse hXD.symm hX)
  have hDZval : D * (X + 1) = X - 1 := by
    change ((X - 1) * (X + 1)⁻¹) * (X + 1) = X - 1
    rw [mul_assoc, Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hPlus), mul_one]
  have hPow : D ^ 2 * (X + 1) ^ 2 = (X - 1) ^ 2 := by
    rw [← hDZ.mul_pow 2, hDZval]
  have hCancel : D ^ 2 * (Y + 1) = Y - 1 := by
    calc
      D ^ 2 * (Y + 1) = D ^ 2 * (F * (X + 1) ^ 2) := by rw [hFPlus]
      _ = F * (D ^ 2 * (X + 1) ^ 2) := by rw [← mul_assoc, (hDF.pow_left 2).eq, mul_assoc]
      _ = Y - 1 := by rw [hPow, ← hFMinus]
  refine ⟨hYPlus, ?_⟩
  rw [← hCancel, mul_assoc, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hYPlus), mul_one]

end MathLibrary.LinearAlgebra
