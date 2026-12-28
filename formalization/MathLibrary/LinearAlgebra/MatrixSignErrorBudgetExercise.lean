import MathLibrary.LinearAlgebra.MatrixSignNewtonLocalError

set_option autoImplicit false

namespace MathLibrary.LinearAlgebra

open Matrix
open scoped Matrix.Norms.L2Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The actual next-step bound under the given error and inverse-norm budgets, with its exact
strictness criterion and the zero-error case.
Math Workspace anchor: h-36324cb2fe72af24 -/
theorem matrix_sign_newton_error_budget (A : Matrix ι ι ℂ)
    (hA : ∀ z : ℂ, Module.End.HasEigenvalue A.mulVecLin z → z.re ≠ 0)
    (j : ℕ) (δ M : ℝ) :
    let X := matrix_sign_newton_iterate A
    let S := matrix_sign A hA
    ‖X j - S‖ ≤ δ → ‖(X j)⁻¹‖ ≤ M →
      ‖X (j + 1) - S‖ ≤ (1 / 2 : ℝ) * M * δ ^ 2 ∧
      ((1 / 2 : ℝ) * M * δ ^ 2 < δ ↔ 0 < δ ∧ M * δ < 2) ∧
      (δ = 0 → ∀ k : ℕ, X (j + k) = S) := by
  intro X S hδ hM
  have hδ0 : 0 ≤ δ := (norm_nonneg _).trans hδ
  have hM0 : 0 ≤ M := (norm_nonneg _).trans hM
  obtain ⟨hStep,hNorm,_,_,_⟩ := matrix_sign_newton_local_quadratic A hA
  have hSquare : ‖X j - S‖ ^ 2 ≤ δ ^ 2 := by
    simpa only [pow_two] using mul_le_mul hδ hδ (norm_nonneg _) hδ0
  have hBound : ‖X (j + 1) - S‖ ≤ (1 / 2 : ℝ) * M * δ ^ 2 := by
    refine (hNorm j).trans ?_
    exact mul_le_mul (mul_le_mul_of_nonneg_left hM (by norm_num)) hSquare (by positivity)
      (mul_nonneg (by norm_num) hM0)
  have hFactor : (1 / 2 : ℝ) * M * δ ^ 2 = ((1 / 2 : ℝ) * M * δ) * δ := by ring
  have hStrict : (1 / 2 : ℝ) * M * δ ^ 2 < δ ↔ 0 < δ ∧ M * δ < 2 := by
    constructor
    · intro h
      have hd : 0 < δ := lt_of_le_of_ne hδ0 (fun h0 => by simp [← h0] at h)
      rw [hFactor] at h
      have hLeft : ((1 / 2 : ℝ) * M * δ) * δ < 1 * δ := by simpa only [one_mul] using h
      have hr := lt_of_mul_lt_mul_right hLeft hd.le
      exact ⟨hd, by linarith⟩
    · rintro ⟨hd,hr⟩
      have hLeft : (1 / 2 : ℝ) * M * δ < 1 := by linarith
      rw [hFactor]
      simpa only [one_mul] using mul_lt_mul_of_pos_right hLeft hd
  refine ⟨hBound,hStrict,?_⟩
  intro h0 k
  have hEq : X j = S := sub_eq_zero.mp (norm_eq_zero.mp
    (le_antisymm (by simpa only [h0] using hδ) (norm_nonneg _)))
  induction k with
  | zero => simpa only [Nat.add_zero] using hEq
  | succ k ih =>
    apply sub_eq_zero.mp
    have hk : X (j + k + 1) - S = (2 : ℂ)⁻¹ • ((X (j + k))⁻¹ * (X (j + k) - S) ^ 2) := hStep (j + k)
    rw [Nat.add_succ,hk,ih,sub_self,zero_pow (by decide : (2 : ℕ) ≠ 0),mul_zero,smul_zero]

end MathLibrary.LinearAlgebra
