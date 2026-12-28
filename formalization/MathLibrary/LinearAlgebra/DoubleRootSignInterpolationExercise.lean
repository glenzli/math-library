import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace MathLibrary.LinearAlgebra

open Matrix Polynomial
open scoped Polynomial

/-- The textbook's quadratic representative for the factors at 1 and −1.
Math Workspace anchor: h-73bdd1e62b2e5392 -/
noncomputable def double_root_sign_polynomial : ℂ[X] :=
  1 - C (1 / 2 : ℂ) * (X - C (1 : ℂ)) ^ 2

/-- The congruence at the repeated root requires both the value and the derivative.
Math Workspace anchor: h-73bdd1e62b2e5392 -/
theorem double_root_sign_congruence_iff (p : ℂ[X]) :
    (X - C (1 : ℂ)) ^ 2 ∣ p - 1 ↔ p.eval 1 = 1 ∧ p.derivative.eval 1 = 0 := by
  by_cases h : p - 1 = 0
  · have hp : p = 1 := sub_eq_zero.mp h
    simp [hp]
  rw [← Polynomial.le_rootMultiplicity_iff h,
    show ∀ k : ℕ, 2 ≤ k ↔ 1 < k from fun _ => Iff.rfl,
    Polynomial.one_lt_rootMultiplicity_iff_isRoot h]
  simp only [Polynomial.IsRoot, eval_sub, eval_one, sub_eq_zero, derivative_sub, derivative_one,
    sub_zero]

/-- The specified quadratic has degree two and satisfies both actual primary congruences.
Math Workspace anchor: h-73bdd1e62b2e5392 -/
theorem double_root_sign_polynomial_properties :
    double_root_sign_polynomial.natDegree = 2 ∧
    (X - C (1 : ℂ)) ^ 2 ∣ double_root_sign_polynomial - 1 ∧
    (X - C (-1 : ℂ)) ∣ double_root_sign_polynomial - C (-1 : ℂ) := by
  have hd : (C (1 / 2 : ℂ) * (X - C (1 : ℂ)) ^ 2).natDegree = 2 := by
    rw [Polynomial.natDegree_C_mul (by norm_num), Polynomial.natDegree_pow,
      Polynomial.natDegree_X_sub_C]
  refine ⟨?_, ?_, ?_⟩
  · unfold double_root_sign_polynomial
    rw [Polynomial.natDegree_sub_eq_right_of_natDegree_lt]
    · exact hd
    · rw [hd, Polynomial.natDegree_one]
      decide
  · refine ⟨-C (1 / 2 : ℂ), ?_⟩
    unfold double_root_sign_polynomial
    ring
  · apply Polynomial.dvd_iff_isRoot.2
    norm_num [Polynomial.IsRoot,double_root_sign_polynomial]

/-- On every square-zero tail at eigenvalue 1 the repeated-root congruence kills the tail.
Math Workspace anchor: h-73bdd1e62b2e5392 -/
theorem double_root_congruence_aeval_square_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (N : Matrix ι ι ℂ) (hN : N ^ 2 = 0) (p : ℂ[X])
    (hp : (X - C (1 : ℂ)) ^ 2 ∣ p - 1) :
    aeval (1 + N) p = 1 := by
  obtain ⟨q,hq⟩ := hp
  have hzero : aeval (1 + N) ((X - C (1 : ℂ)) ^ 2) = 0 := by
    simpa only [map_pow, map_sub, aeval_X, aeval_C, map_one, add_sub_cancel_left] using hN
  have he : aeval (1 + N) (p - 1) = 0 := by rw [hq, map_mul, hzero, zero_mul]
  simpa only [map_sub, map_one, sub_eq_zero] using he

/-- The values at both eigenvalues alone leave a nonzero tail on the actual 2×2 Jordan block.
Math Workspace anchor: h-73bdd1e62b2e5392 -/
theorem point_values_leave_jordan_tail :
    let N : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 0, 0]
    N ^ 2 = 0 ∧ (X : ℂ[X]).eval 1 = 1 ∧ (X : ℂ[X]).eval (-1) = -1 ∧
      (aeval (1 + N) (X : ℂ[X]) : Matrix (Fin 2) (Fin 2) ℂ) ≠ 1 := by
  dsimp only
  refine ⟨?_, eval_X, eval_X, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> norm_num [pow_two,Matrix.mul_apply,Fin.sum_univ_two]
  · rw [aeval_X]
    intro h
    have he := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 1) h
    norm_num at he

end MathLibrary.LinearAlgebra
