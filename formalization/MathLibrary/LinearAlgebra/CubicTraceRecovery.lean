import MathLibrary.LinearAlgebra.TraceNewtonCoefficients
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

set_option autoImplicit false
set_option warningAsError true

namespace MathLibrary.LinearAlgebra

open Polynomial
open scoped BigOperators

private theorem cubic_charpoly_from_traces (A : Matrix (Fin 3) (Fin 3) ℂ)
    (h1 : A.trace = 3) (h2 : (A ^ 2).trace = 5) (h3 : (A ^ 3).trace = 9) :
    A.charpoly = X ^ 3 - C (3 : ℂ) * X ^ 2 + C (2 : ℂ) * X := by
  obtain ⟨hLeading, hNewton, _⟩ := trace_newton_coefficients A
  change A.charpoly.coeff 3 = 1 at hLeading
  have hIccTwo : Finset.Icc (1 : ℕ) 2 = {1, 2} := by decide
  have hIccThree : Finset.Icc (1 : ℕ) 3 = {1, 2, 3} := by decide
  have hCoeff2 : A.charpoly.coeff 2 = -3 := by
    have h := (hNewton 1 (by decide) (by decide)).2
    norm_num [Finset.Icc_self, hLeading, h1] at h
    exact h
  have hCoeff1 : A.charpoly.coeff 1 = 2 := by
    have h := (hNewton 2 (by decide) (by decide)).2
    norm_num [hIccTwo, Finset.sum_insert, hLeading, hCoeff2, h1, h2] at h
    exact h
  have hCoeff0 : A.charpoly.coeff 0 = 0 := by
    have h := (hNewton 3 (by decide) (by decide)).2
    norm_num [hIccThree, Finset.sum_insert, hLeading, hCoeff2, hCoeff1, h1, h2, h3] at h
    exact h
  apply Polynomial.ext
  intro j
  rw [coeff_add, coeff_sub, coeff_X_pow, coeff_C_mul, coeff_X_pow, coeff_C_mul, coeff_X]
  by_cases hj : j ≤ 3
  · interval_cases j <;> norm_num [hCoeff0, hCoeff1, hCoeff2, hLeading]
  · have hDegree : A.charpoly.natDegree = 3 := by simp
    have hlt : A.charpoly.natDegree < j := by omega
    have hj3 : j ≠ 3 := by omega
    have hj2 : j ≠ 2 := by omega
    have hj1 : j ≠ 1 := by omega
    simp [coeff_eq_zero_of_natDegree_lt hlt, hj3, hj2, Ne.symm hj1]

private theorem cubic_trace_recurrence (A : Matrix (Fin 3) (Fin 3) ℂ)
    (hp : A.charpoly = X ^ 3 - C (3 : ℂ) * X ^ 2 + C (2 : ℂ) * X)
    (m : ℕ) (hm : 3 ≤ m) :
    (A ^ m).trace = 3 * (A ^ (m - 1)).trace - 2 * (A ^ (m - 2)).trace := by
  have hEval := Matrix.aeval_self_charpoly A
  rw [hp] at hEval
  have hCH : A ^ 3 - (3 : ℂ) • A ^ 2 + (2 : ℂ) • A = 0 := by
    simpa only [map_add, map_sub, map_mul, map_pow, aeval_C, aeval_X, ← Algebra.smul_def]
      using hEval
  have hPower : A ^ 3 = (3 : ℂ) • A ^ 2 - (2 : ℂ) • A := by
    calc
      _ = (A ^ 3 - (3 : ℂ) • A ^ 2 + (2 : ℂ) • A) +
          ((3 : ℂ) • A ^ 2 - (2 : ℂ) • A) := by abel
      _ = _ := by rw [hCH, zero_add]
  have hM3 : m - 3 + 3 = m := Nat.sub_add_cancel hm
  have hM2 : m - 3 + 2 = m - 1 := by omega
  have hM1 : m - 3 + 1 = m - 2 := by omega
  have hMul := congrArg (fun B => A ^ (m - 3) * B) hPower
  change A ^ (m - 3) * A ^ 3 = A ^ (m - 3) * (_ - _) at hMul
  rw [← pow_add, hM3, mul_sub, Matrix.mul_smul, Matrix.mul_smul,
    ← pow_add, hM2, ← pow_succ, hM1] at hMul
  simpa only [Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul] using congrArg Matrix.trace hMul

/-- Math Workspace anchor: h-8b740962b74a248e
The first three traces determine the actual cubic, its spectrum with multiplicity,
and the subsequent traces via the Cayley–Hamilton recurrence. -/
theorem cubic_trace_recovery (A : Matrix (Fin 3) (Fin 3) ℂ)
    (h1 : A.trace = 3) (h2 : (A ^ 2).trace = 5) (h3 : (A ^ 3).trace = 9) :
    A.charpoly = X ^ 3 - C (3 : ℂ) * X ^ 2 + C (2 : ℂ) * X ∧
      A.charpoly = X * (X - C (1 : ℂ)) * (X - C (2 : ℂ)) ∧
      A.charpoly.roots = ({0} : Multiset ℂ) + {1} + {2} ∧
      (∀ m : ℕ, 3 ≤ m → (A ^ m).trace = 3 * (A ^ (m - 1)).trace - 2 * (A ^ (m - 2)).trace) ∧
      (A ^ 4).trace = 17 ∧ (A ^ 5).trace = 33 := by
  have hp := cubic_charpoly_from_traces A h1 h2 h3
  have hFactor : A.charpoly = X * (X - C (1 : ℂ)) * (X - C (2 : ℂ)) := by
    have hNumeral : C (3 : ℂ) = C 2 + 1 := by
      rw [← map_one (C : ℂ →+* ℂ[X]), ← map_add]
      norm_num
    rw [hp, map_one, hNumeral]
    ring
  have hx : (X : ℂ[X]) ≠ 0 := X_ne_zero
  have hThreeRoots : A.charpoly.roots = ({0} : Multiset ℂ) + {1} + {2} := by
    rw [hFactor, roots_mul (mul_ne_zero (mul_ne_zero hx (X_sub_C_ne_zero 1)) (X_sub_C_ne_zero 2)),
      roots_mul (mul_ne_zero hx (X_sub_C_ne_zero 1)), roots_X, roots_X_sub_C, roots_X_sub_C]
  have hRec := cubic_trace_recurrence A hp
  have h4 : (A ^ 4).trace = 17 := by
    have h := hRec 4 (by decide)
    norm_num [h2, h3] at h
    exact h
  have h5 : (A ^ 5).trace = 33 := by
    have h := hRec 5 (by decide)
    norm_num [h3, h4] at h
    exact h
  exact ⟨hp, hFactor, hThreeRoots, hRec, h4, h5⟩

end MathLibrary.LinearAlgebra
