import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Jacobi's coefficient formula at a singular matrix

The two-by-two coefficient identity uses the cofactor adjugate over a
commutative ring. The textbook complex pencil is also expanded directly.
-/

namespace MathLibrary.LinearAlgebra

open Matrix Polynomial

private theorem det_two_by_two_affine_pencil {K : Type*} [CommRing K]
    (Q H : Matrix (Fin 2) (Fin 2) K) :
    (Q.map C + (X : K[X]) • H.map C).det =
      C Q.det + C (Q.adjugate * H).trace * X + C H.det * X ^ 2 := by
  simp [Matrix.det_fin_two, Matrix.trace_fin_two, Matrix.adjugate_fin_two, Matrix.vecMul,
    dotProduct, Fin.sum_univ_two, smul_eq_mul]
  ring

/-- The actual cofactor adjugate and Jacobi coefficient of the singular
complex two-by-two pencil in Exercise 200.4, with independent expansion.

Math Workspace anchor: h-bc8ef44f46876130 -/
theorem exercise_200_4_singular_jacobi_coefficient :
    let Q : Matrix (Fin 2) (Fin 2) ℂ := !![1, 2; 2, 4]
    let H : Matrix (Fin 2) (Fin 2) ℂ := !![2, 1; -1, 3]
    let P := (Q.map C + (X : ℂ[X]) • H.map C).det
    Q.det = 0 ∧ ¬IsUnit Q ∧
      Q.adjugate = !![4, -2; -2, 1] ∧
      Q.adjugate * H = !![10, -2; -5, 1] ∧
      (Q.adjugate * H).trace = 11 ∧
      P.coeff 1 = (Q.adjugate * H).trace ∧
      P.derivative.eval 0 = (Q.adjugate * H).trace ∧
      P.coeff 1 = 11 ∧
      P = C 11 * X + C 7 * X ^ 2 ∧
      ∀ t : ℂ, (Q + t • H).det = 11 * t + 7 * t ^ 2 := by
  intro Q H P
  have hDet : Q.det = 0 := by
    norm_num [Q, Matrix.det_fin_two]
  have hSingular : ¬IsUnit Q := by
    intro h
    have hUnit : IsUnit Q.det := h.map Matrix.detMonoidHom
    rw [hDet] at hUnit
    exact not_isUnit_zero hUnit
  have hAdj : Q.adjugate = !![4, -2; -2, 1] := by
    norm_num [Q, Matrix.adjugate_fin_two]
  have hProduct : Q.adjugate * H = !![10, -2; -5, 1] := by
    rw [hAdj]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [H, Matrix.mul_apply, Fin.sum_univ_two]
  have hTrace : (Q.adjugate * H).trace = 11 := by
    rw [hProduct]
    norm_num [Matrix.trace_fin_two]
  have hCoeff : P.coeff 1 = (Q.adjugate * H).trace := by
    dsimp only [P]
    rw [det_two_by_two_affine_pencil]
    simp
  have hDerivative : P.derivative.eval 0 = (Q.adjugate * H).trace := by
    rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_derivative]
    simpa using hCoeff
  have hExpand : P = C 11 * X + C 7 * X ^ 2 := by
    norm_num [P, Q, H, Matrix.det_fin_two, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      map_ofNat]
    ring
  have hValue (t : ℂ) : (Q + t • H).det = 11 * t + 7 * t ^ 2 := by
    have hEval : P.eval t = (Q + t • H).det := by
      change evalRingHom t (Q.map C + (X : ℂ[X]) • H.map C).det = _
      rw [RingHom.map_det]
      congr 1
      ext i j
      simp [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      exact mul_comm _ _
    simp [← hEval, hExpand]
  exact ⟨hDet, hSingular, hAdj, hProduct, hTrace, hCoeff, hDerivative, hCoeff.trans hTrace,
    hExpand, hValue⟩

end MathLibrary.LinearAlgebra
