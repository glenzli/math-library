import MathLibrary.LinearAlgebra.TraceNewtonCoefficients

set_option autoImplicit false
set_option warningAsError true

namespace MathLibrary.LinearAlgebra

open Matrix Polynomial
open scoped BigOperators Matrix Polynomial

/-- The prescribed triangular matrix has power traces four, fourteen and thirty-four.
The Newton recurrence gives its characteristic coefficients and determinant.
Math Workspace anchor: h-2d48f176530387df -/
theorem triangular_trace_newton_exercise :
    let A : Matrix (Fin 3) (Fin 3) ℂ := !![2, 1, 0; 0, -1, 3; 0, 0, 3]
    A.trace = 4 ∧ (A ^ 2).trace = 14 ∧ (A ^ 3).trace = 34 ∧
      A.charpoly.coeff 2 = -4 ∧ 2 * A.charpoly.coeff 1 = 2 ∧ A.charpoly.coeff 1 = 1 ∧
      3 * A.charpoly.coeff 0 = 18 ∧ A.charpoly.coeff 0 = 6 ∧
      A.charpoly = X ^ 3 - C 4 * X ^ 2 + X + C 6 ∧
      A.det = -6 ∧ A.det = A 0 0 * A 1 1 * A 2 2 := by
  intro A
  have hTrace : A.trace = 4 := by
    norm_num [A, Matrix.trace, Fin.sum_univ_three, Matrix.cons_val_two]
  have hSquareDiag (i : Fin 3) : (A ^ 2) i i = A i i ^ 2 := by
    fin_cases i <;> norm_num [A, pow_two, Matrix.mul_apply, Fin.sum_univ_three, Matrix.cons_val_two]
  have hCubeDiag (i : Fin 3) : (A ^ 3) i i = A i i ^ 3 := by
    rw [show A ^ 3 = A ^ 2 * A by rw [← pow_succ]]
    fin_cases i <;> norm_num [A, pow_two, Matrix.mul_apply, Fin.sum_univ_three, Matrix.cons_val_two]
  have hSquare : (A ^ 2).trace = 14 := by
    simp only [Matrix.trace, Matrix.diag_apply, hSquareDiag]
    norm_num [A, Fin.sum_univ_three, Matrix.cons_val_two]
  have hCube : (A ^ 3).trace = 34 := by
    simp only [Matrix.trace, Matrix.diag_apply, hCubeDiag]
    norm_num [A, Fin.sum_univ_three, Matrix.cons_val_two]
  let c (k : ℕ) := A.charpoly.coeff (3 - k)
  obtain ⟨hc0, hNewton, _⟩ := trace_newton_coefficients A
  change c 0 = 1 at hc0
  change (∀ k : ℕ, 1 ≤ k → k ≤ 3 →
    (k : ℂ) * c k + ∑ j ∈ Finset.Icc 1 k, c (k - j) * (A ^ j).trace = 0 ∧
      c k = -(∑ j ∈ Finset.Icc 1 k, c (k - j) * (A ^ j).trace) / (k : ℂ)) at hNewton
  have hFirst : Finset.Icc 1 1 = ({1} : Finset ℕ) := by decide
  have hSecond : Finset.Icc 1 2 = ({1, 2} : Finset ℕ) := by decide
  have hThird : Finset.Icc 1 3 = ({1, 2, 3} : Finset ℕ) := by decide
  have hc1 : c 1 = -4 := by
    rw [(hNewton 1 (by decide) (by decide)).2, hFirst]
    norm_num [hc0, hTrace]
  have hc2 : c 2 = 1 := by
    rw [(hNewton 2 (by decide) (by decide)).2, hSecond]
    norm_num [Finset.sum_insert, hc0, hc1, hTrace, hSquare]
  have hc3 : c 3 = 6 := by
    rw [(hNewton 3 (by decide) (by decide)).2, hThird]
    norm_num [Finset.sum_insert, hc0, hc1, hc2, hTrace, hSquare, hCube]
  have hLeading : A.charpoly.coeff 3 = 1 := hc0
  have hQuadratic : A.charpoly.coeff 2 = -4 := hc1
  have hLinear : A.charpoly.coeff 1 = 1 := hc2
  have hConst : A.charpoly.coeff 0 = 6 := hc3
  have hPoly : A.charpoly = X ^ 3 - C 4 * X ^ 2 + X + C 6 := by
    ext k
    rw [coeff_add, coeff_add, coeff_sub, coeff_X_pow, coeff_C_mul_X_pow, coeff_X, coeff_C]
    have hIndex : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ 3 < k := by omega
    rcases hIndex with rfl | rfl | rfl | rfl | hBeyond
    · norm_num [hConst]
    · norm_num [hLinear]
    · norm_num [hQuadratic]
    · norm_num [hLeading]
    · have hDegree : A.charpoly.natDegree = 3 := by
        rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
      have hDegreeLt : A.charpoly.natDegree < k := by omega
      rw [coeff_eq_zero_of_natDegree_lt hDegreeLt]
      have h0 : k ≠ 0 := by omega
      have h1 : 1 ≠ k := by omega
      have h2 : k ≠ 2 := by omega
      have h3 : k ≠ 3 := by omega
      simp [h0, h1, h2, h3]
  have hDet : A.det = -6 := by
    rw [Matrix.det_eq_sign_charpoly_coeff, Fintype.card_fin, hConst]
    norm_num
  have hTriangular : A.BlockTriangular id := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; exact (by decide : ¬ _) hij)
  have hDetProduct : A.det = A 0 0 * A 1 1 * A 2 2 := by
    rw [Matrix.det_of_upperTriangular hTriangular, Fin.prod_univ_three]
  exact ⟨hTrace, hSquare, hCube, hQuadratic, by rw [hLinear]; norm_num, hLinear,
    by rw [hConst]; norm_num, hConst, hPoly, hDet, hDetProduct⟩

end MathLibrary.LinearAlgebra
