import MathLibrary.LinearAlgebra.FaddeevAdjugate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Abel

/-!
# Faddeev–LeVerrier and the resolvent of a nilpotent Jordan block

Evaluate the existing recursion on the textbook block. The published adjugate
formula then gives the polynomial entries and the inverse at every nonzero
complex parameter.
-/

namespace MathLibrary.LinearAlgebra

open Matrix Polynomial
open scoped BigOperators

/-- Exact recurrence states, adjugate and resolvent of the nilpotent Jordan block
in Exercise 200.2.

Math Workspace anchor: h-ed3a881a35c5a127 -/
theorem exercise_200_2_nilpotent_faddeev_resolvent :
    let J : Matrix (Fin 3) (Fin 3) ℂ := !![0, 1, 0; 0, 0, 1; 0, 0, 0]
    J ^ 2 = !![0, 0, 1; 0, 0, 0; 0, 0, 0] ∧ J ^ 3 = 0 ∧
      (∀ k : ℕ, 0 < k → (J ^ k).trace = 0) ∧ J.charpoly = X ^ 3 ∧
      faddeev_leverrier_state J 0 = (1, 1) ∧
      faddeev_leverrier_state J 1 = (0, J) ∧
      faddeev_leverrier_state J 2 = (0, J ^ 2) ∧
      faddeev_leverrier_state J 3 = (0, 0) ∧
      J.charmatrix.adjugate = !![X ^ 2, X, 1; 0, X ^ 2, X; 0, 0, X ^ 2] ∧
      (∀ z : ℂ, let Z := z • (1 : Matrix (Fin 3) (Fin 3) ℂ) - J
        Z.det = z ^ 3 ∧ Z.adjugate = z ^ 2 • 1 + z • J + J ^ 2 ∧
          Z.adjugate = !![z ^ 2, z, 1; 0, z ^ 2, z; 0, 0, z ^ 2]) ∧
      ∀ z : ℂ, z ≠ 0 →
        let Z := z • (1 : Matrix (Fin 3) (Fin 3) ℂ) - J
        let Y := z⁻¹ • (1 : Matrix (Fin 3) (Fin 3) ℂ) + (z⁻¹) ^ 2 • J + (z⁻¹) ^ 3 • J ^ 2
        IsUnit Z ∧ Z⁻¹ = (z ^ 3)⁻¹ • Z.adjugate ∧ Z⁻¹ = Y ∧ Z * Y = 1 ∧ Y * Z = 1 := by
  intro J
  have hSquare : J ^ 2 = !![0, 0, 1; 0, 0, 0; 0, 0, 0] := by
    rw [pow_two]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [J, Matrix.mul_apply, Fin.sum_univ_three, Matrix.cons_val_two]
  have hCube : J ^ 3 = 0 := by
    change J ^ (2 + 1 : ℕ) = 0
    rw [pow_succ, hSquare]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [J, Matrix.mul_apply, Fin.sum_univ_three, Matrix.cons_val_two]
  have hTrace : J.trace = 0 := by
    norm_num [J, Matrix.trace, Fin.sum_univ_three, Matrix.cons_val_two]
  have hTraceSquare : (J ^ 2).trace = 0 := by
    rw [hSquare]
    norm_num [Matrix.trace, Fin.sum_univ_three, Matrix.cons_val_two]
  have hTraces (k : ℕ) (hk : 0 < k) : (J ^ k).trace = 0 := by
    by_cases hSmall : k < 3
    · have hCases : k = 1 ∨ k = 2 := by omega
      rcases hCases with rfl | rfl
      · simpa only [pow_one] using hTrace
      · exact hTraceSquare
    · have hDecomp : k = 3 + (k - 3) := by omega
      rw [hDecomp, pow_add, hCube, Matrix.zero_mul, Matrix.trace_zero]
  have hTriangular : J.BlockTriangular id := by
    intro i j h
    fin_cases i <;> fin_cases j <;> norm_num at h
    all_goals norm_num [J]
  have hChar : J.charpoly = X ^ 3 := by
    rw [Matrix.charpoly_of_upperTriangular J hTriangular]
    simp [J, Fin.prod_univ_three, pow_succ]
  have hState0 : faddeev_leverrier_state J 0 = (1, 1) := rfl
  have hState1 : faddeev_leverrier_state J 1 = (0, J) := by
    rw [faddeev_leverrier_state, hState0]
    simp [hTrace]
  have hState2 : faddeev_leverrier_state J 2 = (0, J ^ 2) := by
    rw [faddeev_leverrier_state, hState1]
    simp [← pow_two, hTraceSquare]
  have hState3 : faddeev_leverrier_state J 3 = (0, 0) := by
    apply Prod.ext
    · rw [(faddeev_leverrier_correct J).1 3 le_rfl, hChar]
      simp
    · exact (faddeev_leverrier_correct J).2
  have hAdj (z : ℂ) : (z • (1 : Matrix (Fin 3) (Fin 3) ℂ) - J).adjugate =
      z ^ 2 • 1 + z • J + J ^ 2 := by
    simpa [Finset.sum_range_succ, hState0, hState1, hState2] using faddeev_adjugate J z
  have hEntries (z : ℂ) : (z • (1 : Matrix (Fin 3) (Fin 3) ℂ) - J).adjugate =
      !![z ^ 2, z, 1; 0, z ^ 2, z; 0, 0, z ^ 2] := by
    rw [hAdj, hSquare]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [J, Matrix.one_apply, smul_eq_mul]
  have hPoly : J.charmatrix.adjugate = !![X ^ 2, X, 1; 0, X ^ 2, X; 0, 0, X ^ 2] := by
    apply Matrix.ext
    intro i j
    apply Polynomial.funext
    intro z
    have hEval :
        J.charmatrix.map (Polynomial.evalRingHom z) = z • (1 : Matrix (Fin 3) (Fin 3) ℂ) - J := by
      ext a b
      by_cases hab : a = b <;> simp [Matrix.charmatrix, smul_eq_mul, hab]
    change (J.charmatrix.adjugate.map (Polynomial.evalRingHom z)) i j =
      ((!![X ^ 2, X, 1; 0, X ^ 2, X; 0, 0, X ^ 2] : Matrix (Fin 3) (Fin 3) ℂ[X]).map
        (Polynomial.evalRingHom z)) i j
    have hMap := (Polynomial.evalRingHom z).map_adjugate J.charmatrix
    simp only [RingHom.mapMatrix_apply] at hMap
    rw [hMap, hEval, hEntries]
    fin_cases i <;> fin_cases j <;> simp
  have hDet (z : ℂ) : (z • (1 : Matrix (Fin 3) (Fin 3) ℂ) - J).det = z ^ 3 := by
    rw [Matrix.smul_one_eq_diagonal, ← Matrix.scalar_apply, ← Matrix.eval_charpoly, hChar]
    simp
  refine ⟨hSquare, hCube, hTraces, hChar, hState0, hState1, hState2, hState3, hPoly,
    fun z => ⟨hDet z, hAdj z, hEntries z⟩, ?_⟩
  intro z hz Z Y
  have hDetUnit : IsUnit Z.det := by
    change IsUnit (z • (1 : Matrix (Fin 3) (Fin 3) ℂ) - J).det
    rw [hDet]
    exact isUnit_iff_ne_zero.mpr (pow_ne_zero _ hz)
  have hUnit : IsUnit Z := Z.isUnit_iff_isUnit_det.mpr hDetUnit
  have hScaledAdj : Z⁻¹ = (z ^ 3)⁻¹ • Z.adjugate := by
    have hZ : Z.det = z ^ 3 := hDet z
    rw [Matrix.inv_def, hZ, Ring.inverse_eq_inv]
  have hMulSquare : J * J = J ^ 2 := (pow_two J).symm
  have hMulCube : J * J ^ 2 = 0 := by rw [← pow_succ', hCube]
  have hz₁ : z⁻¹ * z = 1 := inv_mul_cancel₀ hz
  have hz₂ : (z⁻¹) ^ 2 * z = z⁻¹ := by
    rw [pow_two, mul_assoc, hz₁, mul_one]
  have hz₃ : (z⁻¹) ^ 3 * z = (z⁻¹) ^ 2 := by
    rw [pow_succ, mul_assoc, hz₁, mul_one]
  have hLeft : Z * Y = 1 := by
    simp only [Z, Y, sub_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
      Matrix.mul_one, smul_smul, hMulSquare, hMulCube, hz₁, hz₂, hz₃, one_smul, smul_zero,
      add_zero]
    abel
  have hInverse : Z⁻¹ = Y := Matrix.inv_eq_right_inv hLeft
  have hRight : Y * Z = 1 := by
    rw [← hInverse, Matrix.nonsing_inv_mul _ hDetUnit]
  exact ⟨hUnit, hScaledAdj, hInverse, hLeft, hRight⟩

end MathLibrary.LinearAlgebra
