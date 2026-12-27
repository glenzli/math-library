import MathLibrary.LinearAlgebra.MatrixPerspectiveSpecialFunctions
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

namespace MathLibrary.LinearAlgebra

noncomputable section

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

local instance perspectiveExerciseRealNormedSpace (n : Type*) [Fintype n] [DecidableEq n] :
    NormedSpace ℝ (Matrix n n ℂ) := NormedSpace.restrictScalars ℝ ℂ (Matrix n n ℂ)

local instance perspectiveExerciseCStarAlgebra (n : Type*) [Fintype n] [DecidableEq n] :
    CStarAlgebra (Matrix n n ℂ) where

private theorem exercise_diagonal_inverse {n : Type*} [Fintype n] [DecidableEq n]
    (a : n → ℂ) (ha : ∀ i, a i ≠ 0) :
    (Matrix.diagonal a)⁻¹ = Matrix.diagonal (fun i => (a i)⁻¹) := by
  apply Matrix.inv_eq_right_inv
  rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext i
  exact mul_inv_cancel₀ (ha i)

/-- Exercise 177.1 and its answer, with the actual normalized diagonal, CFC values and
square and inverse perspectives, including the scalar formulas along both coordinates.
Math Workspace anchor: h-80e5bbbdf9f0acaf -/
theorem exercise_177_1_diagonal_perspectives :
    let A : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![2, 6]
    let B : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![1, 3]
    let C := matrixPerspectiveNormalized A B
    A * B = B * A ∧ C = Matrix.diagonal ![2, 2] ∧
      cfc (fun x : ℝ => x ^ 2) C = Matrix.diagonal ![4, 4] ∧
      cfc (fun x : ℝ => x⁻¹) C = Matrix.diagonal ![1 / 2, 1 / 2] ∧
      matrixPerspectiveCfc (fun x => x ^ 2) A B = Matrix.diagonal ![4, 12] ∧
      matrixPerspectiveCfc (fun x => x⁻¹) A B = Matrix.diagonal ![1 / 2, 3 / 2] ∧
      ∀ i, (matrixPerspectiveCfc (fun x => x ^ 2) A B) i i = (A i i) ^ 2 / B i i ∧
        (matrixPerspectiveCfc (fun x => x⁻¹) A B) i i = (B i i) ^ 2 / A i i := by
  intro A B C
  have hA : A.PosDef := by
    apply Matrix.posDef_diagonal_iff.mpr
    intro i
    fin_cases i <;> norm_num [Complex.lt_def]
  have hB : B.PosDef := by
    apply Matrix.posDef_diagonal_iff.mpr
    intro i
    fin_cases i <;> norm_num [Complex.lt_def]
  have hCommute : A * B = B * A :=
    (Matrix.commute_diagonal ![(2 : ℂ), 6] ![(1 : ℂ), 3]).eq
  have hMultiple : A = (2 : ℂ) • B := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [A, B, Matrix.smul_apply, Matrix.diagonal_apply]
  let R := CFC.sqrt B
  have hR : R.PosDef := hB.isStrictlyPositive.sqrt.posDef
  have hRUnit := (Matrix.isUnit_iff_isUnit_det R).mp hR.isUnit
  have hRsq : R * R = B := CFC.sqrt_mul_sqrt_self B hB.posSemidef.nonneg
  have hNormalizeB : R⁻¹ * B * R⁻¹ = 1 := by
    calc
      _ = (R⁻¹ * R) * (R * R⁻¹) := by rw [← hRsq]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [Matrix.nonsing_inv_mul R hRUnit, Matrix.mul_nonsing_inv R hRUnit, Matrix.mul_one]
  have hNorm : C = Matrix.diagonal ![2, 2] := by
    change R⁻¹ * A * R⁻¹ = _
    rw [hMultiple, Matrix.mul_smul, Matrix.smul_mul, hNormalizeB]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.smul_apply, Matrix.one_apply, Matrix.diagonal_apply]
  let N : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![2, 2]
  have hN : N.PosDef := by
    apply Matrix.posDef_diagonal_iff.mpr
    intro i
    fin_cases i <;> norm_num [Complex.lt_def]
  have hNormSquare : cfc (fun x : ℝ => x ^ 2) C = Matrix.diagonal ![4, 4] := by
    rw [hNorm]
    change cfc (fun x : ℝ => x ^ 2) N = _
    have hPow : cfc (fun x : ℝ => x ^ 2) N = N ^ 2 := by
      simpa only [id_eq, cfc_id ℝ N hN.isHermitian.isSelfAdjoint] using
        cfc_pow (id : ℝ → ℝ) 2 N continuousOn_id hN.isHermitian.isSelfAdjoint
    rw [hPow]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [N, pow_two, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
  have hNormInverse : cfc (fun x : ℝ => x⁻¹) C = Matrix.diagonal ![1 / 2, 1 / 2] := by
    rw [hNorm]
    change cfc (fun x : ℝ => x⁻¹) N = _
    rw [cfc_ringInverse_id N hN.isUnit hN.isHermitian.isSelfAdjoint, ← Matrix.nonsing_inv_eq_ringInverse]
    dsimp only [N]
    rw [exercise_diagonal_inverse _ (fun i => by fin_cases i <;> norm_num)]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.diagonal_apply, one_div]
  have hAInv : A⁻¹ = Matrix.diagonal ![(1 / 2 : ℂ), 1 / 6] := by
    dsimp only [A]
    rw [exercise_diagonal_inverse _ (fun i => by fin_cases i <;> norm_num)]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.diagonal_apply, one_div]
  have hBInv : B⁻¹ = Matrix.diagonal ![(1 : ℂ), 1 / 3] := by
    dsimp only [B]
    rw [exercise_diagonal_inverse _ (fun i => by fin_cases i <;> norm_num)]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.diagonal_apply, one_div]
  have hSquare : matrixPerspectiveCfc (fun x => x ^ 2) A B = Matrix.diagonal ![4, 12] := by
    rw [square_matrix_perspective_eq hA.isHermitian hB, hBInv]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [A, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
  have hInverse : matrixPerspectiveCfc (fun x => x⁻¹) A B = Matrix.diagonal ![1 / 2, 3 / 2] := by
    rw [inverse_matrix_perspective_eq hA hB, hAInv]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [B, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
  refine ⟨hCommute, hNorm, hNormSquare, hNormInverse, hSquare, hInverse, ?_⟩
  intro i
  rw [hSquare, hInverse]
  fin_cases i <;> norm_num [A, B, Matrix.diagonal_apply]

private def scalarPerspectiveMatrix (a : ℝ) : Matrix (Fin 1) (Fin 1) ℂ :=
  Matrix.diagonal fun _ => (a : ℂ)

private theorem scalarPerspectiveMatrix_posDef {a : ℝ} (ha : 0 < a) :
    (scalarPerspectiveMatrix a).PosDef :=
  Matrix.posDef_diagonal_iff.mpr fun _ => Complex.zero_lt_real.mpr ha

private theorem scalarPerspectiveMatrix_isHermitian (a : ℝ) :
    (scalarPerspectiveMatrix a).IsHermitian :=
  Matrix.isHermitian_diagonal_of_self_adjoint (fun _ : Fin 1 => (a : ℂ)) (by
    funext i
    exact Complex.conj_ofReal a)

private theorem scalarPerspectiveMatrix_smul (t a : ℝ) :
    t • scalarPerspectiveMatrix a = scalarPerspectiveMatrix (t * a) := by
  ext i j
  fin_cases i
  fin_cases j
  change t • (a : ℂ) = ((t * a : ℝ) : ℂ)
  simp only [Algebra.smul_def, Complex.ofReal_mul]
  rfl

private theorem scalarPerspectiveMatrix_add (a b : ℝ) :
    scalarPerspectiveMatrix a + scalarPerspectiveMatrix b = scalarPerspectiveMatrix (a + b) := by
  ext i j
  fin_cases i
  fin_cases j
  change (a : ℂ) + (b : ℂ) = ((a + b : ℝ) : ℂ)
  exact (Complex.ofReal_add a b).symm

private theorem one_by_one_square_perspective (a b : ℝ) (hb : 0 < b) :
    matrixPerspectiveCfc (fun x => x ^ 2) (scalarPerspectiveMatrix a) (scalarPerspectiveMatrix b) =
      scalarPerspectiveMatrix (a ^ 2 / b) := by
  rw [square_matrix_perspective_eq (scalarPerspectiveMatrix_isHermitian a) (scalarPerspectiveMatrix_posDef hb)]
  have hInv : (scalarPerspectiveMatrix b)⁻¹ = scalarPerspectiveMatrix b⁻¹ := by
    dsimp only [scalarPerspectiveMatrix]
    rw [exercise_diagonal_inverse _ (fun _ => Complex.ofReal_ne_zero.mpr hb.ne')]
    simp only [Complex.ofReal_inv]
  rw [hInv]
  simp only [scalarPerspectiveMatrix, Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  simp only [div_eq_mul_inv, pow_two, Complex.ofReal_mul, Complex.ofReal_inv]
  ac_rfl

/-- Exercise 177.2 and its answer. The two actual one-by-one pairs give the stated
midpoint inputs, two individual perspective values and the strict Löwner comparison.
Math Workspace anchor: h-cfea887dc0e82cb9 -/
theorem exercise_177_2_strict_square_perspective_midpoint :
    let A₁ := scalarPerspectiveMatrix 2
    let B₁ := scalarPerspectiveMatrix 1
    let A₂ := scalarPerspectiveMatrix 3
    let B₂ := scalarPerspectiveMatrix 4
    let t : ℝ := 1 / 2
    let A := t • A₁ + (1 - t) • A₂
    let B := t • B₁ + (1 - t) • B₂
    let L := matrixPerspectiveCfc (fun x => x ^ 2) A B
    let U := t • matrixPerspectiveCfc (fun x => x ^ 2) A₁ B₁ +
      (1 - t) • matrixPerspectiveCfc (fun x => x ^ 2) A₂ B₂
    A = scalarPerspectiveMatrix (5 / 2) ∧ B = scalarPerspectiveMatrix (5 / 2) ∧
      matrixPerspectiveCfc (fun x => x ^ 2) A₁ B₁ = scalarPerspectiveMatrix 4 ∧
      matrixPerspectiveCfc (fun x => x ^ 2) A₂ B₂ = scalarPerspectiveMatrix (9 / 4) ∧
      L = scalarPerspectiveMatrix (5 / 2) ∧ U = scalarPerspectiveMatrix (25 / 8) ∧ L < U := by
  intro A₁ B₁ A₂ B₂ t A B L U
  have hA : A = scalarPerspectiveMatrix (5 / 2) := by
    change t • scalarPerspectiveMatrix 2 + (1 - t) • scalarPerspectiveMatrix 3 = _
    rw [scalarPerspectiveMatrix_smul, scalarPerspectiveMatrix_smul, scalarPerspectiveMatrix_add]
    exact congrArg scalarPerspectiveMatrix (by norm_num [t])
  have hB : B = scalarPerspectiveMatrix (5 / 2) := by
    change t • scalarPerspectiveMatrix 1 + (1 - t) • scalarPerspectiveMatrix 4 = _
    rw [scalarPerspectiveMatrix_smul, scalarPerspectiveMatrix_smul, scalarPerspectiveMatrix_add]
    exact congrArg scalarPerspectiveMatrix (by norm_num [t])
  have h₁ : matrixPerspectiveCfc (fun x => x ^ 2) A₁ B₁ = scalarPerspectiveMatrix 4 := by
    change matrixPerspectiveCfc (fun x => x ^ 2) (scalarPerspectiveMatrix 2) (scalarPerspectiveMatrix 1) = _
    rw [one_by_one_square_perspective _ _ (by norm_num)]
    exact congrArg scalarPerspectiveMatrix (by norm_num)
  have h₂ : matrixPerspectiveCfc (fun x => x ^ 2) A₂ B₂ = scalarPerspectiveMatrix (9 / 4) := by
    change matrixPerspectiveCfc (fun x => x ^ 2) (scalarPerspectiveMatrix 3) (scalarPerspectiveMatrix 4) = _
    rw [one_by_one_square_perspective _ _ (by norm_num)]
    exact congrArg scalarPerspectiveMatrix (by norm_num)
  have hL : L = scalarPerspectiveMatrix (5 / 2) := by
    change matrixPerspectiveCfc (fun x => x ^ 2) A B = _
    rw [hA, hB, one_by_one_square_perspective _ _ (by norm_num)]
    exact congrArg scalarPerspectiveMatrix (by norm_num)
  have hU : U = scalarPerspectiveMatrix (25 / 8) := by
    change t • matrixPerspectiveCfc (fun x => x ^ 2) A₁ B₁ +
      (1 - t) • matrixPerspectiveCfc (fun x => x ^ 2) A₂ B₂ = _
    rw [h₁, h₂, scalarPerspectiveMatrix_smul, scalarPerspectiveMatrix_smul, scalarPerspectiveMatrix_add]
    exact congrArg scalarPerspectiveMatrix (by norm_num [t])
  have hLe : L ≤ U :=
    (square_matrix_perspective_joint_convex (t := t)
      (scalarPerspectiveMatrix_isHermitian 2) (scalarPerspectiveMatrix_isHermitian 3)
      (scalarPerspectiveMatrix_posDef (a := 1) (by norm_num))
      (scalarPerspectiveMatrix_posDef (a := 4) (by norm_num)) (by norm_num [t]) (by norm_num [t])).2.2.1
  refine ⟨hA, hB, h₁, h₂, hL, hU, lt_of_le_of_ne hLe ?_⟩
  rw [hL, hU]
  intro h
  have hre := congrArg (fun M : Matrix (Fin 1) (Fin 1) ℂ => (M 0 0).re) h
  change (5 / 2 : ℝ) = 25 / 8 at hre
  norm_num at hre

end

end MathLibrary.LinearAlgebra
