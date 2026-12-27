import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

namespace MathLibrary.LinearAlgebra

noncomputable section

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

local instance fractionalExerciseCStarAlgebra (n : Type*) [Fintype n] [DecidableEq n] :
    CStarAlgebra (Matrix n n ℂ) where

/-- Exercise 177.3 and its answer, including the actual inverse, fractional value, Schur
complement and exact semidefinite threshold with equality allowed.
Math Workspace anchor: h-8154f0743b1243d3 -/
theorem exercise_177_3_fractional_value_and_threshold :
    let A : Matrix (Fin 1) (Fin 2) ℂ := !![1, 2]
    let B : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![1, 2]
    B⁻¹ = Matrix.diagonal ![1, (1 / 2 : ℂ)] ∧
      A * B⁻¹ * Aᴴ = Matrix.diagonal (fun _ : Fin 1 => (3 : ℂ)) ∧
      ∀ T : ℝ,
        let D := Matrix.diagonal (fun _ : Fin 1 => (T : ℂ))
        D - A * B⁻¹ * Aᴴ = Matrix.diagonal (fun _ : Fin 1 => ((T - 3 : ℝ) : ℂ)) ∧
          ((Matrix.fromBlocks D A Aᴴ B).PosSemidef ↔ 3 ≤ T) := by
  intro A B
  have hB : B.PosDef := by
    apply Matrix.posDef_diagonal_iff.mpr
    intro i
    fin_cases i <;> norm_num [Complex.lt_def]
  have hInv : B⁻¹ = Matrix.diagonal ![1, (1 / 2 : ℂ)] := by
    apply Matrix.inv_eq_right_inv
    change Matrix.diagonal ![1, 2] * Matrix.diagonal ![1, (1 / 2 : ℂ)] = 1
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.diagonal_apply, Matrix.one_apply]
  have hValue : A * B⁻¹ * Aᴴ = Matrix.diagonal (fun _ : Fin 1 => (3 : ℂ)) := by
    ext i j
    fin_cases i
    fin_cases j
    norm_num [A, hInv, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply,
      Matrix.vecMul_diagonal, Complex.star_def, Fin.sum_univ_two, map_ofNat]
  refine ⟨hInv, hValue, ?_⟩
  intro T D
  have hGap : D - A * B⁻¹ * Aᴴ = Matrix.diagonal (fun _ : Fin 1 => ((T - 3 : ℝ) : ℂ)) := by
    rw [hValue]
    ext i j
    fin_cases i
    fin_cases j
    simp [D, Complex.ofReal_sub]
  refine ⟨hGap, ?_⟩
  letI : Invertible B := hB.isUnit.invertible
  rw [Matrix.PosDef.fromBlocks₂₂ D A hB, hGap, Matrix.posSemidef_diagonal_iff]
  exact ⟨fun h => sub_nonneg.mp (Complex.zero_le_real.mp (h 0)),
    fun h _ => Complex.zero_le_real.mpr (sub_nonneg.mpr h)⟩

/-- Exercise 177.4 and its answer, using the genuine inverse of the positive square root
and the standard Gram kernel and rank results.
Math Workspace anchor: h-a28e3b7826a1c06f -/
theorem exercise_177_4_fractional_gram_rank {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (A : Matrix m n ℂ) {B : Matrix n n ℂ} (hB : B.PosDef) :
    let C := A * (CFC.sqrt B)⁻¹
    A * B⁻¹ * Aᴴ = C * Cᴴ ∧ (A * B⁻¹ * Aᴴ).PosSemidef ∧
      LinearMap.ker (C * Cᴴ).mulVecLin = LinearMap.ker Cᴴ.mulVecLin ∧
      (A * B⁻¹ * Aᴴ).rank = A.rank := by
  intro C
  let R := CFC.sqrt B
  have hR : R.PosDef := hB.isStrictlyPositive.sqrt.posDef
  have hRInv : IsUnit R⁻¹ := Matrix.isUnit_nonsing_inv_iff.mpr hR.isUnit
  have hRInvAdj : (R⁻¹)ᴴ = R⁻¹ := hR.inv.isHermitian.eq
  have hRSquare : R * R = B := CFC.sqrt_mul_sqrt_self B hB.posSemidef.nonneg
  have hInverseSquare : R⁻¹ * R⁻¹ = B⁻¹ := by rw [← Matrix.mul_inv_rev, hRSquare]
  have hGram : A * B⁻¹ * Aᴴ = C * Cᴴ := by
    change A * B⁻¹ * Aᴴ = (A * R⁻¹) * (A * R⁻¹)ᴴ
    rw [Matrix.conjTranspose_mul, hRInvAdj, ← hInverseSquare]
    simp only [Matrix.mul_assoc]
  have hKernel : LinearMap.ker (C * Cᴴ).mulVecLin = LinearMap.ker Cᴴ.mulVecLin := by
    simpa only [Matrix.conjTranspose_conjTranspose] using
      Matrix.ker_mulVecLin_conjTranspose_mul_self Cᴴ
  have hRank : C.rank = A.rank :=
    Matrix.rank_mul_eq_left_of_isUnit_det R⁻¹ A ((Matrix.isUnit_iff_isUnit_det _).mp hRInv)
  refine ⟨hGram, hGram ▸ Matrix.posSemidef_self_mul_conjTranspose C, hKernel, ?_⟩
  rw [hGram, Matrix.rank_self_mul_conjTranspose, hRank]

end

end MathLibrary.LinearAlgebra
