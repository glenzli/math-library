import MathLibrary.LinearAlgebra.WeightedGeometricMeanFiniteCompression
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases

/-!
# Trace compression of a weighted geometric mean

For the two coordinate columns the range is the genuine one-by-one matrix
algebra. The diagonal inputs in Exercise 178.4 yield a positive gap in this
matrix algebra.
-/

namespace MathLibrary.LinearAlgebra

noncomputable section

open Matrix Set
open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator

local instance traceCompressionRealNormedSpace (n : ℕ) :
    NormedSpace ℝ (Matrix (Fin n) (Fin n) ℂ) :=
  NormedSpace.restrictScalars ℝ ℂ (Matrix (Fin n) (Fin n) ℂ)

local instance traceCompressionCStarAlgebra (n : ℕ) :
    CStarAlgebra (Matrix (Fin n) (Fin n) ℂ) where

private theorem two_coordinate_columns_trace (T : Matrix (Fin 2) (Fin 2) ℂ) :
    finiteMatrixCompression (fun i : Fin 2 => Matrix.single i (0 : Fin 1) (1 : ℂ)) T =
      Matrix.scalar (Fin 1) T.trace := by
  ext i j
  fin_cases i
  fin_cases j
  change (∑ i : Fin 2, (Matrix.single i 0 (1 : ℂ))ᴴ * T * Matrix.single i 0 (1 : ℂ)) 0 0 =
    Matrix.scalar (Fin 1) T.trace 0 0
  simp [Matrix.mul_apply, Matrix.single, Matrix.trace, Matrix.scalar_apply, Fin.sum_univ_two]

private theorem diagonal_mean_trace_inputs_posDef :
    (Matrix.diagonal ![1, 4] : Matrix (Fin 2) (Fin 2) ℂ).PosDef ∧
      (Matrix.diagonal ![4, 1] : Matrix (Fin 2) (Fin 2) ℂ).PosDef := by
  constructor <;> apply Matrix.posDef_diagonal_iff.mpr <;> intro i <;>
    fin_cases i <;> norm_num

private theorem two_by_two_diagonal_mean_half :
    complexWeightedGeometricMean (Matrix.diagonal ![1, 4] : Matrix (Fin 2) (Fin 2) ℂ)
      (Matrix.diagonal ![4, 1]) (1 / 2) = Matrix.diagonal ![2, 2] := by
  have hRoot : CFC.sqrt (Matrix.diagonal ![1, 4] : Matrix (Fin 2) (Fin 2) ℂ) =
      Matrix.diagonal ![1, 2] := by
    apply CFC.sqrt_unique
    · rw [Matrix.diagonal_mul_diagonal]
      congr 1
      ext i
      fin_cases i <;> norm_num
    · apply Matrix.PosSemidef.nonneg
      apply Matrix.posSemidef_diagonal_iff.mpr
      intro i
      fin_cases i <;> norm_num
  have hRootInv : (Matrix.diagonal ![1, 2] : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ =
      Matrix.diagonal ![1, 1 / 2] := by
    apply Matrix.inv_eq_right_inv
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    ext i
    fin_cases i <;> norm_num
  have hNorm :
      matrixPerspectiveNormalized (Matrix.diagonal ![4, 1] : Matrix (Fin 2) (Fin 2) ℂ)
        (Matrix.diagonal ![1, 4]) = Matrix.diagonal ![4, 1 / 4] := by
    rw [matrixPerspectiveNormalized, hRoot, hRootInv,
      Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1
    ext i
    fin_cases i <;> norm_num
  have hNormRoot : CFC.sqrt (Matrix.diagonal ![4, 1 / 4] : Matrix (Fin 2) (Fin 2) ℂ) =
      Matrix.diagonal ![2, 1 / 2] := by
    apply CFC.sqrt_unique
    · rw [Matrix.diagonal_mul_diagonal]
      congr 1
      ext i
      fin_cases i <;> norm_num
    · apply Matrix.PosSemidef.nonneg
      apply Matrix.posSemidef_diagonal_iff.mpr
      intro i
      fin_cases i
      · norm_num
      · change 0 ≤ (1 / 2 : ℂ)
        norm_num [Complex.nonneg_iff, Complex.div_re, Complex.div_im]
  rw [complexWeightedGeometricMean, hRoot, hNorm, CFC.rpow_eq_pow, ← CFC.sqrt_eq_rpow]
  erw [hNormRoot]
  rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  congr 1
  ext i
  fin_cases i <;> norm_num

/-- For the two actual coordinate columns, the compression is the trace as a
one-by-one matrix. At weight one half, the two sides of the finite compression
inequality for the textbook inputs are five and four, with strictly positive
difference equal to the identity matrix.

Math Workspace anchor: h-4069edafc0489048 -/
theorem exercise_178_4_weighted_geometric_mean_trace_compression :
    let S : Fin 2 → Matrix (Fin 2) (Fin 1) ℂ := fun i => Matrix.single i 0 1
    let Φ := finiteMatrixCompression S
    let A : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![1, 4]
    let B : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![4, 1]
    let lhs := complexWeightedGeometricMean (Φ A) (Φ B) (1 / 2)
    let rhs := Φ (complexWeightedGeometricMean A B (1 / 2))
    (∀ T, Φ T = Matrix.scalar (Fin 1) T.trace) ∧
      (∑ i, (S i)ᴴ * S i) = Matrix.scalar (Fin 1) 2 ∧
      (∑ i, (S i)ᴴ * S i).PosDef ∧
      Φ A = Matrix.scalar (Fin 1) 5 ∧ Φ B = Matrix.scalar (Fin 1) 5 ∧
      complexWeightedGeometricMean A B (1 / 2) = Matrix.diagonal ![2, 2] ∧
      lhs = Matrix.scalar (Fin 1) 5 ∧ rhs = Matrix.scalar (Fin 1) 4 ∧
      lhs - rhs = 1 ∧ (lhs - rhs).PosDef ∧ rhs < lhs := by
  intro S Φ A B lhs rhs
  have hTrace (T : Matrix (Fin 2) (Fin 2) ℂ) : Φ T = Matrix.scalar (Fin 1) T.trace :=
    two_coordinate_columns_trace T
  have hGram : (∑ i, (S i)ᴴ * S i) = Matrix.scalar (Fin 1) 2 := by
    have hOne := hTrace 1
    change (∑ i, (S i)ᴴ * (1 : Matrix (Fin 2) (Fin 2) ℂ) * S i) =
      Matrix.scalar (Fin 1) (Matrix.trace (1 : Matrix (Fin 2) (Fin 2) ℂ)) at hOne
    simpa [Matrix.trace_one] using hOne
  have hGramPos : (∑ i, (S i)ᴴ * S i).PosDef := by
    rw [hGram, Matrix.scalar_apply]
    apply Matrix.posDef_diagonal_iff.mpr
    intro i
    norm_num
  obtain ⟨hA, hB⟩ := diagonal_mean_trace_inputs_posDef
  have hCompA : Φ A = Matrix.scalar (Fin 1) 5 := by
    rw [hTrace]
    norm_num [A, Matrix.trace_diagonal, Fin.sum_univ_two]
  have hCompB : Φ B = Matrix.scalar (Fin 1) 5 := by
    rw [hTrace]
    norm_num [B, Matrix.trace_diagonal, Fin.sum_univ_two]
  have hMean : complexWeightedGeometricMean A B (1 / 2) = Matrix.diagonal ![2, 2] :=
    two_by_two_diagonal_mean_half
  have hRight : rhs = Matrix.scalar (Fin 1) 4 := by
    change Φ (complexWeightedGeometricMean A B (1 / 2)) = Matrix.scalar (Fin 1) 4
    rw [hMean, hTrace]
    norm_num [Matrix.trace_diagonal, Fin.sum_univ_two]
  have hLeft : lhs = Matrix.scalar (Fin 1) 5 := by
    let P := Matrix.scalar (Fin 1) (5 : ℂ)
    have hP : P.PosDef := by
      apply Matrix.posDef_diagonal_iff.mpr
      intro i
      norm_num
    have hRootUnit := hP.isStrictlyPositive.sqrt.posDef.isUnit
    have hRootDet := (CFC.sqrt P).isUnit_iff_isUnit_det.mp hRootUnit
    have hNorm : matrixPerspectiveNormalized P P = 1 := by
      let R := CFC.sqrt P
      change R⁻¹ * P * R⁻¹ = 1
      have hSquare : R * R = P := CFC.sqrt_mul_sqrt_self P hP.posSemidef.nonneg
      calc
        _ = R⁻¹ * (R * R) * R⁻¹ := by rw [hSquare]
        _ = (R⁻¹ * R) * (R * R⁻¹) := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [Matrix.nonsing_inv_mul _ hRootDet, Matrix.mul_nonsing_inv _ hRootDet,
          Matrix.one_mul]
    change complexWeightedGeometricMean (Φ A) (Φ B) (1 / 2) = P
    rw [hCompA, hCompB]
    change complexWeightedGeometricMean P P (1 / 2) = P
    rw [complexWeightedGeometricMean, hNorm, CFC.rpow_eq_pow, CFC.one_rpow,
      Matrix.mul_one, CFC.sqrt_mul_sqrt_self P hP.posSemidef.nonneg]
  have hGap : lhs - rhs = 1 := by
    rw [hLeft, hRight, ← map_sub]
    norm_num
  have hGapPos : (lhs - rhs).PosDef := by
    rw [hGap]
    exact Matrix.PosDef.one
  have hCompare : rhs ≤ lhs :=
    (complex_weighted_geometric_mean_finite_compression S hGramPos hA hB).2.2.1 _ (by norm_num)
  have hStrict : rhs < lhs := by
    apply lt_of_le_of_ne hCompare
    intro heq
    rw [heq, sub_self] at hGap
    exact zero_ne_one hGap
  exact ⟨hTrace, hGram, hGramPos, hCompA, hCompB, hMean, hLeft, hRight, hGap, hGapPos, hStrict⟩

end

end MathLibrary.LinearAlgebra
