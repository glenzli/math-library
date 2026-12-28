import MathLibrary.LinearAlgebra.WeightedGeometricMeanCompression
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.Ring

/-!
# A strict rectangular compression example for the geometric mean

The one-column isometry in Exercise 178.2 averages the two diagonal entries.
Applying it before and after the actual CFC square root gives a strict
inequality in the one-by-one complex matrix algebra.
-/

namespace MathLibrary.LinearAlgebra

noncomputable section

open Matrix Set
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

local instance rectangularExampleRealNormedSpace (n : ℕ) :
    NormedSpace ℝ (Matrix (Fin n) (Fin n) ℂ) :=
  NormedSpace.restrictScalars ℝ ℂ (Matrix (Fin n) (Fin n) ℂ)

local instance rectangularExampleCStarAlgebra (n : ℕ) :
    CStarAlgebra (Matrix (Fin n) (Fin n) ℂ) where

private theorem normalize_column_average_diagonal (d : Fin 2 → ℂ) :
    let S : Matrix (Fin 2) (Fin 1) ℂ := fun _ _ => ((Real.sqrt 2)⁻¹ : ℝ)
    Sᴴ * Matrix.diagonal d * S = Matrix.scalar (Fin 1) ((d 0 + d 1) / 2) := by
  intro S
  let q := ((Real.sqrt 2)⁻¹ : ℝ)
  have hSquare : q * q = 1 / 2 := by
    dsimp only [q]
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hSquareC : (q : ℂ) * (q : ℂ) = (1 / 2 : ℂ) := by
    rw [← Complex.ofReal_mul, hSquare]
    norm_num
  ext i j
  obtain rfl : i = j := Subsingleton.elim i j
  simp [S, Matrix.mul_apply, Matrix.diagonal_apply, Fin.sum_univ_two]
  calc
    _ = ((q : ℂ) * (q : ℂ)) * (d 0 + d 1) := by
      simp only [q, Complex.ofReal_inv]
      ring
    _ = _ := by rw [hSquareC]; ring

private theorem geometric_mean_identity_half {n : ℕ} (B : Matrix (Fin n) (Fin n) ℂ) :
    complexWeightedGeometricMean 1 B (1 / 2) = CFC.sqrt B := by
  have hIdentity : CFC.sqrt (1 : Matrix (Fin n) (Fin n) ℂ) = 1 := CFC.sqrt_one
  erw [complexWeightedGeometricMean, matrixPerspectiveNormalized, hIdentity]
  simp only [inv_one, Matrix.one_mul, Matrix.mul_one]
  exact (CFC.sqrt_eq_rpow (a := B)).symm

/-- The original rectangular example of Exercise 178.2, including the actual
normalized compression and both scalar matrix values.

Math Workspace anchor: h-3315553079936fdd -/
theorem exercise_178_2_weighted_geometric_mean_rectangular_strict :
    let A : Matrix (Fin 2) (Fin 2) ℂ := 1
    let B : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![1, 9]
    let S : Matrix (Fin 2) (Fin 1) ℂ := fun _ _ => ((Real.sqrt 2)⁻¹ : ℝ)
    let A' := Sᴴ * A * S
    let B' := Sᴴ * B * S
    let lhs := complexWeightedGeometricMean A' B' (1 / 2)
    let rhs := Sᴴ * complexWeightedGeometricMean A B (1 / 2) * S
    Sᴴ * S = 1 ∧ S.rank = 1 ∧ A'.PosDef ∧ B'.PosDef ∧
      A' = 1 ∧ B' = Matrix.scalar (Fin 1) 5 ∧
      complexWeightedGeometricMean A B (1 / 2) = Matrix.diagonal ![1, 3] ∧
      lhs = Matrix.scalar (Fin 1) (Real.sqrt 5 : ℂ) ∧ rhs = Matrix.scalar (Fin 1) 2 ∧
      lhs - rhs = Matrix.scalar (Fin 1) ((Real.sqrt 5 - 2 : ℝ) : ℂ) ∧
      (lhs - rhs).PosDef ∧ rhs < lhs := by
  intro A B S A' B' lhs rhs
  have hGram : Sᴴ * S = 1 := by
    have h := normalize_column_average_diagonal (fun _ : Fin 2 => (1 : ℂ))
    change Sᴴ * Matrix.diagonal (fun _ : Fin 2 => (1 : ℂ)) * S =
      Matrix.scalar (Fin 1) ((1 + 1) / 2) at h
    rw [Matrix.diagonal_one, Matrix.mul_one] at h
    norm_num at h ⊢
    exact h
  have hRank : S.rank = 1 := by
    rw [← Matrix.rank_conjTranspose_mul_self S, hGram, Matrix.rank_one]
    simp
  have hA : A.PosDef := Matrix.PosDef.one
  have hB : B.PosDef := by
    apply Matrix.posDef_diagonal_iff.mpr
    intro i
    fin_cases i <;> norm_num
  have hLaw := complex_weighted_geometric_mean_compression hA hB hRank
  have hCompA : A' = 1 := by
    change Sᴴ * 1 * S = 1
    rw [Matrix.mul_one, hGram]
  have hCompB : B' = Matrix.scalar (Fin 1) 5 := by
    have h := normalize_column_average_diagonal (![1, 9] : Fin 2 → ℂ)
    change B' = _ at h
    norm_num at h ⊢
    exact h
  have hMean : complexWeightedGeometricMean A B (1 / 2) = Matrix.diagonal ![1, 3] := by
    change complexWeightedGeometricMean 1 B (1 / 2) = _
    rw [geometric_mean_identity_half]
    apply CFC.sqrt_unique
    · rw [Matrix.diagonal_mul_diagonal]
      change Matrix.diagonal (fun i : Fin 2 => ![(1 : ℂ), 3] i * ![1, 3] i) =
        Matrix.diagonal ![1, 9]
      congr 1
      ext i
      fin_cases i <;> norm_num
    · apply Matrix.PosSemidef.nonneg
      apply Matrix.posSemidef_diagonal_iff.mpr
      intro i
      fin_cases i <;> norm_num
  have hRight : rhs = Matrix.scalar (Fin 1) 2 := by
    change Sᴴ * complexWeightedGeometricMean A B (1 / 2) * S = _
    rw [hMean]
    have h := normalize_column_average_diagonal (![1, 3] : Fin 2 → ℂ)
    change Sᴴ * Matrix.diagonal ![1, 3] * S = Matrix.scalar (Fin 1) _ at h
    norm_num at h ⊢
    exact h
  have hLeft : lhs = Matrix.scalar (Fin 1) (Real.sqrt 5 : ℂ) := by
    change complexWeightedGeometricMean A' B' (1 / 2) = _
    rw [hCompA, hCompB, geometric_mean_identity_half]
    apply CFC.sqrt_unique
    · rw [← map_mul, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
      norm_num
    · apply Matrix.PosSemidef.nonneg
      rw [Matrix.scalar_apply, Matrix.posSemidef_diagonal_iff]
      exact fun _ => Complex.zero_le_real.mpr (Real.sqrt_nonneg _)
  have hGap : lhs - rhs = Matrix.scalar (Fin 1) ((Real.sqrt 5 - 2 : ℝ) : ℂ) := by
    rw [hLeft, hRight, ← map_sub, Complex.ofReal_sub]
    norm_num
  have hGapPos : (lhs - rhs).PosDef := by
    rw [hGap, Matrix.scalar_apply, Matrix.posDef_diagonal_iff]
    intro i
    have hSqrt : (2 : ℝ) < Real.sqrt 5 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
    exact Complex.zero_lt_real.mpr (sub_pos.mpr hSqrt)
  have hCompare : rhs ≤ lhs := hLaw.2.2.1 _ (by norm_num)
  have hStrict : rhs < lhs := by
    apply lt_of_le_of_ne hCompare
    intro h
    apply hGapPos.isUnit.ne_zero
    rw [h, sub_self]
  exact ⟨hGram, hRank, hLaw.1, hLaw.2.1, hCompA, hCompB, hMean, hLeft, hRight,
    hGap, hGapPos, hStrict⟩

end

end MathLibrary.LinearAlgebra
