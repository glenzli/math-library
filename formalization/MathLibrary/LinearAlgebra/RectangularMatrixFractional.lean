import Mathlib.Analysis.Matrix.Order

namespace MathLibrary.LinearAlgebra

open Matrix
open scoped ComplexOrder MatrixOrder

private theorem real_matrix_smul {m n : Type*} (t : ℝ) (A : Matrix m n ℂ) :
    (t : ℂ) • A = t • A := by
  ext i j
  simp [Matrix.smul_apply, Algebra.smul_def]

private theorem fractional_block_is_positive {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (A : Matrix m n ℂ) {B : Matrix n n ℂ} (hB : B.PosDef) :
    (Matrix.fromBlocks (A * B⁻¹ * Aᴴ) A Aᴴ B).PosSemidef := by
  letI : Invertible B := hB.isUnit.invertible
  apply (Matrix.PosDef.fromBlocks₂₂ _ A hB).2
  rw [sub_self]
  exact Matrix.PosSemidef.zero

/-- The rectangular matrix fractional map `A * B⁻¹ * Aᴴ` is jointly convex in the
rectangular numerator and the positive definite denominator, in Löwner order.
Math Workspace anchor: h-a2f995c591b9bbe8 -/
theorem rectangular_matrix_fractional_joint_convex {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (A₁ A₂ : Matrix m n ℂ) {B₁ B₂ : Matrix n n ℂ}
    (hB₁ : B₁.PosDef) (hB₂ : B₂.PosDef) {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    (t • B₁ + (1 - t) • B₂).PosDef ∧
      (t • A₁ + (1 - t) • A₂) * (t • B₁ + (1 - t) • B₂)⁻¹ *
          (t • A₁ + (1 - t) • A₂)ᴴ ≤
        t • (A₁ * B₁⁻¹ * A₁ᴴ) + (1 - t) • (A₂ * B₂⁻¹ * A₂ᴴ) := by
  let u : ℂ := t
  let v : ℂ := (1 - t : ℝ)
  let X := u • A₁ + v • A₂
  let Y := u • B₁ + v • B₂
  let T := u • (A₁ * B₁⁻¹ * A₁ᴴ) + v • (A₂ * B₂⁻¹ * A₂ᴴ)
  have hu : 0 ≤ u := Complex.zero_le_real.mpr ht₀
  have hv : 0 ≤ v := Complex.zero_le_real.mpr (sub_nonneg.mpr ht₁)
  have huStar : star u = u := Complex.conj_ofReal _
  have hvStar : star v = v := Complex.conj_ofReal _
  have hY : Y.PosDef := by
    change (u • B₁ + v • B₂).PosDef
    rcases eq_or_lt_of_le ht₀ with hZero | hPos
    · have huZero : u = 0 := by simp [u, ← hZero]
      have hvOne : v = 1 := by simp [v, ← hZero]
      rwa [huZero, hvOne, zero_smul, one_smul, zero_add]
    · exact (hB₁.smul (Complex.zero_lt_real.mpr hPos)).add_posSemidef (hB₂.posSemidef.smul hv)
  have hBlock : (Matrix.fromBlocks T X Xᴴ Y).PosSemidef := by
    have h := ((fractional_block_is_positive A₁ hB₁).smul hu).add
      ((fractional_block_is_positive A₂ hB₂).smul hv)
    simpa only [T, X, Y, Matrix.fromBlocks_smul, Matrix.fromBlocks_add, Matrix.conjTranspose_add,
      Matrix.conjTranspose_smul, huStar, hvStar] using h
  letI : Invertible Y := hY.isUnit.invertible
  have hResult : X * Y⁻¹ * Xᴴ ≤ T :=
    Matrix.le_iff.mpr ((Matrix.PosDef.fromBlocks₂₂ T X hY).mp hBlock)
  exact ⟨by simpa only [Y, u, v, real_matrix_smul] using hY,
    by simpa only [X, Y, T, u, v, real_matrix_smul] using hResult⟩

end MathLibrary.LinearAlgebra
