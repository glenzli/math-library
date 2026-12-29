import Mathlib.Data.Real.Sqrt
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Matrix.SchurComplement

namespace MathLibrary.GeometricMeasureTheory

open Matrix

variable {m k : Type*} [Fintype m] [Fintype k] [DecidableEq m] [DecidableEq k]

/-- In orthogonal horizontal and transverse coordinates, the derivative of the vector chart
has determinant equal to its transverse block determinant. -/
theorem vectorCoarea_block_chart_det (A : Matrix k k ℝ) (B : Matrix k m ℝ) :
    (Matrix.fromBlocks (1 : Matrix m m ℝ) 0 B A).det = A.det := by
  rw [Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, one_mul]

omit [DecidableEq m] [DecidableEq k] in
/-- Reordering the columns into actual horizontal and transverse blocks distributes the row Gram matrix. -/
theorem vectorCoarea_block_row_gram (A : Matrix k k ℝ) (B : Matrix k m ℝ) :
    Matrix.fromCols B A * (Matrix.fromCols B A)ᵀ = B * Bᵀ + A * Aᵀ := by
  ext i j
  simp [Matrix.mul_apply, Fintype.sum_sum_type]

/-- The local fibre area factor times the inverse change of coordinates is
obtained from the actual row Gram determinant. The formula includes an empty horizontal block. -/
theorem vectorCoarea_block_gram_ratio (A : Matrix k k ℝ) (B : Matrix k m ℝ) (hA : A.det ≠ 0) :
    Real.sqrt ((1 + (A⁻¹ * B)ᵀ * (A⁻¹ * B)).det) =
      Real.sqrt ((Matrix.fromCols B A * (Matrix.fromCols B A)ᵀ).det) * |A.det|⁻¹ := by
  let C := A⁻¹ * B
  have hB : A * C = B := Matrix.mul_nonsing_inv_cancel_left A B (isUnit_iff_ne_zero.2 hA)
  have hFactor : B * Bᵀ + A * Aᵀ = A * (1 + C * Cᵀ) * Aᵀ := by
    calc
      _ = (A*C) * (A*C)ᵀ + A*Aᵀ := by rw [hB]
      _ = _ := by
        simp only [Matrix.transpose_mul, Matrix.mul_add, Matrix.mul_one, Matrix.add_mul, Matrix.mul_assoc]
        ac_rfl
  have hSylvester : (1 + Cᵀ * C).det = (1 + C * Cᵀ).det := Matrix.det_one_add_mul_comm Cᵀ C
  have hDet : (Matrix.fromCols B A * (Matrix.fromCols B A)ᵀ).det = A.det ^ 2 * (1 + Cᵀ * C).det := by
    rw [vectorCoarea_block_row_gram, hFactor, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hSylvester]
    ring
  change Real.sqrt ((1+Cᵀ*C).det) = _
  rw [hDet, Real.sqrt_mul (sq_nonneg A.det), Real.sqrt_sq_eq_abs]
  field_simp [abs_ne_zero.mpr hA]

end MathLibrary.GeometricMeasureTheory
