import MathLibrary.GeometricMeasureTheory.VectorCoareaChart.VectorCoareaBlockAlgebra
import MathLibrary.GeometricMeasureTheory.VectorCoareaChart.VectorCoareaInverseChart
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.LinearAlgebra.Determinant

namespace MathLibrary.GeometricMeasureTheory

open Matrix Module

variable {m k X Y : Type*} [Fintype m] [Fintype k] [DecidableEq m] [DecidableEq k]
variable [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]

private theorem vectorCoarea_product_basis_matrix (b : Basis m ℝ X) (c : Basis k ℝ Y)
    (A : Y ≃L[ℝ] Y) (B : X →L[ℝ] Y) :
    LinearMap.toMatrix (b.prod c) (b.prod c) (vectorCoareaBlockEquiv A B).toLinearEquiv.toLinearMap =
      Matrix.fromBlocks 1 0 (LinearMap.toMatrix b c B.toLinearMap)
        (LinearMap.toMatrix c c A.toLinearEquiv.toLinearMap) := by
  ext i j
  cases i <;> cases j <;> simp [LinearMap.toMatrix_apply, vectorCoareaBlockEquiv, Matrix.one_apply, Finsupp.single_apply, eq_comm]

theorem vectorCoarea_derivative_basis_matrix (b : Basis m ℝ X) (c : Basis k ℝ Y)
    (A : Y ≃L[ℝ] Y) (B : X →L[ℝ] Y) :
    LinearMap.toMatrix (b.prod c) c
      (B.comp (ContinuousLinearMap.fst ℝ X Y) +
        A.toContinuousLinearMap.comp (ContinuousLinearMap.snd ℝ X Y)).toLinearMap =
      Matrix.fromCols (LinearMap.toMatrix b c B.toLinearMap)
        (LinearMap.toMatrix c c A.toLinearEquiv.toLinearMap) := by
  ext i j
  cases j <;> simp [LinearMap.toMatrix_apply]

/-- In the product bases of a selected horizontal and transverse splitting,
the inverse chart's true derivative provides both its volume factor and the
fibre graph's horizontal Gram factor. -/
theorem vectorCoarea_inverse_block_ratio (b : Basis m ℝ X) (c : Basis k ℝ Y)
    (A : Y ≃L[ℝ] Y) (B : X →L[ℝ] Y) :
    let D := LinearMap.toMatrix (b.prod c) c
      (B.comp (ContinuousLinearMap.fst ℝ X Y) +
        A.toContinuousLinearMap.comp (ContinuousLinearMap.snd ℝ X Y)).toLinearMap
    let C := LinearMap.toMatrix b c (-A.symm.toContinuousLinearMap.comp B).toLinearMap
    Real.sqrt ((1 + Cᵀ * C).det) =
      Real.sqrt ((D * Dᵀ).det) * |(vectorCoareaBlockEquiv A B).symm.toContinuousLinearMap.det| := by
  let M := LinearMap.toMatrix c c A.toLinearEquiv.toLinearMap
  let N := LinearMap.toMatrix b c B.toLinearMap
  let I := LinearMap.toMatrix c c A.symm.toLinearEquiv.toLinearMap
  have hMatrixInv : M⁻¹ = I := by
    apply Matrix.inv_eq_right_inv
    dsimp only [M, I]
    rw [← LinearMap.toMatrix_comp c c c]
    simp
  have hMatrixDet : M.det ≠ 0 := by
    rw [show M.det = LinearMap.det A.toLinearEquiv.toLinearMap from LinearMap.det_toMatrix c _]
    exact A.toLinearEquiv.isUnit_det'.ne_zero
  have hDetChart : (vectorCoareaBlockEquiv A B).toContinuousLinearMap.det = M.det := by
    change LinearMap.det (vectorCoareaBlockEquiv A B).toLinearEquiv.toLinearMap = M.det
    rw [← LinearMap.det_toMatrix (b.prod c), vectorCoarea_product_basis_matrix, vectorCoarea_block_chart_det]
  have hInverseDet : (vectorCoareaBlockEquiv A B).symm.toContinuousLinearMap.det = M.det⁻¹ := by
    change LinearMap.det (vectorCoareaBlockEquiv A B).toLinearEquiv.symm.toLinearMap = M.det⁻¹
    rw [LinearEquiv.det_coe_symm]
    exact congrArg Inv.inv hDetChart
  have hSlice : LinearMap.toMatrix b c (-A.symm.toContinuousLinearMap.comp B).toLinearMap = -(M⁻¹ * N) := by
    change LinearMap.toMatrix b c (-(A.symm.toLinearEquiv.toLinearMap.comp B.toLinearMap)) = _
    rw [map_neg, LinearMap.toMatrix_comp b c c, hMatrixInv]
  have hGramNeg : (-(M⁻¹ * N))ᵀ * (-(M⁻¹ * N)) = (M⁻¹ * N)ᵀ * (M⁻¹ * N) := by
    rw [Matrix.transpose_neg, Matrix.neg_mul, Matrix.mul_neg]
    ext i j
    simp
  dsimp only
  simp only [hSlice, hGramNeg, vectorCoarea_derivative_basis_matrix, hInverseDet, abs_inv]
  exact vectorCoarea_block_gram_ratio M N hMatrixDet

end MathLibrary.GeometricMeasureTheory
