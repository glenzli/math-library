import MathLibrary.GeometricMeasureTheory.GramJacobian.RectangularGramCoordinates
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Normed.Lp.Matrix
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.Trace

namespace MathLibrary.GeometricMeasureTheory

open MathLibrary.Analysis
open scoped Matrix
local notation "𝔼[" n "]" => EuclideanSpace ℝ (Fin n)

/-- The two-by-two derivative matrix of the source's slope map.

Math Workspace anchor: h-060fe7ddb05b4329
-/
def codimensionTwoSlopeMatrix : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 2, -1]

/-- The graph derivative retains the two parameter coordinates above the
slope coordinates.

Math Workspace anchor: h-060fe7ddb05b4329
-/
def codimensionTwoGraphMatrix : Matrix (Fin 4) (Fin 2) ℝ := !![1, 0; 0, 1; 1, 1; 2, -1]

/-- The true Euclidean linear map `u` in the exercise.

Math Workspace anchor: h-060fe7ddb05b4329
-/
noncomputable def codimensionTwoSlope : 𝔼[2] →L[ℝ] 𝔼[2] :=
  (Matrix.toLpLin 2 2 codimensionTwoSlopeMatrix).toContinuousLinearMap

/-- The true Euclidean graph parametrization into four dimensions.

Math Workspace anchor: h-060fe7ddb05b4329
-/
noncomputable def codimensionTwoGraph : 𝔼[2] →L[ℝ] 𝔼[4] :=
  (Matrix.toLpLin 2 2 codimensionTwoGraphMatrix).toContinuousLinearMap

/-- The two slope functions in the original coordinates.

Math Workspace anchor: h-060fe7ddb05b4329
-/
theorem codimensionTwoSlope_apply (x : 𝔼[2]) :
    codimensionTwoSlope x = WithLp.toLp 2 ![x 0+x 1, 2*x 0-x 1] := by
  change Matrix.toLpLin 2 2 codimensionTwoSlopeMatrix x = _
  rw [Matrix.toLpLin_apply]
  apply congrArg (WithLp.toLp 2)
  funext i
  fin_cases i <;> simp [codimensionTwoSlopeMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two, sub_eq_add_neg]

/-- The graph is exactly `(s,t,s+t,2s-t)` in Euclidean coordinates.

Math Workspace anchor: h-060fe7ddb05b4329
-/
theorem codimensionTwoGraph_apply (x : 𝔼[2]) :
    codimensionTwoGraph x = WithLp.toLp 2 ![x 0, x 1, x 0+x 1, 2*x 0-x 1] := by
  change Matrix.toLpLin 2 2 codimensionTwoGraphMatrix x = _
  rw [Matrix.toLpLin_apply]
  apply congrArg (WithLp.toLp 2)
  funext i
  fin_cases i <;> simp [codimensionTwoGraphMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two, sub_eq_add_neg]

private theorem codimensionTwoSlope_toMatrix :
    LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis codimensionTwoSlope.toLinearMap = codimensionTwoSlopeMatrix := by
  change LinearMap.toMatrix (PiLp.basisFun 2 ℝ (Fin 2)) (PiLp.basisFun 2 ℝ (Fin 2))
    (Matrix.toLpLin 2 2 codimensionTwoSlopeMatrix) = _
  rw [Matrix.toLpLin_eq_toLin, LinearMap.toMatrix_toLin]

private theorem codimensionTwoGraph_toMatrix :
    LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis codimensionTwoGraph.toLinearMap = codimensionTwoGraphMatrix := by
  change LinearMap.toMatrix (PiLp.basisFun 2 ℝ (Fin 2)) (PiLp.basisFun 2 ℝ (Fin 4))
    (Matrix.toLpLin 2 2 codimensionTwoGraphMatrix) = _
  rw [Matrix.toLpLin_eq_toLin, LinearMap.toMatrix_toLin]

/-- In orthonormal Euclidean coordinates the actual derivatives of the two
linear maps are the original slope and graph matrices.

Math Workspace anchor: h-060fe7ddb05b4329
-/
theorem codimensionTwo_derivative_matrices (x : 𝔼[2]) :
    LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis (fderiv ℝ codimensionTwoSlope x).toLinearMap =
        codimensionTwoSlopeMatrix ∧
    LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis (fderiv ℝ codimensionTwoGraph x).toLinearMap =
        codimensionTwoGraphMatrix := by
  exact ⟨by rw [codimensionTwoSlope.hasFDerivAt.fderiv, codimensionTwoSlope_toMatrix],
    by rw [codimensionTwoGraph.hasFDerivAt.fderiv, codimensionTwoGraph_toMatrix]⟩

/-- The slope Gram matrix is the stated two-by-two matrix.

Math Workspace anchor: h-060fe7ddb05b4329
-/
theorem codimensionTwoSlope_gram_matrix :
    codimensionTwoSlopeMatrix.transpose * codimensionTwoSlopeMatrix = !![5, -1; -1, 2] := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [codimensionTwoSlopeMatrix, Matrix.mul_apply, Fin.sum_univ_two]

/-- The graph Gram matrix is the identity plus the slope Gram matrix, with the
specified entries.

Math Workspace anchor: h-060fe7ddb05b4329
-/
theorem codimensionTwoGraph_gram_matrix :
    codimensionTwoGraphMatrix.transpose * codimensionTwoGraphMatrix =
      1 + codimensionTwoSlopeMatrix.transpose * codimensionTwoSlopeMatrix ∧
    codimensionTwoGraphMatrix.transpose * codimensionTwoGraphMatrix = !![6, -1; -1, 3] := by
  have hGraph : codimensionTwoGraphMatrix.transpose * codimensionTwoGraphMatrix = !![6, -1; -1, 3] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [codimensionTwoGraphMatrix, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_succ]
  constructor
  · rw [hGraph, codimensionTwoSlope_gram_matrix]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.add_apply, Matrix.one_apply]
  · exact hGraph

/-- The genuine Gram matrices of the actual Euclidean derivative columns
agree with both computed matrix products.

Math Workspace anchor: h-060fe7ddb05b4329
-/
theorem codimensionTwo_derivative_grams (x : 𝔼[2]) :
    Matrix.gram ℝ (fun i => (fderiv ℝ codimensionTwoSlope x) (EuclideanSpace.basisFun (Fin 2) ℝ i)) =
      (!![5,-1;-1,2] : Matrix (Fin 2) (Fin 2) ℝ) ∧
    Matrix.gram ℝ (fun i => (fderiv ℝ codimensionTwoGraph x) (EuclideanSpace.basisFun (Fin 2) ℝ i)) =
      (!![6,-1;-1,3] : Matrix (Fin 2) (Fin 2) ℝ) := by
  obtain ⟨hSlope, hGraph⟩ := codimensionTwo_derivative_matrices x
  constructor
  · have hGram := gram_image_orthonormalBasis_eq_transpose_mul (EuclideanSpace.basisFun (Fin 2) ℝ)
      (EuclideanSpace.basisFun (Fin 2) ℝ) (fderiv ℝ codimensionTwoSlope x).toLinearMap
    exact hGram.trans (by rw [hSlope, codimensionTwoSlope_gram_matrix])
  · have hGram := gram_image_orthonormalBasis_eq_transpose_mul (EuclideanSpace.basisFun (Fin 2) ℝ)
      (EuclideanSpace.basisFun (Fin 4) ℝ) (fderiv ℝ codimensionTwoGraph x).toLinearMap
    exact hGram.trans (by rw [hGraph, codimensionTwoGraph_gram_matrix.2])

/-- The elementary two-by-two determinant identity responsible for the extra
term in the exercise.

Math Workspace anchor: h-060fe7ddb05b4329
-/
theorem real_det_one_add_fin_two (M : Matrix (Fin 2) (Fin 2) ℝ) :
    (1 + M).det = 1 + M.trace + M.det := by
  norm_num [Matrix.det_fin_two, Matrix.trace_fin_two, Matrix.add_apply, Matrix.one_apply]
  ring

/-- The omitted determinant is nine, and the trace is seven.

Math Workspace anchor: h-060fe7ddb05b4329
-/
theorem codimensionTwoSlope_gram_trace_det :
    (codimensionTwoSlopeMatrix.transpose * codimensionTwoSlopeMatrix).trace = 7 ∧
      (codimensionTwoSlopeMatrix.transpose * codimensionTwoSlopeMatrix).det = 9 := by
  rw [codimensionTwoSlope_gram_matrix, Matrix.trace_fin_two_of, Matrix.det_fin_two_of]
  norm_num

/-- The genuine graph determinant is seventeen and its Jacobian is the
positive square root of seventeen.

Math Workspace anchor: h-060fe7ddb05b4329
-/
theorem codimensionTwoGraph_det_jacobian :
    (codimensionTwoGraphMatrix.transpose * codimensionTwoGraphMatrix).det = 17 ∧
      rectangular_gram_jacobian codimensionTwoGraph = Real.sqrt 17 := by
  have hDet := (congrArg Matrix.det codimensionTwoGraph_gram_matrix.1).trans
    (real_det_one_add_fin_two (codimensionTwoSlopeMatrix.transpose * codimensionTwoSlopeMatrix))
  rw [codimensionTwoSlope_gram_trace_det.1, codimensionTwoSlope_gram_trace_det.2] at hDet
  have hSeventeen : (codimensionTwoGraphMatrix.transpose * codimensionTwoGraphMatrix).det = 17 := by
    norm_num at hDet
    exact hDet
  exact ⟨hSeventeen, by simp only [rectangular_gram_jacobian, codimensionTwoGraph_toMatrix, hSeventeen]⟩

/-- Dropping the determinant term gives the strictly smaller square root of
eight.

Math Workspace anchor: h-060fe7ddb05b4329
-/
theorem codimensionTwoGraph_trace_only_multiplier :
    Real.sqrt (1 + (codimensionTwoSlopeMatrix.transpose * codimensionTwoSlopeMatrix).trace) = Real.sqrt 8 ∧
    Real.sqrt 8 < rectangular_gram_jacobian codimensionTwoGraph := by
  constructor
  · rw [codimensionTwoSlope_gram_trace_det.1]
    norm_num
  · rw [codimensionTwoGraph_det_jacobian.2]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

/-- The slope map has two genuinely independent derivative columns.

Math Workspace anchor: h-060fe7ddb05b4329
-/
theorem codimensionTwoSlope_columns_independent :
    LinearIndependent ℝ (fun i => codimensionTwoSlope (EuclideanSpace.basisFun (Fin 2) ℝ i)) := by
  have hInj : Function.Injective codimensionTwoSlope := by
    apply (rectangular_gram_jacobian_pos_iff codimensionTwoSlope).1
    simp only [rectangular_gram_jacobian, codimensionTwoSlope_toMatrix, codimensionTwoSlope_gram_trace_det.2]
    positivity
  exact (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.linearIndependent.map' _ (LinearMap.ker_eq_bot.2 hInj)

/-- One scalar component produces a slope Gram matrix of rank at most one.
Mathlib's determinant identity reduces the graph determinant to one plus its
trace in any source dimension.

Math Workspace anchor: h-060fe7ddb05b4329
-/
theorem scalarSlopeGram_rank_and_trace {m : ℕ} (A : Matrix (Fin 1) (Fin m) ℝ) :
    (A.transpose * A).rank ≤ 1 ∧ (1 + A.transpose * A).det = 1 + (A.transpose * A).trace := by
  refine ⟨(Matrix.rank_mul_le_left A.transpose A).trans A.transpose.rank_le_width, ?_⟩
  rw [Matrix.det_one_add_mul_comm, Matrix.trace_mul_comm A.transpose A, Matrix.det_fin_one,
    Matrix.trace_fin_one, Matrix.add_apply, Matrix.one_apply_eq]

/-- In two source dimensions the same rank-one case has zero determinant
term, exactly the term missing from the trace-only formula.

Math Workspace anchor: h-060fe7ddb05b4329
-/
theorem scalarSlopeGram_two_dimensional_det_zero (A : Matrix (Fin 1) (Fin 2) ℝ) :
    (A.transpose * A).det = 0 := by
  have h := real_det_one_add_fin_two (A.transpose * A)
  rw [(scalarSlopeGram_rank_and_trace A).2] at h
  linarith only [h]

end MathLibrary.GeometricMeasureTheory
