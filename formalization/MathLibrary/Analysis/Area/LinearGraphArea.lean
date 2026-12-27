import MathLibrary.Analysis.Area.LinearHausdorffArea
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Geometry.Euclidean.Volume.Measure
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

namespace MathLibrary.Analysis

open MeasureTheory Set Matrix
open scoped ENNReal Matrix

local notation "𝔼[" n "]" => EuclideanSpace ℝ (Fin n)

private def linear_graph_matrix (a b : ℝ) : Matrix (Fin 3) (Fin 2) ℝ :=
  !![1, 0; 0, 1; a, b]

/-- The linear parameterization of the plane `z = a*x + b*y`. -/
noncomputable def linear_graph (a b : ℝ) : 𝔼[2] →ₗ[ℝ] 𝔼[3] :=
  (linear_graph_matrix a b).toEuclideanLin

/-- The parameterization has coordinates `(x, y, a*x + b*y)`. -/
theorem linear_graph_apply (a b : ℝ) (x : 𝔼[2]) :
    linear_graph a b x = WithLp.toLp 2 ![x 0, x 1, a * x 0 + b * x 1] := by
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [linear_graph, linear_graph_matrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private theorem to_matrix_linear_graph (a b : ℝ) :
    LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis (linear_graph a b) = linear_graph_matrix a b := by
  simp [linear_graph, Matrix.toEuclideanLin_eq_toLin_orthonormal]

private theorem transpose_mul_linear_graph_matrix (a b : ℝ) :
    (linear_graph_matrix a b).transpose * linear_graph_matrix a b =
      !![1 + a ^ 2, a * b; a * b, 1 + b ^ 2] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [linear_graph_matrix, Matrix.mul_apply, Fin.sum_univ_three, pow_two]
  all_goals ring

private theorem det_transpose_mul_linear_graph_matrix (a b : ℝ) :
    ((linear_graph_matrix a b).transpose * linear_graph_matrix a b).det = 1 + a ^ 2 + b ^ 2 := by
  rw [transpose_mul_linear_graph_matrix, Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

private theorem to_matrix_fderiv_linear_graph (a b : ℝ) (x : 𝔼[2]) :
    LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis (fderiv ℝ (linear_graph a b) x).toLinearMap =
      linear_graph_matrix a b := by
  have h : fderiv ℝ (linear_graph a b) x = (linear_graph a b).toContinuousLinearMap :=
    (linear_graph a b).toContinuousLinearMap.fderiv
  rw [h]
  exact to_matrix_linear_graph a b

/-- The derivative Gram matrix of the plane parameterization in the standard coordinates.

Math Workspace anchor: h-f17d0e04ba6ba10e
-/
theorem linear_graph_fderiv_gram (a b : ℝ) (x : 𝔼[2]) :
    let M := LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis (fderiv ℝ (linear_graph a b) x).toLinearMap
    M.transpose * M = !![1 + a ^ 2, a * b; a * b, 1 + b ^ 2] := by
  dsimp only
  rw [to_matrix_fderiv_linear_graph, transpose_mul_linear_graph_matrix]

/-- The two-dimensional Gram Jacobian of the plane parameterization.

Math Workspace anchor: h-f17d0e04ba6ba10e
-/
theorem linear_graph_fderiv_jacobian (a b : ℝ) (x : 𝔼[2]) :
    let M := LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis (fderiv ℝ (linear_graph a b) x).toLinearMap
    Real.sqrt (M.transpose * M).det = Real.sqrt (1 + a ^ 2 + b ^ 2) := by
  dsimp only
  rw [to_matrix_fderiv_linear_graph, det_transpose_mul_linear_graph_matrix]

/-- Normalized two-dimensional Hausdorff area on the plane `z = a*x + b*y`
scales by the Gram factor relative to the parameter domain.

Math Workspace anchor: h-f17d0e04ba6ba10e
-/
theorem linear_graph_hausdorff_area (a b : ℝ) (S : Set 𝔼[2]) :
    μHE[2] (linear_graph a b '' S) = ENNReal.ofReal (Real.sqrt (1 + a ^ 2 + b ^ 2)) * volume S := by
  let A := (linear_graph a b).toContinuousLinearMap
  have hJ := linear_graph_fderiv_jacobian a b (0 : 𝔼[2])
  have hD : fderiv ℝ (linear_graph a b) (0 : 𝔼[2]) = A := A.fderiv
  rw [hD] at hJ
  change rectangular_gram_jacobian A = _ at hJ
  change μHE[2] (A '' S) = _
  rw [euclidean_hausdorff_measure_image_linear_map, hJ]

/-- The graph image of a closed rectangle has its side-length product scaled
by the two-dimensional Gram Jacobian. Ordered weak inequalities include degenerate rectangles.

Math Workspace anchor: h-f17d0e04ba6ba10e
-/
theorem linear_graph_rectangle_area (a b : ℝ) {u v : Fin 2 → ℝ} (huv : u ≤ v) :
    (μHE[2] (linear_graph a b '' (WithLp.ofLp ⁻¹' Icc u v))).toReal =
      (v 0 - u 0) * (v 1 - u 1) * Real.sqrt (1 + a ^ 2 + b ^ 2) := by
  have hvol := (PiLp.volume_preserving_ofLp (Fin 2)).measure_preimage
    (measurableSet_Icc (a := u) (b := v)).nullMeasurableSet
  rw [linear_graph_hausdorff_area, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (Real.sqrt_nonneg _), hvol, Real.volume_Icc_pi_toReal huv,
    Fin.prod_univ_two, mul_comm]

/-- Orthogonal projection back to the parameter plane recovers the original
area, which is at most the area of the graph image. -/
theorem linear_graph_projected_area (a b : ℝ) (S : Set 𝔼[2]) :
    volume ((fun y : 𝔼[3] => WithLp.toLp 2 ![y 0, y 1]) '' (linear_graph a b '' S)) = volume S ∧
      volume S ≤ μHE[2] (linear_graph a b '' S) := by
  constructor
  · have hproj : (fun x : 𝔼[2] => WithLp.toLp 2 ![(linear_graph a b x) 0, (linear_graph a b x) 1]) = id := by
      funext x
      change WithLp.toLp 2 ![(linear_graph a b x) 0, (linear_graph a b x) 1] = x
      rw [linear_graph_apply]
      apply PiLp.ext
      intro i
      fin_cases i <;> rfl
    rw [Set.image_image, hproj, Set.image_id]
  · rw [linear_graph_hausdorff_area]
    have hscale : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (Real.sqrt (1 + a ^ 2 + b ^ 2)) := by
      have h : (1 : ℝ) ≤ 1 + a ^ 2 + b ^ 2 := by
        nlinarith only [sq_nonneg a, sq_nonneg b]
      simpa only [Real.sqrt_one, ENNReal.ofReal_one] using
        ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt h)
    simpa only [one_mul] using mul_le_mul_left hscale (volume S)

end MathLibrary.Analysis
