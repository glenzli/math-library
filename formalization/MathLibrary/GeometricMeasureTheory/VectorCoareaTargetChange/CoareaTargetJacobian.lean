import MathLibrary.Analysis.Area.LinearHausdorffArea
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Topology.OpenPartialHomeomorph.Basic

namespace MathLibrary.GeometricMeasureTheory

open MathLibrary.Analysis Matrix Set Function

local notation "𝔼[" n "]" => EuclideanSpace ℝ (Fin n)

/-- The matrix of a Euclidean derivative in standard orthonormal coordinates. -/
noncomputable def coarea_row_matrix {d k : ℕ} (A : 𝔼[d] →L[ℝ] 𝔼[k]) : Matrix (Fin k) (Fin d) ℝ :=
  LinearMap.toMatrix (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
    (EuclideanSpace.basisFun (Fin k) ℝ).toBasis A.toLinearMap

/-- The Gram matrix of the rows of a Euclidean derivative. -/
noncomputable def coarea_row_gram {d k : ℕ} (A : 𝔼[d] →L[ℝ] 𝔼[k]) : Matrix (Fin k) (Fin k) ℝ :=
  coarea_row_matrix A * (coarea_row_matrix A).transpose

/-- The target-dimensional Gram Jacobian of a Euclidean derivative.

Math Workspace anchor: h-ae296502ee643f71
-/
noncomputable def coarea_gram_jacobian {d k : ℕ} (A : 𝔼[d] →L[ℝ] 𝔼[k]) : ℝ :=
  Real.sqrt (coarea_row_gram A).det

theorem coarea_gram_jacobian_eq_rectangular_gram_jacobian_adjoint {d k : ℕ}
    (A : 𝔼[d] →L[ℝ] 𝔼[k]) :
    coarea_gram_jacobian A = rectangular_gram_jacobian A.adjoint := by
  have hMat : coarea_row_matrix A.adjoint = (coarea_row_matrix A).transpose := by
    exact (LinearMap.toMatrix_adjoint (EuclideanSpace.basisFun (Fin d) ℝ)
      (EuclideanSpace.basisFun (Fin k) ℝ) A.toLinearMap).trans (Matrix.conjTranspose_eq_transpose_of_trivial _)
  change Real.sqrt (coarea_row_gram A).det =
    Real.sqrt ((coarea_row_matrix A.adjoint).transpose * coarea_row_matrix A.adjoint).det
  rw [hMat, Matrix.transpose_transpose, coarea_row_gram]

private theorem coarea_row_matrix_comp {d k : ℕ} (A : 𝔼[d] →L[ℝ] 𝔼[k])
    (B : 𝔼[k] →L[ℝ] 𝔼[k]) :
    coarea_row_matrix (B.comp A) = coarea_row_matrix B * coarea_row_matrix A :=
  LinearMap.toMatrix_comp _ _ _ B.toLinearMap A.toLinearMap

private theorem coarea_row_matrix_det {k : ℕ} (B : 𝔼[k] →L[ℝ] 𝔼[k]) :
    (coarea_row_matrix B).det = B.det :=
  LinearMap.det_toMatrix _ B.toLinearMap

/-- A target derivative changes the rows' Gram matrix by congruence.

Math Workspace anchor: h-ae296502ee643f71
-/
theorem coarea_row_gram_comp {d k : ℕ} (A : 𝔼[d] →L[ℝ] 𝔼[k]) (B : 𝔼[k] →L[ℝ] 𝔼[k]) :
    coarea_row_gram (B.comp A) =
      coarea_row_matrix B * coarea_row_gram A * (coarea_row_matrix B).transpose := by
  simp only [coarea_row_gram, coarea_row_matrix_comp, Matrix.transpose_mul, Matrix.mul_assoc]

/-- Applying a square linear map after a Euclidean derivative multiplies the coarea
Jacobian by the absolute determinant of that square map, including at rank loss.

Math Workspace anchor: h-ae296502ee643f71
-/
theorem coarea_gram_jacobian_comp {d k : ℕ} (A : 𝔼[d] →L[ℝ] 𝔼[k]) (B : 𝔼[k] →L[ℝ] 𝔼[k]) :
    coarea_gram_jacobian (B.comp A) = |B.det| * coarea_gram_jacobian A := by
  have hGram : 0 ≤ (coarea_row_gram A).det := by
    have hPos := Matrix.posSemidef_self_mul_conjTranspose (coarea_row_matrix A)
    rw [Matrix.conjTranspose_eq_transpose_of_trivial] at hPos
    exact hPos.det_nonneg
  have hDet : (coarea_row_gram (B.comp A)).det = B.det ^ 2 * (coarea_row_gram A).det := by
    rw [coarea_row_gram_comp, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, coarea_row_matrix_det]
    ring
  unfold coarea_gram_jacobian
  rw [hDet, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]

variable {d k : ℕ} {U : Set 𝔼[d]} {f : 𝔼[d] → 𝔼[k]} {Φ : OpenPartialHomeomorph 𝔼[k] 𝔼[k]}

/-- The actual Fréchet derivative of the composite on the original open domain.

Math Workspace anchor: h-ae296502ee643f71
-/
theorem coarea_target_fderiv_comp (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U)
    (hΦ : ContDiffOn ℝ 1 Φ Φ.source) (hMaps : MapsTo f U Φ.source) {x : 𝔼[d]} (hx : x ∈ U) :
    fderiv ℝ ((Φ : 𝔼[k] → 𝔼[k]) ∘ f) x =
      (fderiv ℝ Φ (f x)).comp (fderiv ℝ f x) := by
  have hfAt := (hf.differentiableOn (by norm_num) x hx).differentiableAt (hU.mem_nhds hx)
  have hΦAt := (hΦ.differentiableOn (by norm_num) (f x) (hMaps hx)).differentiableAt
    (Φ.open_source.mem_nhds (hMaps hx))
  exact (hΦAt.hasFDerivAt.comp x hfAt.hasFDerivAt).fderiv

/-- The actual coarea Jacobian at a point of the source transforms by the target determinant.

Math Workspace anchor: h-ae296502ee643f71
-/
theorem coarea_target_jacobian_comp (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U)
    (hΦ : ContDiffOn ℝ 1 Φ Φ.source) (hMaps : MapsTo f U Φ.source) {x : 𝔼[d]} (hx : x ∈ U) :
    coarea_gram_jacobian (fderiv ℝ ((Φ : 𝔼[k] → 𝔼[k]) ∘ f) x) =
      |(fderiv ℝ Φ (f x)).det| * coarea_gram_jacobian (fderiv ℝ f x) := by
  rw [coarea_target_fderiv_comp hU hf hΦ hMaps hx, coarea_gram_jacobian_comp]

end MathLibrary.GeometricMeasureTheory
