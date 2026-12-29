import MathLibrary.Analysis.Area.LinearHausdorffArea
import Mathlib.Analysis.Calculus.FDeriv.Comp

namespace MathLibrary.GeometricMeasureTheory

open MathLibrary.Analysis

local notation "𝔼[" n "]" => EuclideanSpace ℝ (Fin n)

/-- A square change of coordinates multiplies a rectangular Gram Jacobian
by the absolute determinant of the coordinate change.

Math Workspace anchor: h-457ba871783f57ca
-/
theorem rectangular_gram_jacobian_comp_square {m n : ℕ}
    (A : 𝔼[m] →L[ℝ] 𝔼[n]) (B : 𝔼[m] →L[ℝ] 𝔼[m]) :
    rectangular_gram_jacobian (A.comp B) =
      rectangular_gram_jacobian A * |LinearMap.det B.toLinearMap| := by
  let e := (EuclideanSpace.basisFun (Fin m) ℝ).toBasis
  let f := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  let M := LinearMap.toMatrix e f A.toLinearMap
  let N := LinearMap.toMatrix e e B.toLinearMap
  let P := LinearMap.toMatrix e f (A.comp B).toLinearMap
  have hP : P = M*N := LinearMap.toMatrix_comp e e f A.toLinearMap B.toLinearMap
  have hGram : (M*N).transpose*(M*N) = (N.transpose*(M.transpose*M))*N := by
    rw [Matrix.transpose_mul]
    simp only [Matrix.mul_assoc]
  have hDet : N.det = LinearMap.det B.toLinearMap := LinearMap.det_toMatrix e _
  change Real.sqrt (P.transpose*P).det = Real.sqrt (M.transpose*M).det*|LinearMap.det B.toLinearMap|
  rw [hP,hGram,Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose]
  rw [show N.det*(M.transpose*M).det*N.det = N.det^2*(M.transpose*M).det by ring,
    Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq_eq_abs,hDet,mul_comm]

/-- The pointwise Gram change-of-coordinates formula in the original
Euclidean differentiable setting.

Math Workspace anchor: h-457ba871783f57ca
-/
theorem rectangular_gram_jacobian_fderiv_comp {m n : ℕ}
    {F : 𝔼[m] → 𝔼[n]} {G : 𝔼[m] → 𝔼[m]} {y : 𝔼[m]}
    (hF : DifferentiableAt ℝ F (G y)) (hG : DifferentiableAt ℝ G y) :
    rectangular_gram_jacobian (fderiv ℝ (F ∘ G) y) =
      rectangular_gram_jacobian (fderiv ℝ F (G y)) *
        |LinearMap.det (fderiv ℝ G y).toLinearMap| := by
  rw [fderiv_comp y hF hG,rectangular_gram_jacobian_comp_square]

end MathLibrary.GeometricMeasureTheory
