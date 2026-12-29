import MathLibrary.Analysis.Area.LinearHausdorffArea
import Mathlib.Analysis.InnerProductSpace.GramMatrix

namespace MathLibrary.GeometricMeasureTheory

open MathLibrary.Analysis MeasureTheory
open scoped ENNReal InnerProductSpace Matrix

local notation "𝔼[" n "]" => EuclideanSpace ℝ (Fin n)

/-- The column Gram matrix is the transpose product of the rectangular matrix
of a real linear map in orthonormal coordinates.

Math Workspace anchor: h-f04432d39f23bfc1
-/
theorem gram_image_orthonormalBasis_eq_transpose_mul {m n : ℕ} {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (b : OrthonormalBasis (Fin m) ℝ E) (c : OrthonormalBasis (Fin n) ℝ F) (A : E →ₗ[ℝ] F) :
    let M := LinearMap.toMatrix b.toBasis c.toBasis A
    Matrix.gram ℝ (fun i => A (b i)) = M.transpose * M := by
  let M := LinearMap.toMatrix b.toBasis c.toBasis A
  have hCoord : (Matrix.of fun i j => c.repr (A (b j)) i) = M := by
    ext i j
    dsimp only [M]
    rw [LinearMap.toMatrix_apply]
    rfl
  have hGram := Matrix.gram_eq_conjTranspose_mul c (fun i => A (b i))
  change Matrix.gram ℝ (fun i => A (b i)) =
    (Matrix.of fun i j => c.repr (A (b j)) i)ᴴ * (Matrix.of fun i j => c.repr (A (b j)) i) at hGram
  rw [hCoord, Matrix.conjTranspose_eq_transpose_of_trivial] at hGram
  exact hGram

/-- A full-column-rank Euclidean map admits an orthonormal chart of its
actual range. In every such chart the induced square map has the same Gram
matrix. The existing rectangular Jacobian is its absolute determinant and
scales Lebesgue volume in these intrinsic coordinates.

Math Workspace anchor: h-f04432d39f23bfc1
-/
theorem rectangular_gram_jacobian_in_range_coordinates {m n : ℕ}
    (A : 𝔼[m] →ₗ[ℝ] 𝔼[n]) (hA : Function.Injective A) :
    Nonempty (𝔼[m] ≃ₗᵢ[ℝ] LinearMap.range A) ∧
      ∀ Q : 𝔼[m] ≃ₗᵢ[ℝ] LinearMap.range A,
        let B := Q.symm.toLinearMap.comp A.rangeRestrict
        let b := EuclideanSpace.basisFun (Fin m) ℝ
        let c := EuclideanSpace.basisFun (Fin n) ℝ
        let M := LinearMap.toMatrix b.toBasis c.toBasis A
        let N := LinearMap.toMatrix b.toBasis b.toBasis B
        (∀ x, A x = (Q (B x)).val) ∧ M.transpose * M = N.transpose * N ∧
          rectangular_gram_jacobian A.toContinuousLinearMap = |LinearMap.det B| ∧
          ∀ S : Set 𝔼[m], volume (B '' S) =
            ENNReal.ofReal (rectangular_gram_jacobian A.toContinuousLinearMap) * volume S := by
  have hDim : Module.finrank ℝ A.range = m :=
    (LinearMap.finrank_range_of_inj hA).trans finrank_euclideanSpace_fin
  refine ⟨⟨((stdOrthonormalBasis ℝ A.range).reindex (finCongr hDim)).repr.symm⟩, ?_⟩
  intro Q
  let B := Q.symm.toLinearMap.comp A.rangeRestrict
  let b := EuclideanSpace.basisFun (Fin m) ℝ
  let c := EuclideanSpace.basisFun (Fin n) ℝ
  let M := LinearMap.toMatrix b.toBasis c.toBasis A
  let N := LinearMap.toMatrix b.toBasis b.toBasis B
  change (∀ x, A x = (Q (B x)).val) ∧ M.transpose * M = N.transpose * N ∧
    rectangular_gram_jacobian A.toContinuousLinearMap = |LinearMap.det B| ∧
    ∀ S : Set 𝔼[m], volume (B '' S) = ENNReal.ofReal (rectangular_gram_jacobian A.toContinuousLinearMap) * volume S
  have hFactor (x : 𝔼[m]) : A x = (Q (B x)).val := by
    change A x = (Q (Q.symm (A.rangeRestrict x))).val
    rw [Q.apply_symm_apply]
    rfl
  have hGram : Matrix.gram ℝ (fun i => A (b i)) = Matrix.gram ℝ (fun i => B (b i)) := by
    ext i j
    have hInner := Q.inner_map_map (B (b i)) (B (b j))
    change ⟪(Q (B (b i))).val, (Q (B (b j))).val⟫_ℝ = ⟪B (b i), B (b j)⟫_ℝ at hInner
    simpa only [Matrix.gram_apply, ← hFactor] using hInner
  have hMatrices : M.transpose * M = N.transpose * N :=
    (gram_image_orthonormalBasis_eq_transpose_mul b c A).symm.trans
      (hGram.trans (gram_image_orthonormalBasis_eq_transpose_mul b b B))
  have hScale : rectangular_gram_jacobian A.toContinuousLinearMap = |LinearMap.det B| := by
    calc
      _ = rectangular_gram_jacobian B.toContinuousLinearMap :=
        congrArg (fun X : Matrix (Fin m) (Fin m) ℝ => Real.sqrt X.det) hMatrices
      _ = _ := rectangular_gram_jacobian_eq_abs_det B.toContinuousLinearMap
  exact ⟨hFactor, hMatrices, hScale, fun S => by rw [hScale]; exact Measure.addHaar_image_linearMap volume B S⟩

end MathLibrary.GeometricMeasureTheory
