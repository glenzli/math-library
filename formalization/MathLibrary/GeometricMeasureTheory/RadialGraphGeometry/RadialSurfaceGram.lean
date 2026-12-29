import MathLibrary.Analysis.Area.LinearHausdorffArea
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.LinearAlgebra.Matrix.SchurComplement

noncomputable section

open MathLibrary.Analysis Matrix Metric Module
open scoped RealInnerProductSpace InnerProductSpace

namespace MathLibrary.GeometricMeasureTheory

local notation "𝔼[" d "]" => EuclideanSpace ℝ (Fin d)
local notation "𝕊[" m "]" => sphere (0 : 𝔼[m + 1]) 1

/-- The genuine orthogonal tangent space at a point of the Euclidean unit sphere. -/
abbrev radialSphereTangent {m : ℕ} (θ : 𝕊[m]) : Submodule ℝ 𝔼[m + 1] :=
  (ℝ ∙ (θ : 𝔼[m + 1]))ᗮ

private theorem radial_sphere_norm {m : ℕ} (θ : 𝕊[m]) : ‖(θ : 𝔼[m + 1])‖ = 1 :=
  mem_sphere_zero_iff_norm.mp θ.property

private theorem radial_sphere_ne_zero {m : ℕ} (θ : 𝕊[m]) : (θ : 𝔼[m + 1]) ≠ 0 := by
  intro hz
  simpa [hz] using radial_sphere_norm θ

/-- The tangent space has one dimension fewer than the ambient Euclidean space. -/
theorem finrank_radialSphereTangent {m : ℕ} (θ : 𝕊[m]) :
    finrank ℝ (radialSphereTangent θ) = m := by
  letI : Fact (finrank ℝ 𝔼[m + 1] = m + 1) := ⟨finrank_euclideanSpace_fin⟩
  exact Submodule.finrank_orthogonal_span_singleton (radial_sphere_ne_zero θ)

/-- An orthonormal frame for the actual tangent space. -/
def radial_sphere_tangent_basis {m : ℕ} (θ : 𝕊[m]) :
    OrthonormalBasis (Fin m) ℝ (radialSphereTangent θ) := by
  letI : Fact (finrank ℝ 𝔼[m + 1] = m + 1) := ⟨finrank_euclideanSpace_fin⟩
  exact OrthonormalBasis.fromOrthogonalSpanSingleton m (radial_sphere_ne_zero θ)

/-- The radius multiplies tangent directions, and the angular differential
represented by `g` gives the radial component. -/
def radial_surface_linearization {m : ℕ} (θ : 𝕊[m]) (r : ℝ) (g : radialSphereTangent θ) :
    radialSphereTangent θ →L[ℝ] 𝔼[m + 1] :=
  Add.add (r • (radialSphereTangent θ).subtypeL)
    (InnerProductSpace.rankOne ℝ (θ : 𝔼[m + 1]) g)

@[simp] theorem radial_surface_linearization_apply {m : ℕ} (θ : 𝕊[m]) (r : ℝ)
    (g v : radialSphereTangent θ) :
    radial_surface_linearization θ r g v = r • (v : 𝔼[m + 1]) + ⟪g, v⟫_ℝ • (θ : 𝔼[m + 1]) :=
  rfl

/-- The bilinear Gram form separates into the tangent metric and the rank-one
term given by the angular differential. -/
theorem radial_surface_inner {m : ℕ} (θ : 𝕊[m]) (r : ℝ) (g v w : radialSphereTangent θ) :
    ⟪radial_surface_linearization θ r g v, radial_surface_linearization θ r g w⟫_ℝ =
      r ^ 2 * ⟪v, w⟫_ℝ + ⟪g, v⟫_ℝ * ⟪g, w⟫_ℝ := by
  have hv := Submodule.mem_orthogonal_singleton_iff_inner_left.mp v.property
  have hw := Submodule.mem_orthogonal_singleton_iff_inner_right.mp w.property
  have hθ : ⟪(θ : 𝔼[m + 1]), (θ : 𝔼[m + 1])⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, radial_sphere_norm, one_pow]
  change ⟪radial_surface_linearization θ r g v, radial_surface_linearization θ r g w⟫_ℝ =
    r ^ 2 * ⟪(v : 𝔼[m + 1]), (w : 𝔼[m + 1])⟫_ℝ + ⟪g, v⟫_ℝ * ⟪g, w⟫_ℝ
  simp only [radial_surface_linearization_apply, inner_add_left, inner_add_right,
    real_inner_smul_left, real_inner_smul_right, hv, hw, hθ, mul_zero, mul_one, zero_add, add_zero]
  ring

/-- In every orthonormal tangent frame the genuine Gram matrix is `r² I + a aᵀ`,
where `a` consists of the components of the angular gradient. -/
theorem radial_surface_gram_matrix {m : ℕ} (θ : 𝕊[m])
    (B : OrthonormalBasis (Fin m) ℝ (radialSphereTangent θ)) (r : ℝ) (g : radialSphereTangent θ) :
    Matrix.gram ℝ (fun i => radial_surface_linearization θ r g (B i)) =
      r ^ 2 • (1 : Matrix (Fin m) (Fin m) ℝ) +
        Matrix.vecMulVec (fun i => ⟪g, B i⟫_ℝ) (fun i => ⟪g, B i⟫_ℝ) := by
  ext i j
  rw [Matrix.gram_apply, radial_surface_inner, B.inner_eq_ite, Matrix.add_apply, Matrix.smul_apply,
    Matrix.one_apply, Matrix.vecMulVec_apply, smul_eq_mul]

/-- The actual tangent linear map expressed in any orthonormal Euclidean domain coordinates. -/
def radial_surface_linearization_euclidean {m : ℕ} (θ : 𝕊[m])
    (B : OrthonormalBasis (Fin m) ℝ (radialSphereTangent θ)) (r : ℝ) (g : radialSphereTangent θ) :
    𝔼[m] →L[ℝ] 𝔼[m + 1] :=
  (radial_surface_linearization θ r g).comp B.repr.symm.toContinuousLinearEquiv.toContinuousLinearMap

/-- Taking the determinant of the true tangent Gram matrix gives the local
radial area factor, independent of the orthonormal tangent frame. -/
theorem rectangular_gram_jacobian_radial_surface {m : ℕ} (θ : 𝕊[m])
    (B : OrthonormalBasis (Fin m) ℝ (radialSphereTangent θ)) {r : ℝ} (hr : 0 < r)
    (g : radialSphereTangent θ) :
    rectangular_gram_jacobian (radial_surface_linearization_euclidean θ B r g) =
      r ^ m * Real.sqrt (1 + ‖g‖ ^ 2 / r ^ 2) := by
  let D := EuclideanSpace.basisFun (Fin m) ℝ
  let C := EuclideanSpace.basisFun (Fin (m + 1)) ℝ
  let L := radial_surface_linearization θ r g
  let M := LinearMap.toMatrix D.toBasis C.toBasis (radial_surface_linearization_euclidean θ B r g).toLinearMap
  have hM : (Matrix.of fun i j => C.repr (L (B j)) i) = M := by
    ext i j
    simp only [Matrix.of_apply, M, LinearMap.toMatrix_apply]
    change C.repr (L (B j)) i = C.repr (L (B.repr.symm (D j))) i
    rw [show D j = EuclideanSpace.single j 1 from EuclideanSpace.basisFun_apply (Fin m) ℝ j, B.repr_symm_single]
  have hGram : M.transpose * M = Matrix.gram ℝ (fun i => L (B i)) := by
    have h := Matrix.gram_eq_conjTranspose_mul C (fun i => L (B i))
    simp only [hM, Matrix.conjTranspose_eq_transpose_of_trivial] at h
    exact h.symm
  let a (i : Fin m) := ⟪g, B i⟫_ℝ
  let u (i : Fin m) := a i / r
  have hScale : r ^ 2 • (1 + Matrix.vecMulVec u u) =
      r ^ 2 • (1 : Matrix (Fin m) (Fin m) ℝ) + Matrix.vecMulVec a a := by
    ext i j
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.vecMulVec_apply, smul_eq_mul, u]
    field_simp [hr.ne']
  have hParseval : (∑ i, a i ^ 2) = ‖g‖ ^ 2 := by
    simpa only [a, Real.norm_eq_abs, sq_abs] using B.sum_sq_norm_inner_left g
  have hDot : u ⬝ᵥ u = ‖g‖ ^ 2 / r ^ 2 := by
    simp only [dotProduct, u, ← pow_two, div_pow, ← Finset.sum_div, hParseval]
  have hPower : Real.sqrt ((r ^ 2) ^ m) = r ^ m := by
    rw [pow_two r, mul_pow, ← pow_two, Real.sqrt_sq_eq_abs, abs_of_nonneg (pow_nonneg hr.le m)]
  change Real.sqrt (M.transpose * M).det = _
  rw [hGram]
  unfold L
  rw [radial_surface_gram_matrix θ B r g]
  change Real.sqrt (r ^ 2 • (1 : Matrix (Fin m) (Fin m) ℝ) + Matrix.vecMulVec a a).det = _
  rw [← hScale, Matrix.det_smul, Fintype.card_fin, Matrix.vecMulVec_eq Unit,
    Matrix.det_one_add_replicateCol_mul_replicateRow, hDot, Real.sqrt_mul (by positivity), hPower]

end MathLibrary.GeometricMeasureTheory
