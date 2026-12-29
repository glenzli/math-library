import MathLibrary.GeometricMeasureTheory.SmoothGraph.SmoothGraphArea
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.LinearAlgebra.Matrix.SchurComplement

open Function Matrix MeasureTheory Set
open scoped ENNReal Matrix InnerProductSpace Gradient

namespace MathLibrary.GeometricMeasureTheory

open MathLibrary.Analysis

local notation "𝔼[" d "]" => EuclideanSpace ℝ (Fin d)

private noncomputable def scalarCoordinate : ℝ →L[ℝ] 𝔼[1] :=
  (ContinuousLinearMap.id ℝ ℝ).smulRight (PiLp.single 2 (0 : Fin 1) (1 : ℝ))

private theorem scalarCoordinate_zero (r : ℝ) : scalarCoordinate r 0 = r := by
  simp [scalarCoordinate]

/-- The scalar graph has the original parameter coordinates followed by the
one real height coordinate.

Math Workspace anchor: h-aca309df0beed2e7
-/
noncomputable def scalarEuclideanGraph {m : ℕ} (u : 𝔼[m] → ℝ) (x : 𝔼[m]) : 𝔼[m + 1] :=
  euclideanGraph (scalarCoordinate ∘ u) x

/-- The last coordinate of the scalar graph is the actual scalar height.

Math Workspace anchor: h-aca309df0beed2e7
-/
theorem scalarEuclideanGraph_height {m : ℕ} (u : 𝔼[m] → ℝ) (x : 𝔼[m]) :
    (EuclideanSpace.finAddEquivProd (scalarEuclideanGraph u x)).2 0 = u x := by
  rw [scalarEuclideanGraph, euclideanGraph_coordinates]
  exact scalarCoordinate_zero (u x)

private theorem scalarHeight_derivative {m : ℕ} {u : 𝔼[m] → ℝ} {x : 𝔼[m]}
    (h : DifferentiableAt ℝ u x) :
    fderiv ℝ (scalarCoordinate ∘ u) x = scalarCoordinate.comp (fderiv ℝ u x) :=
  (scalarCoordinate.hasFDerivAt.comp x h.hasFDerivAt).fderiv

private theorem scalarHeight_matrix_eq_gradient_row {m : ℕ} {u : 𝔼[m] → ℝ} {x : 𝔼[m]}
    (h : DifferentiableAt ℝ u x) (i : Fin m) :
    LinearMap.toMatrix (EuclideanSpace.basisFun (Fin m) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis (fderiv ℝ (scalarCoordinate ∘ u) x).toLinearMap
        0 i = (∇ u x) i := by
  rw [scalarHeight_derivative h, LinearMap.toMatrix_apply,
    OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr]
  change scalarCoordinate (fderiv ℝ u x (EuclideanSpace.basisFun (Fin m) ℝ i)) 0 = _
  rw [scalarCoordinate_zero, ← inner_gradient_left h, EuclideanSpace.inner_basisFun_real]

/-- The scalar height's Gram operator sends a vector to its inner product
with the gradient times the gradient. This includes the zero-gradient case.

Math Workspace anchor: h-aca309df0beed2e7
-/
theorem scalarHeight_gramOperator_apply {m : ℕ} {u : 𝔼[m] → ℝ} {x : 𝔼[m]}
    (h : DifferentiableAt ℝ u x) (v : 𝔼[m]) :
    let A := fderiv ℝ (scalarCoordinate ∘ u) x
    (A.toLinearMap.adjoint.comp A.toLinearMap) v = ⟪∇ u x, v⟫_ℝ • ∇ u x := by
  dsimp only
  rw [scalarHeight_derivative h]
  apply ext_inner_left ℝ
  intro w
  have hInner (a b : ℝ) : ⟪scalarCoordinate a, scalarCoordinate b⟫_ℝ = a * b := by
    rw [PiLp.inner_apply, Fin.sum_univ_one, scalarCoordinate_zero, scalarCoordinate_zero]
    exact mul_comm b a
  simp only [LinearMap.comp_apply, LinearMap.adjoint_inner_right, ContinuousLinearMap.coe_coe,
    ContinuousLinearMap.comp_apply, inner_smul_right]
  rw [hInner, ← inner_gradient_left (y := w) h, ← inner_gradient_left (y := v) h,
    real_inner_comm (∇ u x) w, mul_comm]

/-- In the scalar case the graph Jacobian is `√(1 + ‖∇ u‖²)` with the
actual gradient in the Euclidean source.

Math Workspace anchor: h-aca309df0beed2e7
-/
theorem scalarEuclideanGraph_gramJacobian {m : ℕ} {u : 𝔼[m] → ℝ} {x : 𝔼[m]}
    (h : DifferentiableAt ℝ u x) :
    rectangular_gram_jacobian (fderiv ℝ (scalarEuclideanGraph u) x) =
      Real.sqrt (1 + ‖∇ u x‖ ^ 2) := by
  let B := LinearMap.toMatrix (EuclideanSpace.basisFun (Fin m) ℝ).toBasis
    (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis (fderiv ℝ (scalarCoordinate ∘ u) x).toLinearMap
  have hdiff : DifferentiableAt ℝ (scalarCoordinate ∘ u) x :=
    scalarCoordinate.differentiableAt.comp x h
  have hg := euclideanGraph_gramJacobian hdiff
  change rectangular_gram_jacobian (fderiv ℝ (scalarEuclideanGraph u) x) =
    Real.sqrt ((1 + B.transpose * B).det) at hg
  have hrow (i : Fin m) : B 0 i = (∇ u x) i := scalarHeight_matrix_eq_gradient_row h i
  rw [hg, Matrix.det_one_add_mul_comm, Matrix.det_fin_one, Matrix.add_apply,
    Matrix.one_apply_eq, Matrix.mul_apply]
  rw [EuclideanSpace.real_norm_sq_eq]
  simp only [Matrix.transpose_apply, hrow, pow_two]

/-- The normalized area of a scalar graph uses the gradient norm expression
on every Borel subset of the open parameter domain.

Math Workspace anchor: h-aca309df0beed2e7
-/
theorem smoothScalarGraph_area {m : ℕ} {u : 𝔼[m] → ℝ} {U S : Set 𝔼[m]}
    (hU : IsOpen U) (hS : MeasurableSet S) (hSU : S ⊆ U) (hu : ContDiffOn ℝ 1 u U) :
    MeasurableSet (scalarEuclideanGraph u '' S) ∧
      normalizedHausdorffMeasure m (scalarEuclideanGraph u '' S) =
        ∫⁻ x in S, ENNReal.ofReal (Real.sqrt (1 + ‖∇ u x‖ ^ 2)) := by
  let v := scalarCoordinate ∘ u
  have hv : ContDiffOn ℝ 1 v U := scalarCoordinate.contDiff.comp_contDiffOn hu
  have hdiff (x) (hx : x ∈ U) : DifferentiableAt ℝ u x :=
    ((hu.differentiableOn (by norm_num)) x hx).differentiableAt (hU.mem_nhds hx)
  obtain ⟨hm, ha⟩ := smoothEuclideanGraph_area hU hS hSU hv
  refine ⟨hm, ha.trans (setLIntegral_congr_fun hS (fun x hx => ?_))⟩
  have hux := hdiff x (hSU hx)
  have hvx : DifferentiableAt ℝ v x := scalarCoordinate.differentiableAt.comp x hux
  dsimp only
  rw [← euclideanGraph_gramJacobian hvx]
  exact congrArg ENNReal.ofReal (scalarEuclideanGraph_gramJacobian hux)

end MathLibrary.GeometricMeasureTheory
