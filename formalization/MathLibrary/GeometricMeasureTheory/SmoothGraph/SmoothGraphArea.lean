import MathLibrary.GeometricMeasureTheory.SmoothArea.SmoothInjectiveAreaFormula
import Mathlib.Analysis.InnerProductSpace.ProdL2

open Function Matrix MeasureTheory Set
open scoped ENNReal Matrix InnerProductSpace

namespace MathLibrary.GeometricMeasureTheory

open MathLibrary.Analysis

local notation "𝔼[" d "]" => EuclideanSpace ℝ (Fin d)

/-- The graph in the Euclidean space with the source coordinates first.

Math Workspace anchor: h-aca309df0beed2e7
-/
noncomputable def euclideanGraph {m k : ℕ} (u : 𝔼[m] → 𝔼[k]) (x : 𝔼[m]) : 𝔼[m + k] :=
  EuclideanSpace.finAddEquivProd.symm (x, u x)

/-- The Euclidean coordinate split recovers the parameter and the graph height.

Math Workspace anchor: h-aca309df0beed2e7
-/
theorem euclideanGraph_coordinates {m k : ℕ} (u : 𝔼[m] → 𝔼[k]) (x : 𝔼[m]) :
    EuclideanSpace.finAddEquivProd (euclideanGraph u x) = (x, u x) :=
  EuclideanSpace.finAddEquivProd.apply_symm_apply _

/-- The graph derivative has first block the identity and second block the
given derivative of the graph height.

Math Workspace anchor: h-aca309df0beed2e7
-/
noncomputable def euclideanGraphDifferential {m k : ℕ} (A : 𝔼[m] →L[ℝ] 𝔼[k]) :
    𝔼[m] →L[ℝ] 𝔼[m + k] :=
  EuclideanSpace.finAddEquivProd.symm.toContinuousLinearMap.comp ((ContinuousLinearMap.id ℝ _).prod A)

/-- This block derivative agrees with the genuine Fréchet derivative of the
graph parameterization.

Math Workspace anchor: h-aca309df0beed2e7
-/
theorem hasFDerivAt_euclideanGraph {m k : ℕ} {u : 𝔼[m] → 𝔼[k]} {x : 𝔼[m]} {A : 𝔼[m] →L[ℝ] 𝔼[k]}
    (h : HasFDerivAt u A x) :
    HasFDerivAt (euclideanGraph u) (euclideanGraphDifferential A) x := by
  let e : (𝔼[m] × 𝔼[k]) →L[ℝ] 𝔼[m + k] := EuclideanSpace.finAddEquivProd.symm.toContinuousLinearMap
  exact e.hasFDerivAt.comp x ((hasFDerivAt_id x).prodMk h)

private theorem euclideanGraphDifferential_coordinates {m k : ℕ} (A : 𝔼[m] →L[ℝ] 𝔼[k]) (x : 𝔼[m]) :
    EuclideanSpace.finAddEquivProd (euclideanGraphDifferential A x) = (x, A x) :=
  EuclideanSpace.finAddEquivProd.apply_symm_apply _

/-- The first coordinate block makes every graph injective.

Math Workspace anchor: h-aca309df0beed2e7
-/
theorem euclideanGraph_injective {m k : ℕ} (u : 𝔼[m] → 𝔼[k]) : Injective (euclideanGraph u) := by
  intro x y h
  have heq := congrArg (fun z : 𝔼[m + k] => (EuclideanSpace.finAddEquivProd z).1) h
  simpa only [euclideanGraph_coordinates] using heq

/-- The graph's block derivative has full column rank.

Math Workspace anchor: h-aca309df0beed2e7
-/
theorem euclideanGraphDifferential_injective {m k : ℕ} (A : 𝔼[m] →L[ℝ] 𝔼[k]) :
    Injective (euclideanGraphDifferential A) := by
  intro x y h
  have heq := congrArg (fun z : 𝔼[m + k] => (EuclideanSpace.finAddEquivProd z).1) h
  simpa only [euclideanGraphDifferential_coordinates] using heq

/-- At any point where the height is differentiable, the genuine graph
derivative has full column rank.

Math Workspace anchor: h-aca309df0beed2e7
-/
theorem fderiv_euclideanGraph_injective {m k : ℕ} {u : 𝔼[m] → 𝔼[k]} {x : 𝔼[m]}
    (h : DifferentiableAt ℝ u x) : Injective (fderiv ℝ (euclideanGraph u) x) := by
  rw [(hasFDerivAt_euclideanGraph h.hasFDerivAt).fderiv]
  exact euclideanGraphDifferential_injective _

/-- The genuine graph parameterization is continuously differentiable
whenever its height is.

Math Workspace anchor: h-aca309df0beed2e7
-/
theorem contDiffOn_euclideanGraph {m k : ℕ} {u : 𝔼[m] → 𝔼[k]} {U : Set 𝔼[m]}
    (h : ContDiffOn ℝ 1 u U) : ContDiffOn ℝ 1 (euclideanGraph u) U := by
  let e : (𝔼[m] × 𝔼[k]) →L[ℝ] 𝔼[m + k] := EuclideanSpace.finAddEquivProd.symm.toContinuousLinearMap
  exact e.contDiff.comp_contDiffOn (contDiff_id.contDiffOn.prodMk h)

private noncomputable def euclideanGraphOrthogonalSplit (m k : ℕ) :
    𝔼[m + k] ≃ₗᵢ[ℝ] WithLp 2 (𝔼[m] × 𝔼[k]) :=
  (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ finSumFinEquiv.symm).trans
    (PiLp.sumPiLpEquivProdLpPiLp 2 (fun _ : Fin m ⊕ Fin k => ℝ))

private theorem euclideanGraphOrthogonalSplit_differential {m k : ℕ}
    (A : 𝔼[m] →L[ℝ] 𝔼[k]) (x : 𝔼[m]) :
    euclideanGraphOrthogonalSplit m k (euclideanGraphDifferential A x) = WithLp.toLp 2 (x, A x) := by
  apply (WithLp.equiv 2 (𝔼[m] × 𝔼[k])).injective
  exact euclideanGraphDifferential_coordinates A x

private theorem inner_euclideanGraphDifferential {m k : ℕ} (A : 𝔼[m] →L[ℝ] 𝔼[k]) (x y : 𝔼[m]) :
    ⟪euclideanGraphDifferential A x, euclideanGraphDifferential A y⟫_ℝ =
      ⟪x, y⟫_ℝ + ⟪A x, A y⟫_ℝ := by
  calc
    _ = ⟪euclideanGraphOrthogonalSplit m k (euclideanGraphDifferential A x),
        euclideanGraphOrthogonalSplit m k (euclideanGraphDifferential A y)⟫_ℝ :=
      ((euclideanGraphOrthogonalSplit m k).inner_map_map _ _).symm
    _ = _ := by rw [euclideanGraphOrthogonalSplit_differential, euclideanGraphOrthogonalSplit_differential]; rfl

/-- In Euclidean inner products the graph derivative's Gram operator is
the identity plus the Gram operator of its last block.

Math Workspace anchor: h-aca309df0beed2e7
-/
theorem euclideanGraphDifferential_adjoint_comp {m k : ℕ} (A : 𝔼[m] →L[ℝ] 𝔼[k]) :
    (euclideanGraphDifferential A).toLinearMap.adjoint.comp (euclideanGraphDifferential A).toLinearMap =
      LinearMap.id + A.toLinearMap.adjoint.comp A.toLinearMap := by
  apply LinearMap.ext
  intro x
  apply ext_inner_left ℝ
  intro y
  simp only [LinearMap.comp_apply, LinearMap.adjoint_inner_right, LinearMap.add_apply,
    LinearMap.id_apply, inner_add_right, ContinuousLinearMap.coe_coe]
  exact inner_euclideanGraphDifferential A y x

private theorem coordMatrix_adjoint_comp {m n : ℕ} (A : 𝔼[m] →L[ℝ] 𝔼[n]) :
    let bm := (EuclideanSpace.basisFun (Fin m) ℝ).toBasis
    let bn := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
    let B := LinearMap.toMatrix bm bn A.toLinearMap
    LinearMap.toMatrix bm bm (A.toLinearMap.adjoint.comp A.toLinearMap) = B.transpose * B := by
  dsimp only
  rw [LinearMap.toMatrix_comp (EuclideanSpace.basisFun (Fin m) ℝ).toBasis
    (EuclideanSpace.basisFun (Fin n) ℝ).toBasis (EuclideanSpace.basisFun (Fin m) ℝ).toBasis]
  have hAdj := (LinearMap.toMatrix_adjoint (EuclideanSpace.basisFun (Fin m) ℝ)
    (EuclideanSpace.basisFun (Fin n) ℝ) A.toLinearMap).trans
      (Matrix.conjTranspose_eq_transpose_of_trivial _)
  exact congrArg (fun M : Matrix (Fin m) (Fin n) ℝ =>
    M * LinearMap.toMatrix (EuclideanSpace.basisFun (Fin m) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin n) ℝ).toBasis A.toLinearMap) hAdj

/-- The graph derivative has the textbook Gram matrix `I + Duᵀ Du` in the
standard Euclidean coordinates.

Math Workspace anchor: h-aca309df0beed2e7
-/
theorem euclideanGraphDifferential_gramMatrix {m k : ℕ} (A : 𝔼[m] →L[ℝ] 𝔼[k]) :
    let bm := (EuclideanSpace.basisFun (Fin m) ℝ).toBasis
    let bk := (EuclideanSpace.basisFun (Fin k) ℝ).toBasis
    let bmk := (EuclideanSpace.basisFun (Fin (m + k)) ℝ).toBasis
    let B := LinearMap.toMatrix bm bk A.toLinearMap
    let M := LinearMap.toMatrix bm bmk (euclideanGraphDifferential A).toLinearMap
    M.transpose * M = 1 + B.transpose * B := by
  dsimp only
  rw [← coordMatrix_adjoint_comp (euclideanGraphDifferential A), euclideanGraphDifferential_adjoint_comp,
    map_add, LinearMap.toMatrix_id, coordMatrix_adjoint_comp A]

/-- The Gram Jacobian of the graph is the positive square root of the
determinant in (8.5).

Math Workspace anchor: h-aca309df0beed2e7
-/
theorem euclideanGraph_gramJacobian {m k : ℕ} {u : 𝔼[m] → 𝔼[k]} {x : 𝔼[m]}
    (h : DifferentiableAt ℝ u x) :
    let B := LinearMap.toMatrix (EuclideanSpace.basisFun (Fin m) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin k) ℝ).toBasis (fderiv ℝ u x).toLinearMap
    rectangular_gram_jacobian (fderiv ℝ (euclideanGraph u) x) = Real.sqrt ((1 + B.transpose * B).det) := by
  dsimp only
  rw [(hasFDerivAt_euclideanGraph h.hasFDerivAt).fderiv, rectangular_gram_jacobian,
    euclideanGraphDifferential_gramMatrix]

/-- The graph over every Borel subset of the open parameter set is Borel
and its normalized area is the integral of (8.5).

Math Workspace anchor: h-aca309df0beed2e7
-/
theorem smoothEuclideanGraph_area {m k : ℕ} {u : 𝔼[m] → 𝔼[k]} {U S : Set 𝔼[m]}
    (hU : IsOpen U) (hS : MeasurableSet S) (hSU : S ⊆ U) (hu : ContDiffOn ℝ 1 u U) :
    MeasurableSet (euclideanGraph u '' S) ∧
      normalizedHausdorffMeasure m (euclideanGraph u '' S) =
        ∫⁻ x in S,
          let B := LinearMap.toMatrix (EuclideanSpace.basisFun (Fin m) ℝ).toBasis
            (EuclideanSpace.basisFun (Fin k) ℝ).toBasis (fderiv ℝ u x).toLinearMap
          ENNReal.ofReal (Real.sqrt ((1 + B.transpose * B).det)) := by
  have hdiff (x) (hx : x ∈ U) : DifferentiableAt ℝ u x :=
    ((hu.differentiableOn (by norm_num)) x hx).differentiableAt (hU.mem_nhds hx)
  have hRank (x) (hx : x ∈ U) : Injective (fderiv ℝ (euclideanGraph u) x) :=
    fderiv_euclideanGraph_injective (hdiff x hx)
  obtain ⟨hm, hf⟩ := smoothInjective_areaFormula hU hS hSU
    (contDiffOn_euclideanGraph hu) (euclideanGraph_injective u).injOn hRank
  refine ⟨hm, hf.trans (setLIntegral_congr_fun hS (fun x hx => ?_))⟩
  rw [rectifiableAreaDensity, euclideanGraph_gramJacobian (hdiff x (hSU hx))]

end MathLibrary.GeometricMeasureTheory
