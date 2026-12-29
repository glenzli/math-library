import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Instances.Matrix

/-! # Continuous coefficients of the actual normal Jacobian polynomial -/

open Polynomial

noncomputable section

namespace MathLibrary.GeometricMeasureTheory

local notation "V[" m "]" => EuclideanSpace ℝ (Fin m)

private def shortNormalMatrixPolynomial {m : ℕ} (B : Matrix (Fin m) (Fin m) ℝ) : ℝ[X] :=
  (1 + (X : ℝ[X]) • B.map C).det

private theorem continuous_shortNormalMatrixPolynomial_coeff (m j : ℕ) :
    Continuous (fun B : Matrix (Fin m) (Fin m) ℝ => (shortNormalMatrixPolynomial B).coeff j) := by
  let R := MvPolynomial (Fin m × Fin m) ℝ
  let symbolic : Matrix (Fin m) (Fin m) R := Matrix.of fun i k => MvPolynomial.X (i, k)
  let p : R[X] := (1 + (X : R[X]) • symbolic.map C).det
  have hspecialize (B : Matrix (Fin m) (Fin m) ℝ) :
      p.map (MvPolynomial.eval (fun ik => B ik.1 ik.2)) = shortNormalMatrixPolynomial B := by
    unfold p shortNormalMatrixPolynomial
    rw [← Polynomial.coe_mapRingHom, RingHom.map_det]
    congr 1
    apply Matrix.ext
    intro i k
    by_cases h : i = k <;> simp [symbolic, h]
  have hEq (B : Matrix (Fin m) (Fin m) ℝ) :
      (shortNormalMatrixPolynomial B).coeff j =
        MvPolynomial.eval (fun ik => B ik.1 ik.2) (p.coeff j) := by
    rw [← hspecialize B, Polynomial.coeff_map]
  simp_rw [hEq]
  exact (MvPolynomial.continuous_eval (p.coeff j)).comp
    (continuous_pi fun i => continuous_id.matrix_elem i.1 i.2)

/-- The real polynomial whose value at a displacement is the determinant of
identity plus the displacement times the ambient normal derivative. -/
def shortNormalCurvaturePolynomial {m : ℕ} (A : V[m] →L[ℝ] V[m]) : ℝ[X] :=
  let b := (EuclideanSpace.basisFun (Fin m) ℝ).toBasis
  shortNormalMatrixPolynomial (LinearMap.toMatrix b b A.toLinearMap)

theorem eval_shortNormalCurvaturePolynomial {m : ℕ} (A : V[m] →L[ℝ] V[m]) (t : ℝ) :
    (shortNormalCurvaturePolynomial A).eval t = LinearMap.det (LinearMap.id + t • A.toLinearMap) := by
  let b := (EuclideanSpace.basisFun (Fin m) ℝ).toBasis
  rw [← LinearMap.det_toMatrix b, map_add, map_smul, LinearMap.toMatrix_id]
  change (shortNormalMatrixPolynomial (LinearMap.toMatrix b b A.toLinearMap)).eval t = _
  change (Polynomial.evalRingHom t)
    ((1 + (X : ℝ[X]) • (LinearMap.toMatrix b b A.toLinearMap).map C).det) = _
  rw [RingHom.map_det]
  congr 1
  apply Matrix.ext
  intro i k
  by_cases h : i = k <;> simp [h] <;> exact mul_comm _ _

/-- Each coefficient is a continuous polynomial function of the actual
ambient derivative. -/
theorem continuous_shortNormalCurvaturePolynomial_coeff (m j : ℕ) :
    Continuous (fun A : V[m] →L[ℝ] V[m] => (shortNormalCurvaturePolynomial A).coeff j) := by
  let b := (EuclideanSpace.basisFun (Fin m) ℝ).toBasis
  have hA : Continuous (fun A : V[m] →L[ℝ] V[m] => LinearMap.toMatrix b b A.toLinearMap) := by
    apply continuous_matrix
    intro i k
    simp only [b, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
      EuclideanSpace.basisFun_repr]
    exact (PiLp.continuous_apply _ _ i).comp (ContinuousLinearMap.apply ℝ _ (b k)).continuous
  exact (continuous_shortNormalMatrixPolynomial_coeff m j).comp hA

end MathLibrary.GeometricMeasureTheory
