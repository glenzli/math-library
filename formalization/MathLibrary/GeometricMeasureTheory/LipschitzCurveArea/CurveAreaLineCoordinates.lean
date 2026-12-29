import MathLibrary.GeometricMeasureTheory.LinearHausdorffArea.NormalizedLinearArea
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

open Function Matrix MeasureTheory Set
open scoped ENNReal Matrix

namespace MathLibrary.GeometricMeasureTheory

open MathLibrary.Analysis

local notation "𝔼[" d "]" => EuclideanSpace ℝ (Fin d)

/-- The unique Cartesian coordinate identifies the Euclidean line with the
real parameter line by a linear isometry.

Math Workspace anchor: h-cbe1ed4af14be25f
-/
noncomputable def euclideanLineCoordinate : 𝔼[1] ≃ₗᵢ[ℝ] ℝ where
  toLinearEquiv := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 1 => ℝ)).toLinearEquiv.trans
    (LinearEquiv.funUnique (Fin 1) ℝ ℝ)
  norm_map' := fun v => by
    change ‖v 0‖ = ‖v‖
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.sqrt_sq (norm_nonneg _)]

@[simp]
theorem euclideanLineCoordinate_apply (v : 𝔼[1]) : euclideanLineCoordinate v = v 0 := rfl

/-- The first-dimensional normalization leaves the diameter-cost Hausdorff
measure unchanged in every ambient space.

Math Workspace anchor: h-cbe1ed4af14be25f
-/
theorem normalizedHausdorffMeasure_one_eq_hausdorffMeasure
    {X : Type*} [EMetricSpace X] [MeasurableSpace X] [BorelSpace X] :
    (normalizedHausdorffMeasure 1 : Measure X) = Measure.hausdorffMeasure 1 := by
  have hLine : (Measure.hausdorffMeasure 1 : Measure 𝔼[1]) = volume := by
    calc
      _ = Measure.map euclideanLineCoordinate.symm (Measure.hausdorffMeasure 1 : Measure ℝ) :=
        (euclideanLineCoordinate.symm.toIsometryEquiv.map_hausdorffMeasure 1).symm
      _ = _ := by rw [hausdorffMeasure_real, euclideanLineCoordinate.symm.measurePreserving.map_eq]
  have hConstant : hausdorffCubeConstant 1 = 1 := by
    rw [hausdorffCubeConstant, Nat.cast_one, hLine, euclideanUnitCube_volume]
  simp [normalizedHausdorffMeasure, hConstant]

/-- For any genuinely one-dimensional derivative, the Gram Jacobian is the
norm of its value on the unit coordinate vector.

Math Workspace anchor: h-cbe1ed4af14be25f
-/
theorem rectangular_gram_jacobian_euclidean_line {n : ℕ} (D : 𝔼[1] →L[ℝ] 𝔼[n]) :
    rectangular_gram_jacobian D = ‖D (EuclideanSpace.single 0 1)‖ := by
  let B := EuclideanSpace.basisFun (Fin 1) ℝ
  let C := EuclideanSpace.basisFun (Fin n) ℝ
  let M := LinearMap.toMatrix B.toBasis C.toBasis D.toLinearMap
  have hM (i : Fin n) : M i 0 = D (EuclideanSpace.single 0 1) i := by
    dsimp only [M]
    rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr]
    change D (B 0) i = _
    rw [EuclideanSpace.basisFun_apply]
  change Real.sqrt (M.transpose * M).det = _
  rw [Matrix.det_fin_one, Matrix.mul_apply]
  simp only [Matrix.transpose_apply, hM, ← pow_two, ← EuclideanSpace.real_norm_sq_eq,
    Real.sqrt_sq (norm_nonneg _)]

/-- The derivative of the Euclidean-coordinate version is the actual real
parameter derivative composed with the coordinate equivalence. This holds
also at points where the ordinary derivative is defined to be zero.

Math Workspace anchor: h-cbe1ed4af14be25f
-/
theorem fderiv_comp_euclideanLineCoordinate {n : ℕ} (f : ℝ → 𝔼[n]) (x : 𝔼[1]) :
    fderiv ℝ (f ∘ euclideanLineCoordinate) x =
      (fderiv ℝ f (euclideanLineCoordinate x)).comp
        euclideanLineCoordinate.toContinuousLinearEquiv.toContinuousLinearMap := by
  let e := euclideanLineCoordinate.toContinuousLinearEquiv
  by_cases hx : DifferentiableAt ℝ f (e x)
  · exact (hx.hasFDerivAt.comp x e.toContinuousLinearMap.hasFDerivAt).fderiv
  · have hComp : ¬ DifferentiableAt ℝ (f ∘ e) x := by
      intro h
      have hAt : DifferentiableAt ℝ (f ∘ e) (e.symm (e x)) := by rwa [e.symm_apply_apply]
      have hBack := hAt.comp (e x) e.symm.differentiableAt
      have hEq : (f ∘ e) ∘ e.symm = f := by
        funext t
        simp [Function.comp_def]
      rw [hEq] at hBack
      exact hx hBack
    change fderiv ℝ (f ∘ e) x = (fderiv ℝ f (e x)).comp e.toContinuousLinearMap
    rw [fderiv_zero_of_not_differentiableAt hx, fderiv_zero_of_not_differentiableAt hComp,
      ContinuousLinearMap.zero_comp]

/-- In one parameter the area Jacobian is exactly the true vector speed,
without a change of the time scale.

Math Workspace anchor: h-cbe1ed4af14be25f
-/
theorem gramJacobian_comp_euclideanLineCoordinate {n : ℕ} (f : ℝ → 𝔼[n]) (x : 𝔼[1]) :
    rectangular_gram_jacobian (fderiv ℝ (f ∘ euclideanLineCoordinate) x) =
      ‖deriv f (euclideanLineCoordinate x)‖ := by
  rw [fderiv_comp_euclideanLineCoordinate, rectangular_gram_jacobian_euclidean_line,
    ContinuousLinearMap.comp_apply, deriv]
  have hOne : euclideanLineCoordinate.toContinuousLinearEquiv.toContinuousLinearMap
      (EuclideanSpace.single 0 1) = 1 := by
    change euclideanLineCoordinate (EuclideanSpace.single 0 1) = 1
    simp
  rw [hOne]

end MathLibrary.GeometricMeasureTheory
