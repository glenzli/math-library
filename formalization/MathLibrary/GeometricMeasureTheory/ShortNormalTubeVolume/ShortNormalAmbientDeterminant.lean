import MathLibrary.GeometricMeasureTheory.ShortNormalTubeVolume.ShortNormalIntrinsicShape
import Mathlib.LinearAlgebra.Determinant

/-! # The ambient determinant of the intrinsic short-normal shape operator -/

namespace MathLibrary.GeometricMeasureTheory

local notation "P[" m "]" => EuclideanSpace ℝ (Fin m)
local notation "E[" m "]" => EuclideanSpace ℝ (Fin (m + 1))

variable {m : ℕ} {M : Set (E[m])} {ν : M → E[m]} {x : M}

private theorem short_normal_augmented_zero (c : ShortNormalEmbeddedChart m M ν x)
    (e : (P[m] × ℝ) ≃L[ℝ] E[m])
    (he : (e : (P[m] × ℝ) →L[ℝ] E[m]) =
      shortNormalChartDerivative (fderiv ℝ c.position c.center) (c.normal c.center))
    (u : P[m]) : e (u, 0) = fderiv ℝ c.position c.center u := by
  simpa only [shortNormalChartDerivative_apply, zero_smul, add_zero] using
    congrArg (fun A : (P[m] × ℝ) →L[ℝ] E[m] => A (u, (0 : ℝ))) he

/-- The ambient extension agrees exactly with a compatible intrinsic normal
derivative on the genuine chart tangent space. -/
theorem short_normal_chart_ambient_shape_on_tangent
    (c : ShortNormalEmbeddedChart m M ν x) (e : (P[m] × ℝ) ≃L[ℝ] E[m])
    (he : (e : (P[m] × ℝ) →L[ℝ] E[m]) =
      shortNormalChartDerivative (fderiv ℝ c.position c.center) (c.normal c.center))
    {S : normalTubeChartTangent c.position c.center →ₗ[ℝ] normalTubeChartTangent c.position c.center}
    (hS : NormalTubeChartShapeCompatible c.position c.normal c.center S)
    (v : normalTubeChartTangent c.position c.center) :
    shortNormalChartAmbientShape c e (v : E[m]) = (S v : E[m]) := by
  obtain ⟨u, hu⟩ := v.property
  have hLift : normalTubeTangentLift c.position c.center u = v := Subtype.ext hu
  have hForward : e (u, 0) = (v : E[m]) :=
    (short_normal_augmented_zero c e he u).trans hu
  have hBack : e.symm (v : E[m]) = (u, 0) := by rw [← hForward, e.symm_apply_apply]
  change fderiv ℝ c.normal c.center (e.symm (v : E[m])).1 = (S v : E[m])
  rw [hBack, ← hLift]
  exact (hS u).symm

/-- The true ambient extension vanishes on the normal axis, so adding the
identity contributes one extra factor of one to the tangent determinant. -/
theorem short_normal_chart_ambient_det_eq_tangent
    (c : ShortNormalEmbeddedChart m M ν x) (e : (P[m] × ℝ) ≃L[ℝ] E[m])
    (he : (e : (P[m] × ℝ) →L[ℝ] E[m]) =
      shortNormalChartDerivative (fderiv ℝ c.position c.center) (c.normal c.center))
    {S : normalTubeChartTangent c.position c.center →ₗ[ℝ] normalTubeChartTangent c.position c.center}
    (hS : NormalTubeChartShapeCompatible c.position c.normal c.center S) (t : ℝ) :
    LinearMap.det (LinearMap.id + t • (shortNormalChartAmbientShape c e).toLinearMap) =
      LinearMap.det (LinearMap.id + t • S) := by
  let eₗ := e.toLinearEquiv
  let A := (shortNormalChartAmbientShape c e).toLinearMap
  let tangentCoordinate : P[m] ≃ₗ[ℝ] normalTubeChartTangent c.position c.center :=
    LinearEquiv.ofInjective (fderiv ℝ c.position c.center).toLinearMap c.regular
  let Q := tangentCoordinate.symm.conj S
  have hQ (u : P[m]) : fderiv ℝ c.position c.center (Q u) = fderiv ℝ c.normal c.center u := by
    change (tangentCoordinate (tangentCoordinate.symm (S (tangentCoordinate u))) : E[m]) = _
    rw [tangentCoordinate.apply_symm_apply]
    exact hS u
  have hBlock : A = eₗ.conj (Q.prodMap (0 : ℝ →ₗ[ℝ] ℝ)) := by
    apply LinearMap.ext
    intro y
    change fderiv ℝ c.normal c.center (e.symm y).1 = e (Q (e.symm y).1, (0 : ℝ))
    rw [short_normal_augmented_zero c e he, hQ]
  have hStretch : (LinearMap.id + t • A : E[m] →ₗ[ℝ] E[m]) =
      eₗ.conj ((LinearMap.id + t • Q).prodMap (LinearMap.id : ℝ →ₗ[ℝ] ℝ)) := by
    apply LinearMap.ext
    intro y
    obtain ⟨z, rfl⟩ := eₗ.surjective y
    simp only [LinearMap.add_apply, LinearMap.id_apply, LinearMap.smul_apply, hBlock,
      LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply, LinearMap.prodMap_apply,
      LinearMap.zero_apply]
    change eₗ z + t • eₗ (Q z.1, (0 : ℝ)) = eₗ (z.1 + t • Q z.1, z.2)
    rw [← map_smul, ← map_add]
    exact congrArg eₗ (Prod.ext rfl (by simp))
  have hTangentStretch : (LinearMap.id + t • Q : P[m] →ₗ[ℝ] P[m]) =
      tangentCoordinate.symm.conj (LinearMap.id + t • S) := by
    apply LinearMap.ext
    intro u
    simp only [LinearMap.add_apply, LinearMap.id_apply, LinearMap.smul_apply,
      LinearEquiv.conj_apply_apply, LinearEquiv.symm_symm]
    change u + t • tangentCoordinate.symm (S (tangentCoordinate u)) =
      tangentCoordinate.symm (tangentCoordinate u + t • S (tangentCoordinate u))
    rw [map_add, map_smul, LinearEquiv.symm_apply_apply]
  change LinearMap.det (LinearMap.id + t • A) = _
  rw [hStretch, LinearEquiv.conj_apply, LinearMap.comp_assoc, LinearMap.det_conj,
    LinearMap.det_prodMap, LinearMap.det_id, mul_one, hTangentStretch,
    LinearEquiv.conj_apply, LinearMap.comp_assoc, LinearMap.det_conj]

end MathLibrary.GeometricMeasureTheory
