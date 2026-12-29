import MathLibrary.GeometricMeasureTheory.FractionalBVIsotropicLimit.BVBallCrossSection
import MathLibrary.GeometricMeasureTheory.FractionalBVIsotropicLimit.BVBallSectionIntegral
import MathLibrary.GeometricMeasureTheory.FractionalBVIsotropicLimit.BVBallPolarMoment
import MathLibrary.GeometricMeasureTheory.RadialFirstHarmonic.RadialSphereCovariance
import MathLibrary.GeometricMeasureTheory.FractionalIntervalPerimeter.FractionalIntervalPerimeter
import MathLibrary.GeometricMeasureTheory.RegularVectorCoarea.VectorCoareaZeroDimension
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

/-! # The isotropic angular constant in the fractional perimeter limit -/

open MeasureTheory Metric Set
open scoped InnerProductSpace

namespace MathLibrary.GeometricMeasureTheory

local notation "𝔼[" n "]" => EuclideanSpace ℝ (Fin n)
local notation "𝕊[" m "]" => sphere (0 : 𝔼[m + 1]) 1

theorem bv_isotropic_first_coordinate_integral (m : ℕ) :
    (∫ θ : 𝕊[m], |θ.val 0| ∂radialSphereArea m) = 2 * bvUnitBallVolume m := by
  have hd : ((m + 2 : ℕ) : ℝ) ≠ 0 := by positivity
  apply mul_left_cancel₀ (one_div_ne_zero hd)
  rw [← bv_unit_ball_first_coordinate_polar m, bv_unit_ball_first_coordinate_cartesian m,
    bv_ball_section_weight_integral]
  ring

/-- On the physical unit sphere, the integral of the absolute directional
cosine is twice the volume of the lower-dimensional Euclidean unit ball.
The formula applies to every actual unit direction. -/
theorem bv_isotropic_angular_normalization (m : ℕ) (v : 𝔼[m + 1]) (hv : ‖v‖ = 1) :
    (∫ θ : 𝕊[m], |⟪θ.val, v⟫_ℝ| ∂radialSphereArea m) =
      2 * (volume : Measure 𝔼[m]).real (ball 0 1) := by
  let b : 𝔼[m + 1] := PiLp.single 2 (0 : Fin (m + 1)) (1 : ℝ)
  have hb : ‖b‖ = 1 := by simp [b]
  let Q : 𝔼[m + 1] ≃ₗᵢ[ℝ] 𝔼[m + 1] :=
    ((ℝ ∙ (b - v))ᗮ).reflection
  have hQ : Q b = v := Submodule.reflection_sub (hb.trans hv.symm)
  let e := radialSphereOrthogonalAction Q
  let f (θ : 𝕊[m]) := |⟪θ.val, v⟫_ℝ|
  have hPreserves := (measurePreserving_radialSphereOrthogonalAction Q).integral_comp
    e.toHomeomorph.measurableEmbedding f
  have hCoordinate (θ : 𝕊[m]) : f (e θ) = |θ.val 0| := by
    have hAxis : ⟪θ.val, b⟫_ℝ = θ.val 0 := by
      simpa [b] using EuclideanSpace.inner_single_right 0 (1 : ℝ) θ.val
    change |⟪Q θ.val, v⟫_ℝ| = _
    rw [← hQ, Q.inner_map_map, hAxis]
  calc
    _ = ∫ θ, f (e θ) ∂radialSphereArea m := hPreserves.symm
    _ = ∫ θ : 𝕊[m], |θ.val 0| ∂radialSphereArea m :=
      integral_congr_ae (Filter.Eventually.of_forall hCoordinate)
    _ = _ := bv_isotropic_first_coordinate_integral m

/-- Each point of the actual zero-dimensional sphere has unit surface mass. -/
theorem bv_zero_sphere_singleton_mass (θ : 𝕊[0]) : radialSphereArea 0 {θ} = 1 := by
  rw [radialSphereArea_apply, image_singleton, normalizedHausdorffMeasure_zero_eq_count, Measure.count_singleton]

theorem bv_isotropic_angular_normalization_dim_one (v : 𝔼[1]) (hv : ‖v‖ = 1) :
    (∫ θ : 𝕊[0], |⟪θ.val, v⟫_ℝ| ∂radialSphereArea 0) = 2 := by
  rw [bv_isotropic_angular_normalization 0 v hv, Measure.real, interval_zero_dimensional_unit_ball_volume]
  simp

end MathLibrary.GeometricMeasureTheory
