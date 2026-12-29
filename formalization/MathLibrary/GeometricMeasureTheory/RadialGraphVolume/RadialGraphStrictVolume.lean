import MathLibrary.GeometricMeasureTheory.RadialGraphVolume.RadialGraphVolume
import MathLibrary.GeometricMeasureTheory.RadialGraphVolume.RadialGraphJensen
import MathLibrary.GeometricMeasureTheory.RadialGraphVolume.RadialSphereArea

noncomputable section

open MeasureTheory Metric Set

namespace MathLibrary.GeometricMeasureTheory

local notation "𝔼[" m "]" => EuclideanSpace ℝ (Fin (m + 1))
local notation "𝕊[" m "]" => sphere (0 : 𝔼[m]) 1

private theorem volume_real_unit_ball_radial (m : ℕ) :
    (volume : Measure 𝔼[m]).real (ball 0 1) = (1 / ((m + 1 : ℕ) : ℝ)) * (radialSphereArea m).real univ := by
  have hAngular : (volume : Measure 𝔼[m]).toSphere = radialSphereArea m :=
    volume_unitSphere_measure_eq_normalized_hausdorff m
  rw [← hAngular, Measure.toSphere_real_apply_univ, finrank_euclideanSpace_fin, one_div, ← mul_assoc,
    inv_mul_cancel₀ (by positivity : ((m + 1 : ℕ) : ℝ) ≠ 0), one_mul]

/-- The actual radial-domain volume is the power moment of its positive radius
against the normalized Hausdorff surface measure on the physical unit sphere. -/
theorem volume_real_radial_graph_hausdorff {m : ℕ} {r : 𝕊[m] → ℝ} (hr : Continuous r)
    (hpos : ∀ θ, 0 < r θ) :
    (volume : Measure 𝔼[m]).real (radial_graph_domain r) =
      (1 / ((m + 1 : ℕ) : ℝ)) * ∫ θ, r θ ^ (m + 1) ∂radialSphereArea m := by
  rw [volume_real_radial_graph_domain hr hpos, volume_unitSphere_measure_eq_normalized_hausdorff m]
  rfl

/-- Equal volume is equivalent to keeping the radius power moment equal to the unit-sphere area. -/
theorem radial_graph_same_volume_iff_power_integral {m : ℕ} {r : 𝕊[m] → ℝ} (hr : Continuous r)
    (hpos : ∀ θ, 0 < r θ) :
    (volume : Measure 𝔼[m]).real (radial_graph_domain r) = (volume : Measure 𝔼[m]).real (ball 0 1) ↔
      (∫ θ, r θ ^ (m + 1) ∂radialSphereArea m) = (radialSphereArea m).real univ := by
  rw [volume_real_radial_graph_hausdorff hr hpos, volume_real_unit_ball_radial,
    mul_right_inj' (by positivity : (1 / ((m + 1 : ℕ) : ℝ)) ≠ 0)]

/-- A continuous, nonconstant, zero-mean perturbation of the unit radius
strictly increases the actual enclosed volume if every perturbed radius is positive.

Math Workspace anchor: h-f4f1195025141b95
Math Workspace anchor: h-a5cf2b21703d8920
-/
theorem radial_graph_zero_mean_volume_strict {m : ℕ} (hd : 2 ≤ m + 1)
    (u : 𝕊[m] → ℝ) (hu : Continuous u) (hNonconstant : ∃ x y, u x ≠ u y)
    (hPositive : ∀ x, 0 < 1 + u x) (hMean : (∫ x, u x ∂radialSphereArea m) = 0) :
    (volume : Measure 𝔼[m]).real (ball 0 1) <
      (volume : Measure 𝔼[m]).real (radial_graph_domain (fun x => 1 + u x)) := by
  let d : ℝ := ((m + 1 : ℕ) : ℝ)
  have hdPos : 0 < d := by dsimp [d]; positivity
  have hAngular : (volume : Measure 𝔼[m]).toSphere = radialSphereArea m :=
    volume_unitSphere_measure_eq_normalized_hausdorff m
  have hRadius : Continuous (fun x => 1 + u x) := continuous_const.add hu
  rw [volume_real_unit_ball_radial, volume_real_radial_graph_hausdorff hRadius hPositive, ← hAngular]
  exact mul_lt_mul_of_pos_left
    (radial_toSphere_jensen_strict hd u hu hNonconstant hPositive (by rwa [hAngular])) (by positivity)

end MathLibrary.GeometricMeasureTheory
