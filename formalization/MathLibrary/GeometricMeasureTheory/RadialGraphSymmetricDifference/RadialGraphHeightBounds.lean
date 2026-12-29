import MathLibrary.GeometricMeasureTheory.RadialGraphSymmetricDifference.RadialGraphSymmetricDifference
import MathLibrary.GeometricMeasureTheory.RadialGraphSymmetricDifference.RadialVolumeComparability

noncomputable section

open MeasureTheory Metric Set
open scoped symmDiff

namespace MathLibrary.GeometricMeasureTheory

local notation "𝔼[" m "]" => EuclideanSpace ℝ (Fin (m + 1))
local notation "𝕊[" m "]" => sphere (0 : 𝔼[m]) 1

/-- For heights between `-1/2` and `1/2`, the actual symmetric-difference volume
and the sphere `L¹` norm of the height bound one another by dimension constants. -/
theorem radial_graph_symmDiff_height_bounds {m : ℕ} {u : 𝕊[m] → ℝ}
    (hu : Continuous u) (hBand : ∀ θ, u θ ∈ Icc (-(1 / 2) : ℝ) (1 / 2)) :
    let K := radial_graph_domain (fun θ => 1 + u θ)
    (1 / 2 : ℝ) ^ m * (∫ θ, |u θ| ∂radialSphereArea m) ≤
      (volume : Measure 𝔼[m]).real (K ∆ ball 0 1) ∧
    (volume : Measure 𝔼[m]).real (K ∆ ball 0 1) ≤
      (3 / 2 : ℝ) ^ m * (∫ θ, |u θ| ∂radialSphereArea m) := by
  let r (θ : 𝕊[m]) : ℝ := 1 + u θ
  have hr : Continuous r := continuous_const.add hu
  have hRange (θ : 𝕊[m]) : r θ ∈ Icc (1 / 2 : ℝ) (3 / 2) :=
    ⟨by dsimp [r]; linarith [(hBand θ).1], by dsimp [r]; linarith [(hBand θ).2]⟩
  have hPositive (θ : 𝕊[m]) : 0 < r θ := lt_of_lt_of_le (by norm_num) (hRange θ).1
  have hVolume : (volume : Measure 𝔼[m]).real (radial_graph_domain r ∆ ball 0 1) =
      (∫ θ, |r θ ^ (m + 1) - 1| ∂radialSphereArea m) / ((m + 1 : ℕ) : ℝ) := by
    rw [volume_real_radial_graph_symmDiff_unit_ball hr hPositive, one_div, div_eq_mul_inv, mul_comm]
  change (1 / 2 : ℝ) ^ m * (∫ θ, |u θ| ∂radialSphereArea m) ≤
      (volume : Measure 𝔼[m]).real (radial_graph_domain r ∆ ball 0 1) ∧
    (volume : Measure 𝔼[m]).real (radial_graph_domain r ∆ ball 0 1) ≤
      (3 / 2 : ℝ) ^ m * (∫ θ, |u θ| ∂radialSphereArea m)
  rw [hVolume]
  have hHeight (θ : 𝕊[m]) : r θ - 1 = u θ := by dsimp [r]; ring
  simpa only [hHeight] using radial_integral_volume_bounds hr hRange

end MathLibrary.GeometricMeasureTheory
