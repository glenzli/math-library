import MathLibrary.GeometricMeasureTheory.RadialFirstHarmonic.RadialFirstHarmonic
import MathLibrary.GeometricMeasureTheory.RadialBarycenterFirstMode.RadialBarycenterFirstMode

/-! # The quadratic first-harmonic bound for a centered radial graph -/

open MeasureTheory Metric Set

namespace MathLibrary.GeometricMeasureTheory

local notation "𝔼[" m "]" => EuclideanSpace ℝ (Fin (m + 1))
local notation "𝕊[" m "]" => sphere (0 : 𝔼[m]) 1

/-- The true spherical (H^1) norm of the first harmonic is bounded by a
dimension constant times the integral of the squared height. The bound holds
already under zero centroid, so in particular for the chapter's equal-volume
centered regions.

Math Workspace anchor: h-bd9752049f9599e3
-/
theorem radial_first_harmonic_h1_bound (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {u : 𝕊[m] → ℝ}, Continuous u →
      (∀ θ, |u θ| ≤ (1 / 2 : ℝ)) →
      (∫ x in radial_graph_domain (fun θ => 1 + u θ), x ∂(volume : Measure 𝔼[m])) = 0 →
      Real.sqrt ((∫ θ, radialFirstHarmonicProjection u θ ^ 2 ∂radialSphereArea m) +
        (∫ θ, ‖radialHarmonicTangentGradient (radialFirstHarmonicCoefficient u) θ‖ ^ 2
          ∂radialSphereArea m)) ≤ C * ∫ θ, u θ ^ 2 ∂radialSphereArea m := by
  let area := (radialSphereArea m).real univ
  let scale : ℝ := ((m + 1 : ℕ) : ℝ) / area
  let k : ℝ := 2 ^ (m + 2) / ((m + 2 : ℕ) : ℝ)
  have hArea : 0 < area := radial_sphere_area_pos m
  have hScale : 0 < scale := div_pos (by positivity) hArea
  have hK : 0 < k := by dsimp [k]; positivity
  refine ⟨Real.sqrt area * scale * k, by positivity, ?_⟩
  intro u hu hBand hCenter
  let z : 𝔼[m] := ∫ θ, u θ • (θ : 𝔼[m]) ∂radialSphereArea m
  have hMoment : ‖z‖ ≤ k * ∫ θ, u θ ^ 2 ∂radialSphereArea m :=
    radial_barycenter_first_mode_bound hu hBand hCenter
  change Real.sqrt ((∫ θ, radialLinearHarmonic (radialFirstHarmonicCoefficient u) θ ^ 2
      ∂radialSphereArea m) +
    (∫ θ, ‖radialHarmonicTangentGradient (radialFirstHarmonicCoefficient u) θ‖ ^ 2
      ∂radialSphereArea m)) ≤ _
  rw [radial_linear_harmonic_h1_eq_area_sqrt_mul_norm]
  change Real.sqrt area * ‖scale • z‖ ≤ _
  rw [norm_smul, Real.norm_of_nonneg hScale.le, ← mul_assoc]
  exact (mul_le_mul_of_nonneg_left hMoment (by positivity : 0 ≤ Real.sqrt area * scale)).trans_eq
    (by ring)

end MathLibrary.GeometricMeasureTheory
