import MathLibrary.GeometricMeasureTheory.RadialFirstHarmonic.RadialHarmonicDifferential
import MathLibrary.GeometricMeasureTheory.RadialVolumeCompensation.RadialVolumePolynomial

/-! # The exact spherical (H^1) norm of a linear harmonic -/

open MeasureTheory Metric Set

namespace MathLibrary.GeometricMeasureTheory

local notation "𝔼[" n "]" => EuclideanSpace ℝ (Fin n)
local notation "𝕊[" m "]" => sphere (0 : 𝔼[m + 1]) 1

/-- The ambient vector of coefficients of the first harmonic. -/
noncomputable def radialFirstHarmonicCoefficient {m : ℕ} (u : 𝕊[m] → ℝ) : 𝔼[m + 1] :=
  (((m + 1 : ℕ) : ℝ) / (radialSphereArea m).real univ) •
    (∫ θ, u θ • (θ : 𝔼[m + 1]) ∂radialSphereArea m)

/-- The linear harmonic given by the spherical first moment of the profile. -/
noncomputable def radialFirstHarmonicProjection {m : ℕ} (u : 𝕊[m] → ℝ) : 𝕊[m] → ℝ :=
  radialLinearHarmonic (radialFirstHarmonicCoefficient u)

theorem radial_linear_harmonic_total_energy {m : ℕ} (a : 𝔼[m + 1]) :
    (∫ θ, radialLinearHarmonic a θ ^ 2 ∂radialSphereArea m) +
      (∫ θ, ‖radialHarmonicTangentGradient a θ‖ ^ 2 ∂radialSphereArea m) =
      (radialSphereArea m).real univ * ‖a‖ ^ 2 := by
  let μ := radialSphereArea m
  have hIntValue : Integrable (fun θ => radialLinearHarmonic a θ ^ 2) μ :=
    ((continuous_radialLinearHarmonic a).pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hIntGradient : Integrable (fun θ => ‖radialHarmonicTangentGradient a θ‖ ^ 2) μ :=
    ((continuous_radialHarmonicTangentGradient a).norm.pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  calc
    _ = ∫ θ, radialLinearHarmonic a θ ^ 2 + ‖radialHarmonicTangentGradient a θ‖ ^ 2 ∂μ :=
      (integral_add hIntValue hIntGradient).symm
    _ = ∫ _ : 𝕊[m], ‖a‖ ^ 2 ∂μ :=
      integral_congr_ae (Filter.Eventually.of_forall (radial_linear_harmonic_pointwise_energy a))
    _ = _ := by rw [integral_const, smul_eq_mul]

/-- The actual induced spherical (H^1) norm is the coefficient norm times
the square root of the sphere's area. -/
theorem radial_linear_harmonic_h1_eq_area_sqrt_mul_norm {m : ℕ} (a : 𝔼[m + 1]) :
    Real.sqrt ((∫ θ, radialLinearHarmonic a θ ^ 2 ∂radialSphereArea m) +
      (∫ θ, ‖radialHarmonicTangentGradient a θ‖ ^ 2 ∂radialSphereArea m)) =
      Real.sqrt ((radialSphereArea m).real univ) * ‖a‖ := by
  rw [radial_linear_harmonic_total_energy, Real.sqrt_mul (radial_sphere_area_pos m).le,
    Real.sqrt_sq (norm_nonneg a)]

end MathLibrary.GeometricMeasureTheory
