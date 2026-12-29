import MathLibrary.GeometricMeasureTheory.RadialFirstHarmonic.RadialHarmonicEnergy
import MathLibrary.GeometricMeasureTheory.RadialFirstHarmonic.RadialSphereCovariance

/-! # The first spherical harmonic as an orthogonal projection -/

open MeasureTheory Metric Set
open scoped InnerProductSpace

namespace MathLibrary.GeometricMeasureTheory

local notation "𝔼[" n "]" => EuclideanSpace ℝ (Fin n)
local notation "𝕊[" m "]" => sphere (0 : 𝔼[m + 1]) 1

private theorem integrable_continuous_on_radial_sphere {m : ℕ}
    {E : Type*} [NormedAddCommGroup E] {f : 𝕊[m] → E} (hf : Continuous f) :
    Integrable f (radialSphereArea m) :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem radial_linear_harmonic_coordinate_formula {m : ℕ} (a : 𝔼[m + 1]) (θ : 𝕊[m]) :
    radialLinearHarmonic a θ = ∑ i : Fin (m + 1), a i * θ.val i := by
  rw [radialLinearHarmonic, PiLp.inner_apply]
  exact Finset.sum_congr rfl (fun i _ => mul_comm (θ.val i) (a i))

/-- The first harmonic is given by the scalar product with the true spherical
vector moment, scaled by the dimension over the area.

Math Workspace anchor: h-db69ea9d7bea97ac
-/
theorem radial_first_harmonic_projection_formula {m : ℕ} (u : 𝕊[m] → ℝ) (θ : 𝕊[m]) :
    radialFirstHarmonicProjection u θ =
      (((m + 1 : ℕ) : ℝ) / (radialSphereArea m).real univ) *
        ⟪(∫ η, u η • (η : 𝔼[m + 1]) ∂radialSphereArea m), (θ : 𝔼[m + 1])⟫_ℝ := by
  rw [radialFirstHarmonicProjection, radialLinearHarmonic, radialFirstHarmonicCoefficient,
    real_inner_smul_left]

theorem radial_linear_harmonic_l2_sq {m : ℕ} (a : 𝔼[m + 1]) :
    (∫ θ, radialLinearHarmonic a θ ^ 2 ∂radialSphereArea m) =
      ((radialSphereArea m).real univ / ((m + 1 : ℕ) : ℝ)) * ‖a‖ ^ 2 := by
  simpa only [radialLinearHarmonic, pow_two, real_inner_self_eq_norm_sq] using
    radial_sphere_inner_product_integral m a a

/-- The residual is orthogonal to every linear harmonic in the actual
spherical (L^2) product. -/
theorem radial_first_harmonic_residual_orthogonal {m : ℕ} {u : 𝕊[m] → ℝ} (hu : Continuous u)
    (b : 𝔼[m + 1]) :
    (∫ θ, (u θ - radialFirstHarmonicProjection u θ) * radialLinearHarmonic b θ
      ∂radialSphereArea m) = 0 := by
  let μ := radialSphereArea m
  let σ : ℝ := μ.real univ
  let d : ℝ := ((m + 1 : ℕ) : ℝ)
  let a : 𝔼[m + 1] := radialFirstHarmonicCoefficient u
  let z : 𝔼[m + 1] := ∫ θ, u θ • (θ : 𝔼[m + 1]) ∂μ
  have hσ : 0 < σ := radial_sphere_area_pos m
  have hd : 0 < d := by dsimp [d]; positivity
  have hVector : Integrable (fun θ => u θ • (θ : 𝔼[m + 1])) μ :=
    integrable_continuous_on_radial_sphere (hu.smul continuous_subtype_val)
  have hMoment : (∫ θ, u θ * radialLinearHarmonic b θ ∂μ) = ⟪b, z⟫_ℝ := by
    simpa only [z, radialLinearHarmonic, innerSL_apply_apply, real_inner_smul_right] using
      (innerSL ℝ b).integral_comp_comm hVector
  have hScale : (σ / d) * ⟪a, b⟫_ℝ = ⟪b, z⟫_ℝ := by
    change (σ / d) * ⟪(d / σ) • z, b⟫_ℝ = _
    rw [real_inner_smul_left, real_inner_comm z b]
    field_simp [hσ.ne', hd.ne']
  have hCovariance :
      (∫ θ, radialLinearHarmonic a θ * radialLinearHarmonic b θ ∂μ) =
        (σ / d) * ⟪a, b⟫_ℝ :=
    radial_sphere_inner_product_integral m a b
  have hFirst : Integrable (fun θ => u θ * radialLinearHarmonic b θ) μ :=
    integrable_continuous_on_radial_sphere (hu.mul (continuous_radialLinearHarmonic b))
  have hSecond : Integrable (fun θ => radialLinearHarmonic a θ * radialLinearHarmonic b θ) μ :=
    integrable_continuous_on_radial_sphere
      ((continuous_radialLinearHarmonic a).mul (continuous_radialLinearHarmonic b))
  change (∫ θ, (u θ - radialLinearHarmonic a θ) * radialLinearHarmonic b θ ∂μ) = _
  simp_rw [sub_mul]
  rw [integral_sub hFirst hSecond, hMoment, hCovariance, hScale, sub_self]

/-- Orthogonality gives the exact excess squared error for any other
coefficient vector. -/
theorem radial_first_harmonic_l2_error_split {m : ℕ} {u : 𝕊[m] → ℝ} (hu : Continuous u)
    (b : 𝔼[m + 1]) :
    (∫ θ, (u θ - radialLinearHarmonic b θ) ^ 2 ∂radialSphereArea m) =
      (∫ θ, (u θ - radialFirstHarmonicProjection u θ) ^ 2 ∂radialSphereArea m) +
        ((radialSphereArea m).real univ / ((m + 1 : ℕ) : ℝ)) *
          ‖radialFirstHarmonicCoefficient u - b‖ ^ 2 := by
  let μ := radialSphereArea m
  let a : 𝔼[m + 1] := radialFirstHarmonicCoefficient u
  let residual (θ : 𝕊[m]) : ℝ := u θ - radialLinearHarmonic a θ
  let difference := radialLinearHarmonic (a - b)
  have hResidual : Continuous residual := hu.sub (continuous_radialLinearHarmonic a)
  have hDifference : Continuous difference := continuous_radialLinearHarmonic (a - b)
  have hBase : Integrable (fun θ => residual θ ^ 2) μ :=
    integrable_continuous_on_radial_sphere (hResidual.pow 2)
  have hDifferenceSq : Integrable (fun θ => difference θ ^ 2) μ :=
    integrable_continuous_on_radial_sphere (hDifference.pow 2)
  have hCrossInt : Integrable (fun θ => residual θ * difference θ) μ :=
    integrable_continuous_on_radial_sphere (hResidual.mul hDifference)
  have hCross : (∫ θ, residual θ * difference θ ∂μ) = 0 :=
    radial_first_harmonic_residual_orthogonal hu (a - b)
  calc
    _ = ∫ θ, residual θ ^ 2 + 2 * (residual θ * difference θ) + difference θ ^ 2 ∂μ := by
      refine integral_congr_ae (Filter.Eventually.of_forall (fun θ => ?_))
      simp only [residual, difference, radialLinearHarmonic, inner_sub_left]
      ring
    _ = _ := by
      have hExpanded : Integrable (fun θ => residual θ ^ 2 + 2 * (residual θ * difference θ)) μ :=
        hBase.add (hCrossInt.const_mul 2)
      rw [integral_add hExpanded hDifferenceSq, integral_add hBase (hCrossInt.const_mul 2),
        integral_const_mul, hCross, mul_zero, add_zero]
      change _ + (∫ θ, radialLinearHarmonic (a - b) θ ^ 2 ∂μ) = _
      rw [radial_linear_harmonic_l2_sq]
      rfl

/-- Among all genuine linear restrictions to the sphere, the squared error
has a unique minimizing coefficient. -/
theorem radial_first_harmonic_unique_l2_minimizer {m : ℕ} {u : 𝕊[m] → ℝ} (hu : Continuous u) :
    ∃! a : 𝔼[m + 1], ∀ b : 𝔼[m + 1],
      (∫ θ, (u θ - radialLinearHarmonic a θ) ^ 2 ∂radialSphereArea m) ≤
        (∫ θ, (u θ - radialLinearHarmonic b θ) ^ 2 ∂radialSphereArea m) := by
  let a := radialFirstHarmonicCoefficient u
  let c : ℝ := (radialSphereArea m).real univ / ((m + 1 : ℕ) : ℝ)
  have hc : 0 < c := div_pos (radial_sphere_area_pos m) (by positivity)
  refine ⟨a, ?_, ?_⟩
  · intro b
    change (∫ θ, (u θ - radialFirstHarmonicProjection u θ) ^ 2 ∂radialSphereArea m) ≤ _
    rw [radial_first_harmonic_l2_error_split hu b]
    exact le_add_of_nonneg_right (mul_nonneg hc.le (sq_nonneg _))
  · intro b hb
    have hMin := hb a
    rw [radial_first_harmonic_l2_error_split hu b] at hMin
    have hNonpos : c * ‖a - b‖ ^ 2 ≤ 0 := by
      change (∫ θ, (u θ - radialFirstHarmonicProjection u θ) ^ 2 ∂radialSphereArea m) +
        c * ‖a - b‖ ^ 2 ≤
        (∫ θ, (u θ - radialFirstHarmonicProjection u θ) ^ 2 ∂radialSphereArea m) at hMin
      linarith only [hMin]
    have hSquare : ‖a - b‖ ^ 2 = 0 :=
      le_antisymm (nonpos_of_mul_nonpos_right hNonpos hc) (sq_nonneg _)
    exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hSquare))).symm

/-- The Dirichlet energy of a genuine linear harmonic is `d-1` times its
squared spherical (L^2) norm.

Math Workspace anchor: h-db69ea9d7bea97ac
-/
theorem radial_linear_harmonic_gradient_energy {m : ℕ} (a : 𝔼[m + 1]) :
    (∫ θ, ‖radialHarmonicTangentGradient a θ‖ ^ 2 ∂radialSphereArea m) =
      (m : ℝ) * (∫ θ, radialLinearHarmonic a θ ^ 2 ∂radialSphereArea m) := by
  have hTotal := radial_linear_harmonic_total_energy a
  have hL2 := radial_linear_harmonic_l2_sq a
  have hd : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  calc
    _ = (radialSphereArea m).real univ * ‖a‖ ^ 2 -
        (∫ θ, radialLinearHarmonic a θ ^ 2 ∂radialSphereArea m) := by linarith only [hTotal]
    _ = _ := by
      rw [hL2]
      field_simp [hd]
      push_cast
      ring

theorem radial_linear_harmonic_h1_eq_sqrt_dimension_mul_l2 {m : ℕ} (a : 𝔼[m + 1]) :
    Real.sqrt ((∫ θ, radialLinearHarmonic a θ ^ 2 ∂radialSphereArea m) +
      (∫ θ, ‖radialHarmonicTangentGradient a θ‖ ^ 2 ∂radialSphereArea m)) =
      Real.sqrt ((m + 1 : ℕ) : ℝ) * Real.sqrt (∫ θ, radialLinearHarmonic a θ ^ 2 ∂radialSphereArea m) := by
  let L := ∫ θ, radialLinearHarmonic a θ ^ 2 ∂radialSphereArea m
  have hScale : L + (m : ℝ) * L = ((m + 1 : ℕ) : ℝ) * L := by
    push_cast
    ring
  rw [radial_linear_harmonic_gradient_energy]
  change Real.sqrt (L + (m : ℝ) * L) = _
  rw [hScale, Real.sqrt_mul (by positivity)]

end MathLibrary.GeometricMeasureTheory
