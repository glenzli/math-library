import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! # The induced spherical differential of a linear harmonic -/

open Metric
open scoped Manifold InnerProductSpace

namespace MathLibrary.GeometricMeasureTheory

local notation "𝔼[" n "]" => EuclideanSpace ℝ (Fin n)
local notation "𝕊[" m "]" => sphere (0 : 𝔼[m + 1]) 1

local instance (m : ℕ) : Fact (Module.finrank ℝ 𝔼[m + 1] = m + 1) :=
  ⟨by simp [finrank_euclideanSpace]⟩

/-- The restriction of an ambient real linear functional to the physical sphere. -/
noncomputable def radialLinearHarmonic {m : ℕ} (a : 𝔼[m + 1]) (θ : 𝕊[m]) : ℝ :=
  ⟪a, (θ : 𝔼[m + 1])⟫_ℝ

/-- The tangent component of the ambient gradient, embedded in the physical
Euclidean space. -/
noncomputable def radialHarmonicTangentGradient {m : ℕ} (a : 𝔼[m + 1]) (θ : 𝕊[m]) :
    𝔼[m + 1] :=
  ((ℝ ∙ (θ : 𝔼[m + 1]))ᗮ).starProjection a

theorem continuous_radialLinearHarmonic {m : ℕ} (a : 𝔼[m + 1]) :
    Continuous (radialLinearHarmonic a) :=
  continuous_const.inner continuous_subtype_val

theorem radial_harmonic_tangent_gradient_mem {m : ℕ} (a : 𝔼[m + 1]) (θ : 𝕊[m]) :
    radialHarmonicTangentGradient a θ ∈ (ℝ ∙ (θ : 𝔼[m + 1]))ᗮ :=
  (Submodule.orthogonalProjection _ a).property

theorem radial_harmonic_tangent_gradient_eq {m : ℕ} (a : 𝔼[m + 1]) (θ : 𝕊[m]) :
    radialHarmonicTangentGradient a θ = a - radialLinearHarmonic a θ • (θ : 𝔼[m + 1]) := by
  have hUnit : ‖(θ : 𝔼[m + 1])‖ = 1 := mem_sphere_zero_iff_norm.mp θ.property
  rw [radialHarmonicTangentGradient, Submodule.starProjection_orthogonal_val,
    Submodule.starProjection_unit_singleton ℝ hUnit a, radialLinearHarmonic, real_inner_comm]

theorem continuous_radialHarmonicTangentGradient {m : ℕ} (a : 𝔼[m + 1]) :
    Continuous (radialHarmonicTangentGradient a) := by
  have h : radialHarmonicTangentGradient a = fun θ => a - radialLinearHarmonic a θ • (θ : 𝔼[m + 1]) :=
    funext (radial_harmonic_tangent_gradient_eq a)
  rw [h]
  exact continuous_const.sub ((continuous_radialLinearHarmonic a).smul continuous_subtype_val)

/-- The actual manifold differential is represented by the orthogonal
projection of the ambient gradient onto the tangent plane. -/
theorem mfderiv_radial_linear_harmonic {m : ℕ} (a : 𝔼[m + 1]) (θ : 𝕊[m]) :
    let J : TangentSpace (𝓡 m) θ →L[ℝ] 𝔼[m + 1] :=
      mfderiv (𝓡 m) 𝓘(ℝ, 𝔼[m + 1]) ((↑) : 𝕊[m] → 𝔼[m + 1]) θ
    mfderiv (𝓡 m) 𝓘(ℝ, ℝ) (radialLinearHarmonic a) θ =
      (innerSL ℝ (radialHarmonicTangentGradient a θ)).comp J := by
  let inclusion : 𝕊[m] → 𝔼[m + 1] := (↑)
  let J : TangentSpace (𝓡 m) θ →L[ℝ] 𝔼[m + 1] :=
    mfderiv (𝓡 m) 𝓘(ℝ, 𝔼[m + 1]) inclusion θ
  have hInclusion : MDifferentiableAt (𝓡 m) 𝓘(ℝ, 𝔼[m + 1]) inclusion θ :=
    (contMDiff_coe_sphere (n := m) θ).mdifferentiableAt one_ne_zero
  have hAmbient : HasFDerivAt (fun x : 𝔼[m + 1] => ⟪a, x⟫_ℝ) (innerSL ℝ a) (θ : 𝔼[m + 1]) :=
    (innerSL ℝ a).hasFDerivAt
  have hD :
      mfderiv (𝓡 m) 𝓘(ℝ, ℝ) (radialLinearHarmonic a) θ = (innerSL ℝ a).comp J := by
    change mfderiv (𝓡 m) 𝓘(ℝ, ℝ) ((fun x : 𝔼[m + 1] => ⟪a, x⟫_ℝ) ∘ inclusion) θ = _
    rw [mfderiv_comp θ hAmbient.differentiableAt.mdifferentiableAt hInclusion,
      mfderiv_eq_fderiv, hAmbient.fderiv]
    rfl
  change _ = (innerSL ℝ (radialHarmonicTangentGradient a θ)).comp J
  rw [hD]
  ext w
  have hRange : J.range = (ℝ ∙ (θ : 𝔼[m + 1]))ᗮ := range_mfderiv_coe_sphere θ
  have hOrth : ⟪(θ : 𝔼[m + 1]), J w⟫_ℝ = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_right.mp
      (hRange ▸ LinearMap.mem_range_self J.toLinearMap w)
  simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    radial_harmonic_tangent_gradient_eq, inner_sub_left, real_inner_smul_left, hOrth,
    mul_zero, sub_zero]

theorem radial_linear_harmonic_pointwise_energy {m : ℕ} (a : 𝔼[m + 1]) (θ : 𝕊[m]) :
    (radialLinearHarmonic a θ) ^ 2 + ‖radialHarmonicTangentGradient a θ‖ ^ 2 = ‖a‖ ^ 2 := by
  have hUnit : ‖(θ : 𝔼[m + 1])‖ = 1 := mem_sphere_zero_iff_norm.mp θ.property
  simpa only [Submodule.starProjection_unit_singleton ℝ hUnit a, norm_smul, hUnit, mul_one,
    Real.norm_eq_abs, sq_abs, real_inner_comm (θ : 𝔼[m + 1]) a, radialLinearHarmonic,
    radialHarmonicTangentGradient] using
    (Submodule.norm_sq_eq_add_norm_sq_starProjection a (ℝ ∙ (θ : 𝔼[m + 1]))).symm

end MathLibrary.GeometricMeasureTheory
