import MathLibrary.GeometricMeasureTheory.FractionalPolarVariation.VectorPolarDensity
import MathLibrary.GeometricMeasureTheory.FractionalPolarVariation.BVPolarTestVariation
import MathLibrary.GeometricMeasureTheory.FractionalPolarVariation.FractionalWeightedRadial
import MathLibrary.GeometricMeasureTheory.FractionalPolarVariation.FractionalAngularCoefficient
import MathLibrary.GeometricMeasureTheory.BVDirectionalTranslation.BVDirectionalTranslation

/-! # The weighted fractional limit of a finite-variation distributional gradient -/

open Filter MeasureTheory Metric Set
open scoped ENNReal InnerProductSpace Topology

namespace MathLibrary.GeometricMeasureTheory

local notation "𝔼[" m "]" => EuclideanSpace ℝ (Fin (m + 1))
local notation "𝕊[" m "]" => sphere (0 : 𝔼[m]) 1

/-- The signed directional component of a Euclidean vector measure. -/
noncomputable def bvDirectionalSignedMeasure {m : ℕ} (D : VectorMeasure 𝔼[m] 𝔼[m]) (v : 𝔼[m]) :
    SignedMeasure 𝔼[m] :=
  D.mapRange (innerSL ℝ v).toAddMonoidHom (innerSL ℝ v).continuous

/-- The claimed vector measure is the distributional gradient, tested in
every direction against genuine compactly supported scalar tests. -/
def HasBVDistributionalGradient {m : ℕ} (u : 𝔼[m] → ℝ) (D : VectorMeasure 𝔼[m] 𝔼[m]) : Prop :=
  ∀ (v : 𝔼[m]) (φ : 𝔼[m] → ℝ), ContDiff ℝ 1 φ → HasCompactSupport φ →
    (∫ x, u x * fderiv ℝ φ x v) = -bvSignedTestIntegral (bvDirectionalSignedMeasure D v) φ

/-- The weighted fractional limit of a BV function involves the actual
angular coefficient of the unit polar density of its distributional gradient.

Math Workspace anchor: h-82b034f9694ff841
Math Workspace anchor: h-6bde6e1f90820165
-/
theorem tendsto_fractional_weighted_bv {m : ℕ} {u : 𝔼[m] → ℝ} {w : 𝕊[m] → ℝ}
    (hu : Integrable u) (hw : Integrable w (radialSphereArea m))
    (D : VectorMeasure 𝔼[m] 𝔼[m]) (hFinite : D.variation univ ≠ ∞)
    (hDerivative : HasBVDistributionalGradient u D) :
    ∃ G : 𝔼[m] → 𝔼[m], Measurable G ∧ Integrable G D.variation ∧
      D.variation.withDensityᵥ G = D ∧ ((fun x => ‖G x‖) =ᵐ[D.variation] (fun _ => (1 : ℝ))) ∧
      Tendsto (fractionalWeightedRadialIntegral u w (Ioi 0)) (𝓝[<] (1 : ℝ))
        (𝓝 (∫ x, fractionalAngularNormalCoefficient w (G x) ∂D.variation)) := by
  let μ := D.variation
  letI : IsFiniteMeasure μ := ⟨hFinite.lt_top⟩
  obtain ⟨G, hMeas, hG, hDensity, hUnit⟩ := exists_euclidean_vector_measure_polar_density D hFinite
  refine ⟨G, hMeas, hG, hDensity, hUnit, ?_⟩
  let V (θ : 𝕊[m]) := ∫ x, |⟪(θ : 𝔼[m]), G x⟫_ℝ| ∂μ
  have hPoint (v : 𝔼[m]) : Integrable (fun x => ⟪v, G x⟫_ℝ) μ :=
    (innerSL ℝ v).integrable_comp hG
  have hMeasure (v : 𝔼[m]) : bvDirectionalSignedMeasure D v = μ.withDensityᵥ (fun x => ⟪v, G x⟫_ℝ) := by
    unfold bvDirectionalSignedMeasure
    rw [← hDensity]
    exact bv_mapRange_withDensity hG (innerSL ℝ v)
  have hVar (θ : 𝕊[m]) : bvDirectionalVariation u (θ : 𝔼[m]) = ENNReal.ofReal (V θ) := by
    apply bv_directional_variation_eq_of_signed_density_pairings (hPoint (θ : 𝔼[m]))
    intro φ hφ
    rw [hDerivative θ φ hφ.1 hφ.2.1, hMeasure]
  have hQuotient (θ : 𝕊[m]) (r : ℝ) :
      fractionalDirectionalQuotient u θ r = bvTranslationL1 u (θ : 𝔼[m]) r / r := rfl
  have hNonnegative (θ : 𝕊[m]) : 0 ≤ V θ := integral_nonneg fun _ => abs_nonneg _
  have hBound (θ : 𝕊[m]) : V θ ≤ μ.real univ := by
    have hNorm : ‖(θ : 𝔼[m])‖ = 1 := mem_sphere_zero_iff_norm.mp θ.prop
    have hPairBound : ∀ᵐ x ∂μ, |⟪(θ : 𝔼[m]), G x⟫_ℝ| ≤ 1 :=
      hUnit.mono fun x hx => by
        have h := abs_real_inner_le_norm (θ : 𝔼[m]) (G x)
        simpa only [hNorm, one_mul, hx] using h
    have h := integral_mono_ae (hPoint (θ : 𝔼[m])).abs (integrable_const (1 : ℝ)) hPairBound
    simpa only [integral_const, smul_eq_mul, mul_one] using h
  have hCharacter (θ : 𝕊[m]) :=
    bv_directional_translation_characterization hu θ (by rw [hVar]; exact ENNReal.ofReal_ne_top)
  have hUniform (θ : 𝕊[m]) (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) 1) :
      fractionalDirectionalQuotient u θ r ≤ μ.real univ := by
    have h := (hCharacter θ).1 r hr.1
    rw [hVar, ENNReal.toReal_ofReal (hNonnegative θ)] at h
    exact (le_of_eq_of_le (hQuotient θ r) h).trans (hBound θ)
  have hLimit (θ : 𝕊[m]) :
      Tendsto (fractionalDirectionalQuotient u θ) (𝓝[>] (0 : ℝ)) (𝓝 (V θ)) := by
    simpa only [hQuotient, hVar, ENNReal.toReal_ofReal (hNonnegative θ)] using (hCharacter θ).2
  have hAngular := fractional_angular_integral_eq_polar hw hMeas.aemeasurable (hUnit.mono (fun _ h => h.le))
  change (∫ θ, w θ * V θ ∂radialSphereArea m) = _ at hAngular
  rw [← hAngular]
  exact tendsto_fractional_weighted_radial hu hw hUniform hLimit

end MathLibrary.GeometricMeasureTheory
