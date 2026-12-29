import MathLibrary.MathematicalRelativity.ThinLensMassSheet
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! Surface brightness and absolute flux in the same angular mass-sheet model. -/

open MeasureTheory
open scoped Pointwise

namespace MathLibrary.MathematicalRelativity

/-- A transparent static lens reads source surface brightness at its actual source angle.
Math Workspace anchor: h-d5afb53046809bda -/
noncomputable def thinLensImageBrightness (ψ source : ThinLensScreen → ℝ)
    (θ : ThinLensScreen) : ℝ :=
  source (thinLensImageToSource ψ θ)

/-- Surface brightness in the rescaled angular source coordinates.
Math Workspace anchor: h-d5afb53046809bda -/
noncomputable def thinLensRescaledBrightness (factor : ℝ) (source : ThinLensScreen → ℝ)
    (ξ : ThinLensScreen) : ℝ :=
  source (factor⁻¹ • ξ)

/-- The actual brightness pattern is identical at every model image coordinate where
the projected potential is differentiable.
Math Workspace anchor: h-d5afb53046809bda -/
theorem thin_lens_mass_sheet_brightness {factor : ℝ} (hf : 0 < factor)
    {ψ : ThinLensScreen → ℝ} {θ : ThinLensScreen} (hψ : DifferentiableAt ℝ ψ θ)
    (source : ThinLensScreen → ℝ) :
    thinLensImageBrightness (thinLensMassSheet factor ψ) (thinLensRescaledBrightness factor source) θ =
      thinLensImageBrightness ψ source θ := by
  unfold thinLensImageBrightness thinLensRescaledBrightness
  rw [thin_lens_mass_sheet_source_map hψ factor, smul_smul, inv_mul_cancel₀ hf.ne', one_smul]

/-- The integrated angular source flux is multiplied by the squared scale factor, even
though the pointwise image brightness is unchanged.
Math Workspace anchor: h-d5afb53046809bda -/
theorem thin_lens_mass_sheet_source_flux {factor : ℝ} (hf : 0 < factor)
    {source : ThinLensScreen → ℝ} (hSource : Integrable source thinLensScreenArea) :
    Integrable (thinLensRescaledBrightness factor source) thinLensScreenArea ∧
      (∫ ξ, thinLensRescaledBrightness factor source ξ ∂thinLensScreenArea) =
        factor^2*(∫ ξ, source ξ ∂thinLensScreenArea) := by
  unfold thinLensRescaledBrightness
  exact ⟨hSource.comp_smul (inv_ne_zero hf.ne'),
    by simpa only [finrank_euclideanSpace_fin, smul_eq_mul] using
      Measure.integral_comp_inv_smul_of_nonneg thinLensScreenArea source hf.le⟩

private theorem thin_lens_calibrated_factor {factor q : ℝ} (hf : 0 < factor) (hq : q ≠ 0) :
    factor^2*q = q ↔ factor = 1 := by
  constructor
  · intro h
    have hs : factor^2 = 1 := mul_right_cancel₀ hq (by simpa only [one_mul] using h)
    exact (sq_eq_sq₀ hf.le zero_le_one).mp (by simpa only [one_pow] using hs)
  · intro h
    rw [h, one_pow, one_mul]

/-- An independently known nonzero unlensed flux fixes the positive mass-sheet scale.
Math Workspace anchor: h-d5afb53046809bda -/
theorem thin_lens_mass_sheet_fixed_source_flux_iff {factor : ℝ} (hf : 0 < factor)
    {source : ThinLensScreen → ℝ} (hSource : Integrable source thinLensScreenArea)
    (hFlux : (∫ ξ, source ξ ∂thinLensScreenArea) ≠ 0) :
    (∫ ξ, thinLensRescaledBrightness factor source ξ ∂thinLensScreenArea) =
        (∫ ξ, source ξ ∂thinLensScreenArea) ↔ factor = 1 := by
  rw [(thin_lens_mass_sheet_source_flux hf hSource).2]
  exact thin_lens_calibrated_factor hf hFlux

/-- Independently knowing a finite nonzero angular area likewise fixes the scale of the source.
Math Workspace anchor: h-d5afb53046809bda -/
theorem thin_lens_mass_sheet_fixed_source_area_iff {factor : ℝ} (hf : 0 < factor)
    (region : Set ThinLensScreen) (hArea : (thinLensScreenArea region).toReal ≠ 0) :
    (thinLensScreenArea (factor • region)).toReal =
      (thinLensScreenArea region).toReal ↔ factor = 1 := by
  have hScale := Measure.addHaar_smul_of_nonneg thinLensScreenArea hf.le region
  rw [finrank_euclideanSpace_fin] at hScale
  rw [hScale, ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg factor)]
  exact thin_lens_calibrated_factor hf hArea

end MathLibrary.MathematicalRelativity
