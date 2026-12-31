import MathLibrary.OpticalCoherence.GaussianIntensityMoments
import MathLibrary.OpticalCoherence.TemporalUniformSpectralMeasures

open MeasureTheory
open scoped ComplexConjugate

noncomputable section
namespace MathLibrary.OpticalCoherence

variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- The actual detected field after deterministic multiplication at each station. -/
def opticalStationGainField (g : ι → ℂ) (E : ι → Ω → ℂ) (i : ι) (p : Ω) : ℂ :=
  g i * E i p

/-- Math Workspace anchor: h-938333d72237fc74. The raw covariance under station gain. -/
theorem opticalStationGain_cross (g : ι → ℂ) (E : ι → Ω → ℂ) (i j : ι) :
    cross μ (opticalStationGainField g E i) (opticalStationGainField g E j) =
      conj (g i) * g j * cross μ (E i) (E j) :=
  temporal_cross_scaled_pair (E i) (E j) (g i) (g j)

theorem opticalStationGain_intensity (g : ι → ℂ) (E : ι → Ω → ℂ) (i : ι) :
    intensity μ (opticalStationGainField g E i) = ‖g i‖ ^ 2 * intensity μ (E i) := by
  simp only [intensity, opticalStationGainField, norm_mul, mul_pow]
  exact integral_const_mul _ _

/-- Math Workspace anchor: h-938333d72237fc74. Normalization removes the two
positive gain magnitudes, leaving their directed phase difference. -/
theorem opticalStationGain_normalized_of_polar (g : ι → ℂ) (E : ι → Ω → ℂ)
    (r θ : ι → ℝ) (hr : ∀ i, 0 < r i) (hg : ∀ i, g i = (r i : ℂ) * phase (θ i))
    (hI : ∀ i, 0 < intensity μ (E i)) (i j : ι) :
    normalizedOpticalCoherence μ (opticalStationGainField g E i) (opticalStationGainField g E j) =
      phase (θ j - θ i) * normalizedOpticalCoherence μ (E i) (E j) := by
  have hnorm (k : ι) : ‖g k‖ = r k := by
    rw [hg, norm_mul, norm_phase, mul_one, Complex.norm_real, Real.norm_of_nonneg (hr k).le]
  have hphase : conj (g i) * g j = ((r i * r j : ℝ) : ℂ) * phase (θ j - θ i) := by
    simp only [hg, map_mul, Complex.conj_ofReal, Complex.ofReal_mul]
    calc
      _ = ((r i : ℂ) * (r j : ℂ)) * (conj (phase (θ i)) * phase (θ j)) := by ring
      _ = _ := by rw [temporal_phase_difference]
  have hroot :
      Real.sqrt ((r i ^ 2 * intensity μ (E i)) * (r j ^ 2 * intensity μ (E j))) =
        (r i * r j) * Real.sqrt (intensity μ (E i) * intensity μ (E j)) := by
    rw [show r i ^ 2 * intensity μ (E i) * (r j ^ 2 * intensity μ (E j)) =
      (r i * r j) ^ 2 * (intensity μ (E i) * intensity μ (E j)) by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (mul_pos (hr i) (hr j)).le]
  rw [normalizedOpticalCoherence, normalizedOpticalCoherence, opticalStationGain_cross,
    opticalStationGain_intensity, opticalStationGain_intensity, hnorm, hnorm, hphase, hroot]
  simp only [Complex.ofReal_mul]
  have hscale : (↑(Real.sqrt (intensity μ (E i) * intensity μ (E j))) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (mul_pos (hI i) (hI j))).ne'
  field_simp [Complex.ofReal_ne_zero.mpr (hr i).ne', Complex.ofReal_ne_zero.mpr (hr j).ne', hscale]

/-- Math Workspace anchor: h-938333d72237fc74. Arbitrary nonzero station gains
rotate the normalized coherence without creating or destroying a zero baseline. -/
theorem opticalStationGain_normalized (g : ι → ℂ) (E : ι → Ω → ℂ)
    (hg : ∀ i, g i ≠ 0) (hI : ∀ i, 0 < intensity μ (E i)) (i j : ι) :
    normalizedOpticalCoherence μ (opticalStationGainField g E i) (opticalStationGainField g E j) =
      phase (Complex.arg (g j) - Complex.arg (g i)) * normalizedOpticalCoherence μ (E i) (E j) ∧
    (normalizedOpticalCoherence μ (opticalStationGainField g E i) (opticalStationGainField g E j) = 0 ↔
      normalizedOpticalCoherence μ (E i) (E j) = 0) := by
  have hpolar (k : ι) : g k = (‖g k‖ : ℂ) * phase (Complex.arg (g k)) :=
    (Complex.norm_mul_exp_arg_mul_I (g k)).symm
  have h := opticalStationGain_normalized_of_polar g E (fun k => ‖g k‖) (fun k => Complex.arg (g k))
    (fun k => norm_pos_iff.mpr (hg k)) hpolar hI i j
  refine ⟨h, ?_⟩
  rw [h, mul_eq_zero]
  have hne : phase (Complex.arg (g j) - Complex.arg (g i)) ≠ 0 :=
    norm_ne_zero_iff.mp (by rw [norm_phase]; exact one_ne_zero)
  simp only [hne, false_or]

end MathLibrary.OpticalCoherence
