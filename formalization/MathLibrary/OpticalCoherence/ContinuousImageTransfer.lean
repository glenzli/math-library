import MathLibrary.OpticalCoherence.SpatialPointSources
import Mathlib.Analysis.Convolution

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Convolution

noncomputable section
namespace MathLibrary.OpticalCoherence

/-- Incoherent image intensity of an arbitrary finite brightness measure. -/
def continuousImageIntensity (μ : Measure ℝ) (h : ℝ → ℂ) (x : ℝ) : ℝ :=
  ∫ s : ℝ, ‖h (x - s)‖ ^ 2 ∂μ

/-- Math Workspace anchor: h-1f6d6cf7ab5073f4. The integral in (5.2) exists at every image point. -/
theorem continuousImageIntensity_integrable (μ : Measure ℝ) [IsFiniteMeasure μ]
    {h : ℝ → ℂ} (hh : Continuous h) {C : ℝ} (hC : ∀ s, ‖h s‖ ≤ C) (x : ℝ) :
    Integrable (fun s : ℝ => ‖h (x - s)‖ ^ 2) μ := by
  apply intensity_integrable
  exact MemLp.of_bound (hh.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
    C (Eventually.of_forall fun s => hC (x - s))

/-- The normalized location law for a brightness measure of positive total mass. -/
def brightnessLocationLaw (μ : Measure ℝ) : Measure ℝ := (μ univ)⁻¹ • μ

theorem brightnessLocationLaw_probability (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hμ : μ ≠ 0) : IsProbabilityMeasure (brightnessLocationLaw μ) := by
  refine ⟨?_⟩
  rw [brightnessLocationLaw, Measure.smul_apply, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (Measure.measure_univ_ne_zero.mpr hμ) (measure_ne_top μ univ)

/-- The sampled field for a location and an independent unit phase. -/
def sampledImageField (μ : Measure ℝ) (h : ℝ → ℂ) (x : ℝ) (ω : ℝ × ℝ) : ℂ :=
  (Real.sqrt (μ univ).toReal : ℂ) * phase ω.2 * h (x - ω.1)

private theorem sampledImageField_norm (μ : Measure ℝ) (h : ℝ → ℂ) (x : ℝ) (ω : ℝ × ℝ) :
    ‖sampledImageField μ h x ω‖ = Real.sqrt (μ univ).toReal * ‖h (x - ω.1)‖ := by
  rw [sampledImageField, norm_mul, norm_mul, norm_phase, mul_one, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]

private theorem sampledImageField_memLp (μ : Measure ℝ) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    {h : ℝ → ℂ} (hh : Continuous h) {C : ℝ} (hC : ∀ s, ‖h s‖ ≤ C) (x : ℝ) :
    MemLp (sampledImageField μ h x) 2 (spatialSamplingMeasure ν) := by
  letI := spatialPhaseLaw_probability
  unfold spatialSamplingMeasure
  have hp : Continuous phase := by unfold phase; fun_prop
  have hc : Continuous (sampledImageField μ h x) :=
    (continuous_const.mul (hp.comp continuous_snd)).mul
      (hh.comp (continuous_const.sub continuous_fst))
  exact MemLp.of_bound hc.aestronglyMeasurable (Real.sqrt (μ univ).toReal * C)
    (Eventually.of_forall fun ω => by
      rw [sampledImageField_norm]
      exact mul_le_mul_of_nonneg_left (hC _) (Real.sqrt_nonneg _))

private theorem sampledImageField_intensity (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hμ : μ ≠ 0) (h : ℝ → ℂ) (x : ℝ) :
    intensity (spatialSamplingMeasure (brightnessLocationLaw μ)) (sampledImageField μ h x) =
      continuousImageIntensity μ h x := by
  letI := spatialPhaseLaw_probability
  letI := brightnessLocationLaw_probability μ hμ
  have htotal : (μ univ).toReal ≠ 0 :=
    ENNReal.toReal_ne_zero.mpr ⟨Measure.measure_univ_ne_zero.mpr hμ, measure_ne_top μ univ⟩
  simp only [intensity, sampledImageField_norm, mul_pow, Real.sq_sqrt ENNReal.toReal_nonneg,
    spatialSamplingMeasure, continuousImageIntensity]
  rw [integral_fun_fst (fun s : ℝ => (μ univ).toReal * ‖h (x - s)‖ ^ 2)]
  have hphase : spatialPhaseLaw.real univ = 1 := by simp [Measure.real]
  rw [hphase, one_smul]
  simp only [integral_const_mul,
    brightnessLocationLaw, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul,
    ← mul_assoc, mul_inv_cancel₀ htotal, one_mul]

/-- Math Workspace anchor: h-1f6d6cf7ab5073f4. Realization for all positive finite brightness measures. -/
theorem continuousImageIntensity_realization (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hμ : μ ≠ 0) {h : ℝ → ℂ} (hh : Continuous h) {C : ℝ} (hC : ∀ s, ‖h s‖ ≤ C) :
    let ν := brightnessLocationLaw μ
    let prob := spatialSamplingMeasure ν
    IsProbabilityMeasure prob ∧
      Measure.map (Prod.fst : ℝ × ℝ → ℝ) prob = ν ∧
      Measure.map (Prod.snd : ℝ × ℝ → ℝ) prob = spatialPhaseLaw ∧
      IndepFun (Prod.fst : ℝ × ℝ → ℝ) Prod.snd prob ∧
      (∀ x, MemLp (sampledImageField μ h x) 2 prob) ∧
      ∀ x, intensity prob (sampledImageField μ h x) = continuousImageIntensity μ h x := by
  letI := spatialPhaseLaw_probability
  letI := brightnessLocationLaw_probability μ hμ
  refine ⟨by unfold spatialSamplingMeasure; infer_instance, by simp [spatialSamplingMeasure],
    by simp [spatialSamplingMeasure], ?_, sampledImageField_memLp μ _ hh hC,
    sampledImageField_intensity μ hμ h⟩
  exact indepFun_prod (X := id) (Y := id) measurable_id measurable_id

/-- Math Workspace anchor: h-1f6d6cf7ab5073f4. Zero total brightness is realized by the zero field. -/
theorem continuousImageIntensity_zero (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : (μ univ).toReal = 0)
    (h : ℝ → ℂ) (x : ℝ) (prob : Measure ℝ) :
    intensity prob (fun _ => (0 : ℂ)) = continuousImageIntensity μ h x := by
  have hz : μ = 0 := by
    by_contra hne
    exact (ENNReal.toReal_ne_zero.mpr
      ⟨Measure.measure_univ_ne_zero.mpr hne, measure_ne_top μ univ⟩) hμ
  simp [intensity, continuousImageIntensity, hz]

/-- Math Workspace anchor: h-1f6d6cf7ab5073f4. The density formulation of (5.2) is convolution. -/
theorem continuousImageIntensity_withDensity (g : ℝ → ℝ≥0) (hg : Measurable g)
    (h : ℝ → ℂ) (x : ℝ) :
    continuousImageIntensity (volume.withDensity (fun s => (g s : ℝ≥0∞))) h x =
      ((fun s => (g s : ℝ)) ⋆[ContinuousLinearMap.mul ℝ ℝ] (fun s => ‖h s‖ ^ 2)) x := by
  unfold continuousImageIntensity
  rw [integral_withDensity_eq_integral_smul hg]
  rfl

end MathLibrary.OpticalCoherence
