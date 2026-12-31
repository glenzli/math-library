import MathLibrary.OpticalCoherence.FirstOrder
import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

open MeasureTheory Set Real FourierTransform SchwartzMap Filter
open scoped ComplexConjugate FourierTransform RealInnerProductSpace

noncomputable section
namespace MathLibrary.OpticalCoherence

private abbrev PupilLp := Lp ℂ 2 (volume : Measure ℝ)

/-- The coherent impulse response is the inverse Fourier integral of the pupil. -/
def pupilImpulse (P : ℝ → ℂ) : ℝ → ℂ := 𝓕⁻ P

/-- Math Workspace anchor: h-2158bb0952af44fb. The inverse Fourier convention of (5.3). -/
theorem pupilImpulse_eq_integral (P : ℝ → ℂ) (x : ℝ) :
    pupilImpulse P x = ∫ ξ : ℝ, P ξ * phase (2 * Real.pi * ξ * x) := by
  rw [pupilImpulse, Real.fourierInv_eq']
  congr with ξ
  have hinner : ⟪ξ, x⟫ = ξ * x := by
    change x * ξ = ξ * x
    exact mul_comm x ξ
  simp only [phase, smul_eq_mul, hinner, mul_comm (P ξ), mul_assoc]

theorem pupilImpulse_continuous {P : ℝ → ℂ} (hP : Integrable P) :
    Continuous (pupilImpulse P) :=
  VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar continuous_inner.neg hP

theorem pupilImpulse_norm_le (P : ℝ → ℂ) (x : ℝ) :
    ‖pupilImpulse P x‖ ≤ ∫ ξ : ℝ, ‖P ξ‖ :=
  VectorFourier.norm_fourierIntegral_le_integral_norm Real.fourierChar volume (-innerₗ ℝ) P x

private theorem pupilImpulse_sub_eq_fourier_modulated (P : ℝ → ℂ) (x s : ℝ) :
    pupilImpulse P (x - s) = 𝓕 (fun ξ : ℝ => P ξ * phase (2 * π * ξ * x)) s := by
  rw [pupilImpulse_eq_integral, Real.fourier_real_eq_integral_exp_smul]
  congr with ξ
  simp only [phase, smul_eq_mul]
  calc
    _ = P ξ * (Complex.exp (↑(-2 * π * ξ * s) * Complex.I) *
        Complex.exp (↑(2 * π * ξ * x) * Complex.I)) := by
      rw [← Complex.exp_add]
      congr 2
      push_cast
      ring
    _ = _ := by ring

/-- Math Workspace anchor: h-2158bb0952af44fb. The pupil multiplies the coherent amplitude spectrum. -/
theorem coherentImage_pupilMultiplier {P a : ℝ → ℂ} (hP : Integrable P)
    (ha : Integrable a) (x : ℝ) :
    Integrable (fun s : ℝ => pupilImpulse P (x - s) * a s) ∧
      (∫ s : ℝ, pupilImpulse P (x - s) * a s) =
        ∫ ξ : ℝ, P ξ * 𝓕 a ξ * phase (2 * π * ξ * x) := by
  have hm : ∀ s : ℝ, ‖pupilImpulse P (x - s)‖ ≤ ∫ ξ : ℝ, ‖P ξ‖ :=
    fun s => pupilImpulse_norm_le P (x - s)
  refine ⟨?_, ?_⟩
  · refine (ha.norm.const_mul (∫ ξ : ℝ, ‖P ξ‖)).mono' ?_ ?_
    · have hh : Continuous (fun s : ℝ => pupilImpulse P (x - s)) :=
        (pupilImpulse_continuous hP).comp (continuous_const.sub continuous_id)
      exact hh.aestronglyMeasurable.mul ha.aestronglyMeasurable
    · exact Eventually.of_forall fun s => by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hm s) (norm_nonneg _)
  let Q : ℝ → ℂ := fun ξ => P ξ * phase (2 * π * ξ * x)
  have hQ : Integrable Q := by
    refine hP.norm.mono' (hP.aestronglyMeasurable.mul ?_) ?_
    · have hφ : Continuous (fun ξ : ℝ => phase (2 * π * ξ * x)) := by unfold phase; fun_prop
      exact hφ.aestronglyMeasurable
    · exact Eventually.of_forall fun ξ => by simp [Q, norm_phase]
  have hswap := VectorFourier.integral_fourierIntegral_smul_eq_flip
    (μ := volume) (ν := volume) (L := innerₗ ℝ) Real.continuous_fourierChar
    continuous_inner hQ ha
  rw [flip_innerₗ] at hswap
  calc
    _ = ∫ s : ℝ, 𝓕 Q s * a s := by
      apply integral_congr_ae
      exact Eventually.of_forall fun s => congrArg (fun z => z * a s)
        (pupilImpulse_sub_eq_fourier_modulated P x s)
    _ = ∫ ξ : ℝ, Q ξ * 𝓕 a ξ := hswap
    _ = _ := by congr with ξ; simp only [Q]; ring

private theorem pupilImpulse_ae_lp {P : ℝ → ℂ} (hP₁ : Integrable P) (hP₂ : MemLp P 2) :
    pupilImpulse P =ᵐ[volume] ((𝓕⁻ (hP₂.toLp P) : PupilLp) : ℝ → ℂ) := by
  let F : PupilLp := hP₂.toLp P
  refine ae_eq_of_integral_contDiff_smul_eq (pupilImpulse_continuous hP₁).locallyIntegrable
    ((Lp.memLp (𝓕⁻ F)).locallyIntegrable (by norm_num)) ?_
  intro g hg hgs
  let φ : 𝓢(ℝ, ℂ) :=
    (hgs.comp_left (g := Complex.ofRealCLM) rfl).toSchwartzMap (Complex.ofRealCLM.contDiff.comp hg)
  have hflip : (-innerₗ ℝ).flip = -innerₗ ℝ := by
    apply LinearMap.ext fun x => LinearMap.ext fun y => ?_
    change -⟪y, x⟫ = -⟪x, y⟫
    rw [real_inner_comm]
  have hswap := VectorFourier.integral_fourierIntegral_smul_eq_flip
    (μ := volume) (ν := volume) (L := -innerₗ ℝ) Real.continuous_fourierChar
    continuous_inner.neg hP₁ φ.integrable
  rw [hflip] at hswap
  have htest : (∫ x : ℝ, φ x • pupilImpulse P x) = ∫ x : ℝ, (𝓕⁻ φ) x • P x := by
    rw [SchwartzMap.fourierInv_coe]
    let IP := VectorFourier.fourierIntegral Real.fourierChar volume (-innerₗ ℝ) P
    let Iφ := VectorFourier.fourierIntegral Real.fourierChar volume (-innerₗ ℝ) (φ : ℝ → ℂ)
    change (∫ x : ℝ, φ x * IP x) = ∫ x : ℝ, Iφ x * P x
    calc
      _ = ∫ x : ℝ, IP x * φ x := integral_congr_ae (Eventually.of_forall fun x => mul_comm _ _)
      _ = ∫ x : ℝ, P x * Iφ x := hswap
      _ = _ := integral_congr_ae (Eventually.of_forall fun x => mul_comm _ _)
  change (∫ x : ℝ, φ x • pupilImpulse P x) = ∫ x : ℝ, φ x • (𝓕⁻ F) x
  calc
    _ = ∫ x : ℝ, (𝓕⁻ φ) x • P x := htest
    _ = ∫ x : ℝ, (𝓕⁻ φ) x • F x := integral_congr_ae
      (hP₂.coeFn_toLp.mono fun x hx => congrArg (fun y : ℂ => (𝓕⁻ φ) x • y) hx.symm)
    _ = (𝓕⁻ (Lp.toTemperedDistribution F)) φ := by
      rw [TemperedDistribution.fourierInv_apply, Lp.toTemperedDistribution_apply]
    _ = _ := by
      rw [Lp.fourierInv_toTemperedDistribution_eq]
      exact Lp.toTemperedDistribution_apply _ _

theorem pupilImpulse_memLp {P : ℝ → ℂ} (hP₁ : Integrable P) (hP₂ : MemLp P 2) :
    MemLp (pupilImpulse P) 2 :=
  (Lp.memLp (𝓕⁻ (hP₂.toLp P))).ae_eq (pupilImpulse_ae_lp hP₁ hP₂).symm

private theorem pupilImpulse_toLp {P : ℝ → ℂ} (hP₁ : Integrable P) (hP₂ : MemLp P 2) :
    (pupilImpulse_memLp hP₁ hP₂).toLp (pupilImpulse P) = 𝓕⁻ (hP₂.toLp P) := by
  apply Lp.ext
  exact (MemLp.coeFn_toLp _).trans (pupilImpulse_ae_lp hP₁ hP₂)

private theorem pupilImpulse_cross {P Q : ℝ → ℂ} (hP₁ : Integrable P) (hP₂ : MemLp P 2)
    (hQ₁ : Integrable Q) (hQ₂ : MemLp Q 2) :
    cross volume (pupilImpulse P) (pupilImpulse Q) = cross volume P Q := by
  rw [cross_eq_inner (pupilImpulse_memLp hP₁ hP₂) (pupilImpulse_memLp hQ₁ hQ₂),
    cross_eq_inner hP₂ hQ₂, pupilImpulse_toLp hP₁ hP₂, pupilImpulse_toLp hQ₁ hQ₂]
  exact (Lp.fourierTransformₗᵢ ℝ ℂ).symm.inner_map_map _ _

/-- Math Workspace anchor: h-95af6e2c6fdf03ea. Equality of the two actual energy integrals. -/
theorem pupilImpulse_energy {P : ℝ → ℂ} (hP₁ : Integrable P) (hP₂ : MemLp P 2) :
    intensity volume (pupilImpulse P) = intensity volume P := by
  have hcross := pupilImpulse_cross hP₁ hP₂ hP₁ hP₂
  rw [cross_self, cross_self] at hcross
  exact Complex.ofReal_injective hcross

private theorem pupilImpulse_translate (P : ℝ → ℂ) (ν x : ℝ) :
    pupilImpulse (fun ξ => P (ξ + ν)) x = Real.fourierChar (-⟪ν, x⟫) • pupilImpulse P x :=
  congrFun (VectorFourier.fourierIntegral_comp_add_right
    Real.fourierChar (volume : Measure ℝ) (-innerₗ ℝ) P ν) x

/-- C is the unnormalized pupil autocorrelation at frequency lag `ν`. -/
def pupilAutocorrelation (P : ℝ → ℂ) (ν : ℝ) : ℂ :=
  ∫ ξ : ℝ, P (ξ + ν) * conj (P ξ)

private theorem pupilAutocorrelation_eq_cross (P : ℝ → ℂ) (ν : ℝ) :
    pupilAutocorrelation P ν = cross volume P (fun ξ => P (ξ + ν)) := by
  simp only [pupilAutocorrelation, cross, mul_comm]

theorem fourier_impulse_intensity_eq_autocorrelation {P : ℝ → ℂ}
    (hP₁ : Integrable P) (hP₂ : MemLp P 2) (ν : ℝ) :
    𝓕 (fun x => (‖pupilImpulse P x‖ ^ 2 : ℂ)) ν = pupilAutocorrelation P ν := by
  let Q : ℝ → ℂ := fun ξ => P (ξ + ν)
  have hshift := measurePreserving_add_right (volume : Measure ℝ) ν
  have hQ₁ : Integrable Q := hshift.integrable_comp_of_integrable hP₁
  have hQ₂ : MemLp Q 2 := hP₂.comp_measurePreserving hshift
  rw [pupilAutocorrelation_eq_cross, ← pupilImpulse_cross hP₁ hP₂ hQ₁ hQ₂]
  rw [Real.fourier_eq, cross]
  apply integral_congr_ae
  filter_upwards [] with x
  rw [show pupilImpulse Q x = _ from pupilImpulse_translate P ν x,
    real_inner_comm ν x, Circle.smul_def, Circle.smul_def, ← Complex.conj_mul']
  simp only [smul_eq_mul]
  ring

/-- The point spread function normalized by the actual impulse response energy. -/
def incoherentPointSpread (P : ℝ → ℂ) (x : ℝ) : ℝ :=
  ‖pupilImpulse P x‖ ^ 2 / intensity volume (pupilImpulse P)

/-- The optical transfer function is the Fourier transform of the unit integral point spread. -/
def incoherentOpticalTransfer (P : ℝ → ℂ) : ℝ → ℂ :=
  𝓕 (fun x => (incoherentPointSpread P x : ℂ))

theorem pupilEnergy_pos {P : ℝ → ℂ} (hP₂ : MemLp P 2) (hP₀ : ¬ P =ᵐ[volume] 0) :
    0 < intensity volume P := by
  refine lt_of_le_of_ne (intensity_nonneg P) fun he => ?_
  exact hP₀ ((intensity_eq_zero_iff hP₂).mp he.symm)

theorem incoherentPointSpread_integrable {P : ℝ → ℂ} (hP₁ : Integrable P) (hP₂ : MemLp P 2) :
    Integrable (incoherentPointSpread P) := by
  simpa only [incoherentPointSpread, div_eq_mul_inv] using
    (intensity_integrable (pupilImpulse_memLp hP₁ hP₂)).mul_const
      (intensity volume (pupilImpulse P))⁻¹

theorem incoherentPointSpread_nonneg (P : ℝ → ℂ) (x : ℝ) :
    0 ≤ incoherentPointSpread P x :=
  div_nonneg (sq_nonneg _) (intensity_nonneg (pupilImpulse P))

theorem integral_incoherentPointSpread {P : ℝ → ℂ} (hP₁ : Integrable P)
    (hP₂ : MemLp P 2) (hP₀ : ¬ P =ᵐ[volume] 0) :
    ∫ x : ℝ, incoherentPointSpread P x = 1 := by
  simp only [incoherentPointSpread, div_eq_mul_inv, integral_mul_const]
  change intensity volume (pupilImpulse P) * (intensity volume (pupilImpulse P))⁻¹ = 1
  rw [pupilImpulse_energy hP₁ hP₂]
  exact mul_inv_cancel₀ (pupilEnergy_pos hP₂ hP₀).ne'

/-- Math Workspace anchor: h-95af6e2c6fdf03ea. The normalized autocorrelation identity (5.4). -/
theorem incoherentOpticalTransfer_eq_autocorrelation {P : ℝ → ℂ} (hP₁ : Integrable P)
    (hP₂ : MemLp P 2) (ν : ℝ) :
    incoherentOpticalTransfer P ν = pupilAutocorrelation P ν / (intensity volume P : ℂ) := by
  calc
    _ = 𝓕 (fun x => (‖pupilImpulse P x‖ ^ 2 : ℂ)) ν / (intensity volume (pupilImpulse P) : ℂ) := by
      simp only [incoherentOpticalTransfer, incoherentPointSpread, Real.fourier_eq,
        div_eq_mul_inv, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_pow,
        Circle.smul_def, smul_eq_mul, ← mul_assoc]
      exact integral_mul_const _ (fun v : ℝ =>
        (Real.fourierChar (-⟪v, ν⟫) : ℂ) * (‖pupilImpulse P v‖ : ℂ) ^ 2)
    _ = _ := by rw [fourier_impulse_intensity_eq_autocorrelation hP₁ hP₂, pupilImpulse_energy hP₁ hP₂]

theorem incoherentOpticalTransfer_zero {P : ℝ → ℂ} (hP₁ : Integrable P)
    (hP₂ : MemLp P 2) (hP₀ : ¬ P =ᵐ[volume] 0) :
    incoherentOpticalTransfer P 0 = 1 := by
  rw [incoherentOpticalTransfer_eq_autocorrelation hP₁ hP₂, pupilAutocorrelation_eq_cross]
  simp only [add_zero, cross_self]
  exact div_self (by exact_mod_cast (pupilEnergy_pos hP₂ hP₀).ne')

theorem incoherentOpticalTransfer_norm_le {P : ℝ → ℂ} (hP₁ : Integrable P)
    (hP₂ : MemLp P 2) (hP₀ : ¬ P =ᵐ[volume] 0) (ν : ℝ) :
    ‖incoherentOpticalTransfer P ν‖ ≤ 1 := by
  refine (VectorFourier.norm_fourierIntegral_le_integral_norm Real.fourierChar volume
    (innerₗ ℝ) (fun x => (incoherentPointSpread P x : ℂ)) ν).trans ?_
  simp_rw [Complex.norm_real, Real.norm_of_nonneg (incoherentPointSpread_nonneg P _)]
  exact (integral_incoherentPointSpread hP₁ hP₂ hP₀).le

theorem incoherentOpticalTransfer_neg (P : ℝ → ℂ) (ν : ℝ) :
    incoherentOpticalTransfer P (-ν) = conj (incoherentOpticalTransfer P ν) := by
  rw [incoherentOpticalTransfer, Real.fourier_real_eq_integral_exp_smul,
    Real.fourier_real_eq_integral_exp_smul]
  let f : ℝ → ℂ := fun v => Complex.exp (↑(-2 * π * v * ν) * Complex.I) •
    (incoherentPointSpread P v : ℂ)
  change _ = conj (∫ v : ℝ, f v)
  calc
    _ = ∫ v : ℝ, conj (f v) := by
      apply integral_congr_ae
      filter_upwards [] with x
      simp only [f, smul_eq_mul, map_mul, map_neg, Complex.conj_ofReal, ← Complex.exp_conj,
        Complex.conj_I, mul_neg, Complex.ofReal_neg, neg_mul, neg_neg]
    _ = _ := integral_conj

theorem pupilAutocorrelation_continuous {P : ℝ → ℂ} (hP₁ : Integrable P) (hP₂ : MemLp P 2) :
    Continuous (pupilAutocorrelation P) := by
  rw [show pupilAutocorrelation P = 𝓕 (fun x => (‖pupilImpulse P x‖ ^ 2 : ℂ)) from
    funext fun ν => (fourier_impulse_intensity_eq_autocorrelation hP₁ hP₂ ν).symm]
  apply VectorFourier.fourierIntegral_continuous (L := innerₗ ℝ) (μ := volume)
    Real.continuous_fourierChar continuous_inner
  have hI : Integrable (fun x : ℝ => ((‖pupilImpulse P x‖ ^ 2 : ℝ) : ℂ)) :=
    (intensity_integrable (pupilImpulse_memLp hP₁ hP₂)).ofReal
  simpa only [Complex.ofReal_pow] using hI

private theorem pupilAutocorrelation_eq_zero_of_band (P : ℝ → ℂ) {B : ℝ}
    (hband : ∀ᵐ ξ : ℝ, ξ ∉ Icc (-B) B → P ξ = 0) {ν : ℝ}
    (hν : 2 * B ≤ |ν|) : pupilAutocorrelation P ν = 0 := by
  have hleft : ∀ᵐ ξ : ℝ, ξ ≠ -B := by simp [ae_iff]
  have hright : ∀ᵐ ξ : ℝ, ξ ≠ B := by simp [ae_iff]
  have hband' : ∀ᵐ ξ : ℝ, ξ ∉ Ioo (-B) B → P ξ = 0 := by
    filter_upwards [hband, hleft, hright] with ξ hb hl hr
    intro h
    apply hb
    intro hi
    exact h ⟨lt_of_le_of_ne hi.1 (Ne.symm hl), lt_of_le_of_ne hi.2 hr⟩
  have hshift := (measurePreserving_add_right (volume : Measure ℝ) ν).quasiMeasurePreserving
  have hz : (fun ξ : ℝ => P (ξ + ν) * conj (P ξ)) =ᵐ[volume] 0 := by
    filter_upwards [hband', hshift.ae hband'] with ξ h h'
    by_cases hξ : ξ ∈ Ioo (-B) B
    · have hξν : ξ + ν ∉ Ioo (-B) B := by
        intro hi
        have hl := hξ.1
        have hr := hξ.2
        have hl' := hi.1
        have hr' := hi.2
        exact (not_lt_of_ge hν) (abs_lt.mpr ⟨by linarith, by linarith⟩)
      simp [h' hξν]
    · simp [h hξ]
  rw [pupilAutocorrelation, integral_congr_ae hz]
  simp

/-- Math Workspace anchor: h-95af6e2c6fdf03ea. The cutoff includes equality at twice the half-width. -/
theorem incoherentOpticalTransfer_eq_zero_of_band {P : ℝ → ℂ} (hP₁ : Integrable P)
    (hP₂ : MemLp P 2) {B : ℝ} (hband : ∀ᵐ ξ : ℝ, ξ ∉ Icc (-B) B → P ξ = 0)
    {ν : ℝ} (hν : 2 * B ≤ |ν|) : incoherentOpticalTransfer P ν = 0 := by
  rw [incoherentOpticalTransfer_eq_autocorrelation hP₁ hP₂,
    pupilAutocorrelation_eq_zero_of_band P hband hν, zero_div]

end MathLibrary.OpticalCoherence
