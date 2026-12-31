import MathLibrary.OpticalCoherence.PupilAutocorrelation

open MeasureTheory FourierTransform
open scoped RealInnerProductSpace

noncomputable section
namespace MathLibrary.OpticalCoherence

private theorem aperture_phase_add (a b : ℝ) : phase (a + b) = phase a * phase b := by
  rw [phase, phase, phase, Complex.ofReal_add, add_mul, Complex.exp_add]

private theorem aperture_phase_re (a : ℝ) : (phase a).re = Real.cos a :=
  Complex.exp_ofReal_mul_I_re a

/-- The pupil with the linear phase ramp for an image displacement `x₀`. -/
def pupilPhaseRamp (P : ℝ → ℂ) (x₀ ξ : ℝ) : ℂ :=
  phase (-2 * Real.pi * x₀ * ξ) * P ξ

theorem pupilPhaseRamp_norm (P : ℝ → ℂ) (x₀ ξ : ℝ) : ‖pupilPhaseRamp P x₀ ξ‖ = ‖P ξ‖ := by
  simp [pupilPhaseRamp, norm_phase]

/-- Math Workspace anchor: h-b20e4e7b29be52a7. The linear pupil phase shifts the actual impulse response. -/
theorem pupilPhaseRamp_impulse (P : ℝ → ℂ) (x₀ x : ℝ) :
    pupilImpulse (pupilPhaseRamp P x₀) x = pupilImpulse P (x - x₀) := by
  simp only [pupilImpulse_eq_integral, pupilPhaseRamp]
  congr with ξ
  calc
    _ = P ξ * (phase (-2 * Real.pi * x₀ * ξ) * phase (2 * Real.pi * ξ * x)) := by ring
    _ = _ := by
      rw [← aperture_phase_add]
      congr 2
      ring

private theorem pupilPhaseRamp_energy (P : ℝ → ℂ) (x₀ : ℝ) :
    intensity volume (pupilImpulse (pupilPhaseRamp P x₀)) = intensity volume (pupilImpulse P) := by
  simp only [intensity, pupilPhaseRamp_impulse, sub_eq_add_neg]
  exact integral_add_right_eq_self (fun x : ℝ => ‖pupilImpulse P x‖ ^ 2) (-x₀)

theorem pupilPhaseRamp_pointSpread (P : ℝ → ℂ) (x₀ x : ℝ) :
    incoherentPointSpread (pupilPhaseRamp P x₀) x = incoherentPointSpread P (x - x₀) := by
  simp only [incoherentPointSpread, pupilPhaseRamp_impulse, pupilPhaseRamp_energy]

theorem fourier_translate_real_image (p : ℝ → ℝ) (x₀ ν : ℝ) :
    𝓕 (fun x : ℝ => (p (x - x₀) : ℂ)) ν =
      phase (-2 * Real.pi * x₀ * ν) * 𝓕 (fun x : ℝ => (p x : ℂ)) ν := by
  have h := congrFun (VectorFourier.fourierIntegral_comp_add_right Real.fourierChar
    (volume : Measure ℝ) (innerₗ ℝ) (fun x : ℝ => (p x : ℂ)) (-x₀)) ν
  calc
    _ = Real.fourierChar ((innerₗ ℝ) (-x₀) ν) • 𝓕 (fun x : ℝ => (p x : ℂ)) ν := by
      simpa only [sub_eq_add_neg] using h
    _ = _ := by
      have hinner : (innerₗ ℝ) (-x₀) ν = -x₀ * ν := by
        change ν * -x₀ = -x₀ * ν
        exact mul_comm ν (-x₀)
      have ht : 2 * Real.pi * (-x₀ * ν) = -2 * Real.pi * x₀ * ν := by ring
      rw [Circle.smul_def, smul_eq_mul, hinner, Real.fourierChar_apply, ht, phase]

theorem pupilPhaseRamp_opticalTransfer (P : ℝ → ℂ) (x₀ ν : ℝ) :
    incoherentOpticalTransfer (pupilPhaseRamp P x₀) ν =
      phase (-2 * Real.pi * x₀ * ν) * incoherentOpticalTransfer P ν := by
  simp only [incoherentOpticalTransfer, pupilPhaseRamp_pointSpread]
  exact fourier_translate_real_image (incoherentPointSpread P) x₀ ν

theorem pupilPhaseRamp_opticalTransfer_norm (P : ℝ → ℂ) (x₀ ν : ℝ) :
    ‖incoherentOpticalTransfer (pupilPhaseRamp P x₀) ν‖ = ‖incoherentOpticalTransfer P ν‖ := by
  simp [pupilPhaseRamp_opticalTransfer, norm_phase]

/-- Math Workspace anchor: h-b20e4e7b29be52a7. The remaining sinusoidal component is translated as a whole. -/
theorem pupilPhaseRamp_stripe (P : ℝ → ℂ) (x₀ ν θ x : ℝ) :
    (incoherentOpticalTransfer (pupilPhaseRamp P x₀) ν *
      phase (2 * Real.pi * ν * x + θ)).re =
    (incoherentOpticalTransfer P ν * phase (2 * Real.pi * ν * (x - x₀) + θ)).re := by
  rw [pupilPhaseRamp_opticalTransfer]
  apply congrArg Complex.re
  calc
    _ = incoherentOpticalTransfer P ν *
        (phase (-2 * Real.pi * x₀ * ν) * phase (2 * Real.pi * ν * x + θ)) := by ring
    _ = _ := by
      rw [← aperture_phase_add]
      congr 2
      ring

/-- Spatial brightness of a sinusoidal object with mean `g₀` and contrast `m`. -/
def imageStripe (g₀ m ν φ x : ℝ) : ℝ :=
  g₀ * (1 + m * Real.cos (2 * Real.pi * ν * x + φ))

/-- Math Workspace anchor: h-847915a3430c521b. Equation (5.5) for any unit-integral response. -/
theorem imageStripe_convolution {p : ℝ → ℝ} (hp : Integrable p) (hp₁ : ∫ s : ℝ, p s = 1)
    (g₀ m ν φ x : ℝ) :
    Integrable (fun s : ℝ => p s * imageStripe g₀ m ν φ (x - s)) ∧
      (∫ s : ℝ, p s * imageStripe g₀ m ν φ (x - s)) =
        g₀ * (1 + m * ((𝓕 (fun s : ℝ => (p s : ℂ))) ν *
          phase (2 * Real.pi * ν * x + φ)).re) := by
  let c := phase (2 * Real.pi * ν * x + φ)
  let G : ℝ → ℂ := fun s => (p s : ℂ) * phase (-2 * Real.pi * s * ν)
  have hg : Integrable G := by
    have hφ : Continuous (fun s : ℝ => phase (-2 * Real.pi * s * ν)) := by unfold phase; fun_prop
    have hp' : Integrable (fun s : ℝ => (p s : ℂ)) := hp.ofReal
    refine hp.norm.mono' (hp'.aestronglyMeasurable.mul hφ.aestronglyMeasurable) ?_
    filter_upwards [] with s
    simp [G, norm_phase, Complex.norm_real]
  have hcos (s : ℝ) : p s * Real.cos (2 * Real.pi * ν * (x - s) + φ) = (c * G s).re := by
    have he : phase (2 * Real.pi * ν * (x - s) + φ) =
        c * phase (-2 * Real.pi * s * ν) := by
      dsimp only [c]
      rw [← aperture_phase_add]
      congr 1
      ring
    calc
      _ = ((p s : ℂ) * phase (2 * Real.pi * ν * (x - s) + φ)).re := by
        simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, aperture_phase_re]
      _ = _ := by
        rw [he]
        apply congrArg Complex.re
        dsimp only [G]
        ring
  have hq : Integrable (fun s : ℝ => p s * Real.cos (2 * Real.pi * ν * (x - s) + φ)) := by
    refine (Complex.reCLM.integrable_comp (hg.const_mul c)).congr ?_
    filter_upwards [] with s using (hcos s).symm
  have hG : 𝓕 (fun s : ℝ => (p s : ℂ)) ν = ∫ s : ℝ, G s := by
    rw [Real.fourier_real_eq_integral_exp_smul]
    congr with s
    exact mul_comm _ _
  have hqval : (∫ s : ℝ, p s * Real.cos (2 * Real.pi * ν * (x - s) + φ)) =
      ((𝓕 (fun s : ℝ => (p s : ℂ))) ν * c).re := by
    calc
      _ = ∫ s : ℝ, Complex.reCLM (c * G s) := integral_congr_ae (Filter.Eventually.of_forall hcos)
      _ = (∫ s : ℝ, c * G s).re := Complex.reCLM.integral_comp_comm (hg.const_mul c)
      _ = _ := by
        rw [hG]
        exact congrArg Complex.re ((integral_const_mul c G).trans (mul_comm _ _))
  let q : ℝ → ℝ := fun s => p s * Real.cos (2 * Real.pi * ν * (x - s) + φ)
  have hfun : (fun s : ℝ => p s * imageStripe g₀ m ν φ (x - s)) =
      fun s => g₀ * (p s + m * q s) := by
    funext s
    dsimp only [imageStripe, q]
    ring
  rw [hfun]
  exact ⟨(hp.add (hq.const_mul m)).const_mul g₀, by
    rw [integral_const_mul g₀ (fun s => p s + m * q s), integral_add hp (hq.const_mul m),
      integral_const_mul m q, hp₁, hqval]⟩

/-- Math Workspace anchor: h-847915a3430c521b. Modulation and phase of the output stripe. -/
theorem imageStripe_transfer_contrast (T : ℂ) (g₀ m ψ : ℝ) :
    g₀ * (1 + m * (T * phase ψ).re) =
      g₀ * (1 + (m * ‖T‖) * Real.cos (ψ + Complex.arg T)) := by
  have hpolar : (‖T‖ : ℂ) * phase (Complex.arg T) = T := Complex.norm_mul_exp_arg_mul_I T
  have hexp : T * phase ψ = (‖T‖ : ℂ) * phase (ψ + Complex.arg T) := by
    calc
      _ = ((‖T‖ : ℂ) * phase (Complex.arg T)) * phase ψ :=
        congrArg (fun z : ℂ => z * phase ψ) hpolar.symm
      _ = (‖T‖ : ℂ) * (phase ψ * phase (Complex.arg T)) := by ring
      _ = _ := by rw [← aperture_phase_add]
  rw [hexp]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    aperture_phase_re, mul_assoc]

end MathLibrary.OpticalCoherence
