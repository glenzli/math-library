import MathLibrary.OpticalCoherence.PhaseImageTransfer
import MathLibrary.OpticalCoherence.RectangularPupil

open MeasureTheory FourierTransform

noncomputable section
namespace MathLibrary.OpticalCoherence

/-- Equal-brightness addition of two translated intensity responses. -/
def equalImageSpread (p : ℝ → ℝ) (d x : ℝ) : ℝ :=
  (p (x - d) + p (x + d)) / 2

/-- Math Workspace anchor: h-c627f4e50d1ad33b. The two actual channels retain unit integral after averaging. -/
theorem equalImageSpread_integral {p : ℝ → ℝ} (hp : Integrable p) (d : ℝ) :
    Integrable (equalImageSpread p d) ∧ ∫ x : ℝ, equalImageSpread p d x = ∫ x : ℝ, p x := by
  have h₁ : Integrable (fun x : ℝ => p (x - d)) := by
    exact (measurePreserving_add_right (volume : Measure ℝ) (-d)).integrable_comp_of_integrable hp
  have h₂ : Integrable (fun x : ℝ => p (x + d)) :=
    (measurePreserving_add_right (volume : Measure ℝ) d).integrable_comp_of_integrable hp
  refine ⟨(h₁.add h₂).div_const 2, ?_⟩
  change (∫ x : ℝ, (p (x - d) + p (x + d)) / 2) = ∫ x : ℝ, p x
  simp only [sub_eq_add_neg, div_eq_mul_inv]
  have hlin := integral_add h₁ h₂
  change (∫ x : ℝ, p (x + -d) + p (x + d)) =
    (∫ x : ℝ, p (x + -d)) + ∫ x : ℝ, p (x + d) at hlin
  calc
    _ = ((∫ x : ℝ, p (x + -d)) + ∫ x : ℝ, p (x + d)) * (2 : ℝ)⁻¹ :=
      (integral_mul_const _ _).trans (congrArg (fun z : ℝ => z * (2 : ℝ)⁻¹) hlin)
    _ = _ := by
      rw [integral_add_right_eq_self p (-d), integral_add_right_eq_self p d]
      ring

private theorem opposite_image_phases (a : ℝ) :
    phase (-a) + phase a = 2 * (Real.cos a : ℂ) := by
  rw [phase, phase, Complex.ofReal_neg, neg_mul, Complex.ofReal_cos, Complex.cos]
  ring

/-- Math Workspace anchor: h-c627f4e50d1ad33b. The combined transfer is the original transfer times a cosine. -/
theorem equalImageSpread_fourier {p : ℝ → ℝ} (hp : Integrable p) (d ν : ℝ) :
    𝓕 (fun x : ℝ => (equalImageSpread p d x : ℂ)) ν =
      (Real.cos (2 * Real.pi * d * ν) : ℂ) * 𝓕 (fun x : ℝ => (p x : ℂ)) ν := by
  let f : ℝ → ℂ := fun x => p (x - d)
  let g : ℝ → ℂ := fun x => p (x + d)
  have hp' : Integrable (fun x : ℝ => (p x : ℂ)) := hp.ofReal
  have hf : Integrable f :=
    (measurePreserving_add_right (volume : Measure ℝ) (-d)).integrable_comp_of_integrable hp'
  have hg : Integrable g :=
    (measurePreserving_add_right (volume : Measure ℝ) d).integrable_comp_of_integrable hp'
  have hfun : (fun x : ℝ => (equalImageSpread p d x : ℂ)) = (1 / 2 : ℂ) • (f + g) := by
    funext x
    simp [equalImageSpread, f, g, div_eq_mul_inv, mul_comm]
  have h₁ : 𝓕 f ν = phase (-(2 * Real.pi * d * ν)) * 𝓕 (fun x : ℝ => (p x : ℂ)) ν := by
    simpa only [show -2 * Real.pi * d * ν = -(2 * Real.pi * d * ν) by ring] using
      fourier_translate_real_image p d ν
  have h₂ : 𝓕 g ν = phase (2 * Real.pi * d * ν) * 𝓕 (fun x : ℝ => (p x : ℂ)) ν := by
    simpa only [sub_neg_eq_add, show -2 * Real.pi * -d * ν = 2 * Real.pi * d * ν by ring] using
      fourier_translate_real_image p (-d) ν
  rw [hfun]
  have hsum : 𝓕 ((1 / 2 : ℂ) • (f + g)) ν = (1 / 2 : ℂ) * (𝓕 f ν + 𝓕 g ν) :=
    calc
      _ = (1 / 2 : ℂ) * 𝓕 (f + g) ν :=
        congrFun (VectorFourier.fourierIntegral_const_smul Real.fourierChar volume (innerₗ ℝ) (f + g) _) ν
      _ = _ := by
        have h := congrFun (VectorFourier.fourierIntegral_add (L := innerₗ ℝ)
          Real.continuous_fourierChar continuous_inner hf hg) ν
        exact congrArg (fun z : ℂ => (1 / 2 : ℂ) * z) h
  rw [hsum, h₁, h₂, ← add_mul, opposite_image_phases]
  ring

/-- Math Workspace anchor: h-c627f4e50d1ad33b. At ν = B the two half-contrast channels cancel. -/
theorem rectangularPupil_mixed_image_cancel {B : ℝ} (hB : 0 < B) :
    let p := incoherentPointSpread (rectangularPupil B)
    let d := 1 / (4 * B)
    (∫ x : ℝ, equalImageSpread p d x) = 1 ∧
      𝓕 (fun x : ℝ => (p (x - d) : ℂ)) B = -Complex.I / 2 ∧
      𝓕 (fun x : ℝ => (p (x + d) : ℂ)) B = Complex.I / 2 ∧
      𝓕 (fun x : ℝ => (equalImageSpread p d x : ℂ)) B = 0 := by
  let p := incoherentPointSpread (rectangularPupil B)
  let d : ℝ := 1 / (4 * B)
  change (∫ x : ℝ, equalImageSpread p d x) = 1 ∧
      𝓕 (fun x : ℝ => (p (x - d) : ℂ)) B = -Complex.I / 2 ∧
      𝓕 (fun x : ℝ => (p (x + d) : ℂ)) B = Complex.I / 2 ∧
      𝓕 (fun x : ℝ => (equalImageSpread p d x : ℂ)) B = 0
  have hB₁ := rectangularPupil_integrable B
  have hB₂ := rectangularPupil_memLp B
  have hB₀ : ¬ rectangularPupil B =ᵐ[volume] 0 := by
    intro hz
    have he := (intensity_eq_zero_iff hB₂).mpr hz
    rw [rectangularPupil_energy hB] at he
    linarith
  have hp : Integrable p := incoherentPointSpread_integrable hB₁ hB₂
  have hhalf : 𝓕 (fun x : ℝ => (p x : ℂ)) B = (1 / 2 : ℂ) := by
    change incoherentOpticalTransfer (rectangularPupil B) B = _
    rw [rectangularPupil_opticalTransfer hB, abs_of_pos hB,
      show 1 - B / (2 * B) = 1 / 2 by field_simp; norm_num]
    norm_num
  have hangle : 2 * Real.pi * d * B = Real.pi / 2 := by
    dsimp [d]
    field_simp
    ring
  have hplus : phase (Real.pi / 2) = Complex.I := by
    simpa only [phase, Complex.ofReal_div, Complex.ofReal_ofNat] using Complex.exp_pi_div_two_mul_I
  have hminus : phase (-(Real.pi / 2)) = -Complex.I := by
    have hm : phase (-(Real.pi / 2)) = (phase (Real.pi / 2))⁻¹ := by
      rw [phase, phase, Complex.ofReal_neg, neg_mul, Complex.exp_neg]
    rw [hm, hplus, Complex.inv_I]
  refine ⟨(equalImageSpread_integral hp d).2.trans
    (integral_incoherentPointSpread hB₁ hB₂ hB₀), ?_, ?_, ?_⟩
  · rw [fourier_translate_real_image, show -2 * Real.pi * d * B = -(Real.pi / 2) by linarith,
      hminus, hhalf]
    ring
  · have he := fourier_translate_real_image p (-d) B
    simp only [sub_neg_eq_add, show -2 * Real.pi * -d * B = Real.pi / 2 by linarith] at he
    rw [hplus, hhalf] at he
    exact he.trans (by ring)
  · rw [equalImageSpread_fourier hp, hangle, Real.cos_pi_div_two, Complex.ofReal_zero, zero_mul]

end MathLibrary.OpticalCoherence
