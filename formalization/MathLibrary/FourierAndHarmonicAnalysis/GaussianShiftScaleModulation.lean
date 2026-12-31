import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-! # Fourier transform of a translated, dilated and modulated Gaussian -/

open MeasureTheory
open scoped FourierTransform

namespace MathLibrary.FourierAndHarmonicAnalysis

noncomputable section

private def standardGaussian (x : ℝ) : ℂ :=
  Complex.exp (-(Real.pi : ℂ) * (x : ℂ) ^ 2)

private theorem fourier_standardGaussian (ξ : ℝ) :
    𝓕 standardGaussian ξ = standardGaussian ξ := by
  have h := congrFun (fourier_gaussian_pi (b := (1 : ℂ)) (by simp)) ξ
  simpa only [standardGaussian, mul_one, Complex.one_cpow, div_one, one_mul] using h

private theorem fourier_as_scalar_integral (f : ℝ → ℂ) (ξ : ℝ) :
    𝓕 f ξ = Fourier.fourierIntegral Real.fourierChar volume f ξ :=
  (Real.fourier_real_eq f ξ).trans (Fourier.fourierIntegral_def Real.fourierChar volume f ξ).symm

private theorem fourier_translate_arg (f : ℝ → ℂ) (a ξ : ℝ) :
    𝓕 (fun x : ℝ => f (x - a)) ξ =
      Complex.exp ((↑(-2 * Real.pi * a * ξ) : ℂ) * Complex.I) * 𝓕 f ξ := by
  have shifted := congrFun (Fourier.fourierIntegral_comp_add_right Real.fourierChar volume f (-a)) ξ
  change Fourier.fourierIntegral Real.fourierChar volume (f ∘ fun x : ℝ => x + -a) ξ =
    Real.fourierChar ((-a) * ξ) • Fourier.fourierIntegral Real.fourierChar volume f ξ at shifted
  have phase : 2 * Real.pi * ((-a) * ξ) = -2 * Real.pi * a * ξ := by ring
  simpa only [Function.comp_def, sub_eq_add_neg, ← fourier_as_scalar_integral, Circle.smul_def,
    Real.fourierChar_apply, phase, smul_eq_mul] using shifted

private theorem fourier_dilate_arg (f : ℝ → ℂ) {s : ℝ} (hs : 0 < s) (ξ : ℝ) :
    𝓕 (fun x : ℝ => f (x / s)) ξ = (s : ℂ) * 𝓕 f (s * ξ) := by
  rw [Real.fourier_real_eq_integral_exp_smul, Real.fourier_real_eq_integral_exp_smul]
  let integrand (y : ℝ) : ℂ :=
    Complex.exp ((↑(-2 * Real.pi * y * (s * ξ)) : ℂ) * Complex.I) • f y
  have hphase (x : ℝ) : -2 * Real.pi * (x / s) * (s * ξ) = -2 * Real.pi * x * ξ := by
    calc
      _ = -2 * Real.pi * ((x / s) * s) * ξ := by ring
      _ = _ := by rw [div_mul_cancel₀ x hs.ne']
  have hchange (x : ℝ) :
      Complex.exp ((↑(-2 * Real.pi * x * ξ) : ℂ) * Complex.I) • f (x / s) =
        integrand (x / s) := by
    simp only [integrand, hphase]
  calc
    _ = ∫ x : ℝ, integrand (x / s) := integral_congr_ae (Filter.Eventually.of_forall hchange)
    _ = |s| • ∫ y : ℝ, integrand y := MeasureTheory.Measure.integral_comp_div integrand s
    _ = _ := by rw [abs_of_pos hs, Complex.real_smul]

private theorem fourier_modulate_arg (f : ℝ → ℂ) (b ξ : ℝ) :
    𝓕 (fun x : ℝ => Complex.exp ((↑(2 * Real.pi * b * x) : ℂ) * Complex.I) * f x) ξ =
      𝓕 f (ξ - b) := by
  rw [Real.fourier_real_eq_integral_exp_smul, Real.fourier_real_eq_integral_exp_smul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  change Complex.exp ((↑(-2 * Real.pi * x * ξ) : ℂ) * Complex.I) •
      (Complex.exp ((↑(2 * Real.pi * b * x) : ℂ) * Complex.I) * f x) =
    Complex.exp ((↑(-2 * Real.pi * x * (ξ - b)) : ℂ) * Complex.I) • f x
  have phase :
      (↑(-2 * Real.pi * x * ξ) : ℂ) * Complex.I + (↑(2 * Real.pi * b * x) : ℂ) * Complex.I =
        (↑(-2 * Real.pi * x * (ξ - b)) : ℂ) * Complex.I := by
    have phaseReal : -2 * Real.pi * x * ξ + 2 * Real.pi * b * x =
        -2 * Real.pi * x * (ξ - b) := by ring
    rw [← add_mul, ← Complex.ofReal_add, phaseReal]
  rw [smul_eq_mul, smul_eq_mul, ← mul_assoc, ← Complex.exp_add, phase]

/-- The input of Exercise 6.3 belongs to `L¹` for each positive scale. -/
theorem integrable_modulated_shifted_scaled_gaussian {s : ℝ} (hs : 0 < s) (a b : ℝ) :
    Integrable (fun x : ℝ =>
      Complex.exp ((↑(2 * Real.pi * b * x) : ℂ) * Complex.I) *
        Complex.exp (-(Real.pi : ℂ) * (↑((x - a) / s) : ℂ) ^ 2)) := by
  have hbase : Integrable standardGaussian :=
    integrable_cexp_neg_mul_sq (b := (Real.pi : ℂ)) (by simpa only [Complex.ofReal_re] using Real.pi_pos)
  have hscale := hbase.comp_div hs.ne'
  have hshift : Integrable (fun x : ℝ => standardGaussian ((x - a) / s)) := by
    simpa only [sub_eq_add_neg] using hscale.comp_add_right (-a)
  have hcont : Continuous (fun x : ℝ =>
      Complex.exp ((↑(2 * Real.pi * b * x) : ℂ) * Complex.I) *
        Complex.exp (-(Real.pi : ℂ) * (↑((x - a) / s) : ℂ) ^ 2)) := by
    fun_prop
  refine hshift.norm.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
  simp only [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, standardGaussian, le_refl]

/-- Math Workspace anchor: h-c1189eb3055a17cf

Exercise 6.3. The modulation shifts the frequency argument of the entire
translated Gaussian transform, including its phase factor. -/
theorem fourier_modulated_shifted_scaled_gaussian {s : ℝ} (hs : 0 < s) (a b ξ : ℝ) :
    𝓕 (fun x : ℝ => Complex.exp ((↑(2 * Real.pi * b * x) : ℂ) * Complex.I) *
        Complex.exp (-(Real.pi : ℂ) * (↑((x - a) / s) : ℂ) ^ 2)) ξ =
      (s : ℂ) * Complex.exp ((↑(-2 * Real.pi * a * (ξ - b)) : ℂ) * Complex.I) *
        Complex.exp (-(Real.pi : ℂ) * (s : ℂ) ^ 2 * (↑(ξ - b) : ℂ) ^ 2) := by
  let g (x : ℝ) : ℂ := standardGaussian (x / s)
  change 𝓕 (fun x : ℝ => Complex.exp ((↑(2 * Real.pi * b * x) : ℂ) * Complex.I) * g (x - a)) ξ = _
  have hg : 𝓕 g (ξ - b) = (s : ℂ) * standardGaussian (s * (ξ - b)) :=
    (fourier_dilate_arg standardGaussian hs (ξ - b)).trans (by rw [fourier_standardGaussian])
  rw [fourier_modulate_arg (fun x => g (x - a)) b ξ, fourier_translate_arg g a (ξ - b), hg]
  unfold standardGaussian
  rw [Complex.ofReal_mul s (ξ - b), mul_pow]
  ring

end
end MathLibrary.FourierAndHarmonicAnalysis
