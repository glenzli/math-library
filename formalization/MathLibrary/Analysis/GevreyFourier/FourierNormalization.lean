import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace MathLibrary.Analysis

open Filter MeasureTheory
open scoped ENat FourierTransform

/-- The Fourier transform with kernel `exp(-i x ξ)`, expressed using Mathlib's
normalization at frequency `ξ / (2π)`. -/
noncomputable def fourierUnscaled (f : ℝ → ℂ) (ξ : ℝ) : ℂ :=
  𝓕 f (ξ / (2 * Real.pi))

/-- The frequency rescaling gives the textbook forward integral. -/
theorem fourier_rescaled_eq_integral (f : ℝ → ℂ) (ξ : ℝ) :
    𝓕 f (ξ / (2 * Real.pi)) = ∫ x : ℝ, Complex.exp (-(x : ℂ) * ξ * Complex.I) * f x := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  apply integral_congr_ae
  filter_upwards [] with x
  have hPhase : -2 * Real.pi * x * (ξ / (2 * Real.pi)) = -x * ξ := by
    field_simp [Real.pi_ne_zero]
  simp only [hPhase, Complex.ofReal_mul, Complex.ofReal_neg, smul_eq_mul]

private theorem fourierInv_integral_rescale (F : ℝ → ℂ) (x : ℝ) :
    𝓕⁻ F x = (1 / (2 * Real.pi) : ℝ) • ∫ ξ : ℝ,
      Complex.exp ((x : ℂ) * (ξ : ℂ) * Complex.I) * F (ξ / (2 * Real.pi)) := by
  let a : ℝ := 2 * Real.pi
  let g : ℝ → ℂ := fun ξ => Complex.exp ((x : ℂ) * (ξ : ℂ) * Complex.I) * F (ξ / a)
  have ha : 0 < a := mul_pos two_pos Real.pi_pos
  calc
    _ = ∫ y : ℝ, g (a * y) := by
      rw [Real.fourierInv_eq_fourier_neg, Real.fourier_real_eq_integral_exp_smul]
      apply integral_congr_ae
      filter_upwards [] with y
      have hPhase : -2 * Real.pi * y * (-x) = x * (a * y) := by
        dsimp [a]
        ring
      have hScale : a * y / a = y := mul_div_cancel_left₀ y ha.ne'
      simp only [g, hPhase, Complex.ofReal_mul, smul_eq_mul, hScale]
    _ = _ := by
      change (∫ y : ℝ, g (a * y)) = (1 / a : ℝ) • ∫ ξ : ℝ, g ξ
      rw [Measure.integral_comp_mul_left, abs_of_pos (inv_pos.mpr ha), one_div]
      rfl

/-- The actual inverse Fourier transform of the normalized transform is the
textbook inverse integral, with its Jacobian factor `1/(2π)`. -/
theorem fourierInv_fourier_eq_textbook_integral (f : ℝ → ℂ) (x : ℝ) :
    𝓕⁻ (𝓕 f) x = (1 / (2 * Real.pi) : ℝ) • ∫ ξ : ℝ,
      Complex.exp ((x : ℂ) * (ξ : ℂ) * Complex.I) * fourierUnscaled f ξ :=
  fourierInv_integral_rescale (𝓕 f) x

private theorem iteratedDeriv_fourierInv_eq_weighted (F : ℝ → ℂ)
    (hMoments : ∀ n : ℕ, Integrable (fun y : ℝ => y ^ n • F y)) (n : ℕ) :
    iteratedDeriv n (𝓕⁻ F) =
      𝓕⁻ (fun y : ℝ => (2 * Real.pi * Complex.I * (y : ℂ)) ^ n • F y) := by
  have hNeg (m : ℕ) : Integrable (fun y : ℝ => y ^ m • F (-y)) := by
    have hReflected : Integrable (fun y : ℝ => (-y) ^ m • F (-y)) :=
      (Measure.measurePreserving_neg (volume : Measure ℝ)).integrable_comp_of_integrable (hMoments m)
    have hUnsign (y : ℝ) : ((-1 : ℝ) ^ m) • ((-y) ^ m • F (-y)) = y ^ m • F (-y) := by
      calc
        _ = (((-1 : ℝ) ^ m) * (-y) ^ m) • F (-y) :=
          smul_smul ((-1 : ℝ) ^ m) ((-y) ^ m) (F (-y))
        _ = _ := by rw [← mul_pow, neg_mul_neg, one_mul]
    have hScaled : Integrable (fun y : ℝ => ((-1 : ℝ) ^ m) • ((-y) ^ m • F (-y))) :=
      Integrable.smul ((-1 : ℝ) ^ m) hReflected
    simpa only [hUnsign] using hScaled
  rw [Real.fourierInv_eq_fourier_comp_neg F,
    Real.iteratedDeriv_fourier (N := ⊤) (fun m _ => hNeg m) le_top,
    Real.fourierInv_eq_fourier_comp_neg
      (fun y : ℝ => (2 * Real.pi * Complex.I * (y : ℂ)) ^ n • F y)]
  congr 1
  funext y
  have hSign : -2 * Real.pi * Complex.I * (y : ℂ) =
      2 * Real.pi * Complex.I * ((-y : ℝ) : ℂ) := by
    push_cast
    ring
  exact congrArg (fun z : ℂ => z ^ n • F (-y)) hSign

/-- When all frequency moments of `F` are integrable, the actual iterated real
derivative of the inverse transform has the textbook kernel and frequency factor. -/
theorem iteratedDeriv_fourierInv_eq_textbook_integral (F : ℝ → ℂ)
    (hMoments : ∀ n : ℕ, Integrable (fun y : ℝ => y ^ n • F y)) (n : ℕ) (x : ℝ) :
    iteratedDeriv n (𝓕⁻ F) x = (1 / (2 * Real.pi) : ℝ) • ∫ ξ : ℝ,
      (Complex.I * (ξ : ℂ)) ^ n * Complex.exp ((x : ℂ) * (ξ : ℂ) * Complex.I) *
        F (ξ / (2 * Real.pi)) := by
  rw [iteratedDeriv_fourierInv_eq_weighted F hMoments n, fourierInv_integral_rescale]
  congr 1
  apply integral_congr_ae
  filter_upwards [] with ξ
  have hFrequency : 2 * Real.pi * Complex.I * ((ξ / (2 * Real.pi) : ℝ) : ℂ) =
      Complex.I * (ξ : ℂ) := by
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
  rw [hFrequency, smul_eq_mul]
  ring

end MathLibrary.Analysis
