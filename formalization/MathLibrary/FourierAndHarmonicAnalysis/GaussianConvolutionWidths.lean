import MathLibrary.FourierAndHarmonicAnalysis.GaussianShiftScaleModulation
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Gaussian convolution by completing the square -/

open MeasureTheory
open scoped Convolution FourierTransform

namespace MathLibrary.FourierAndHarmonicAnalysis

noncomputable section

/-- The source's real Gaussian kernel at width `s`. -/
def normalizedGaussian (s x : ℝ) : ℝ := s⁻¹ * Real.exp (-Real.pi * (x / s) ^ 2)

private theorem normalizedGaussian_integrable {s : ℝ} (hs : 0 < s) :
    Integrable (normalizedGaussian s) :=
  ((integrable_exp_neg_mul_sq Real.pi_pos).comp_div hs.ne').const_mul s⁻¹

private theorem complete_gaussian_square {s t σ : ℝ} (hs : s ≠ 0) (ht : t ≠ 0)
    (hσ : σ ≠ 0) (hwidth : σ ^ 2 = s ^ 2 + t ^ 2) (x y : ℝ) :
    ((x - y) / s) ^ 2 + (y / t) ^ 2 =
      ((y - t ^ 2 / σ ^ 2 * x) / (s * t / σ)) ^ 2 + (x / σ) ^ 2 := by
  have htotal : s ^ 2 + t ^ 2 ≠ 0 := hwidth ▸ pow_ne_zero 2 hσ
  have hdiv : ((y - t ^ 2 / σ ^ 2 * x) / (s * t / σ)) ^ 2 =
      (y - t ^ 2 / (s ^ 2 + t ^ 2) * x) ^ 2 * (s ^ 2 + t ^ 2) / (s * t) ^ 2 := by
    rw [div_div_eq_mul_div, div_pow, mul_pow, hwidth]
  rw [hdiv, div_pow x σ, hwidth]
  field_simp [hs, ht, htotal]
  ring

/-- Math Workspace anchor: h-5d9608502dda03d8

Exercise 6.4. The source's convolution is absolutely convergent at every `x`
and has the square-root-sum width. The proof uses the real Gaussian integral. -/
theorem normalized_gaussian_convolution {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (x : ℝ) :
    Integrable (fun y : ℝ => normalizedGaussian s (x - y) * normalizedGaussian t y) ∧
      (∫ y : ℝ, normalizedGaussian s (x - y) * normalizedGaussian t y) =
        normalizedGaussian (Real.sqrt (s ^ 2 + t ^ 2)) x := by
  let σ := Real.sqrt (s ^ 2 + t ^ 2)
  have hsum : 0 < s ^ 2 + t ^ 2 := by positivity
  have hσ : 0 < σ := Real.sqrt_pos.2 hsum
  have hwidth : σ ^ 2 = s ^ 2 + t ^ 2 := Real.sq_sqrt hsum.le
  let center := t ^ 2 / σ ^ 2 * x
  let scale := s * t / σ
  have hscale : 0 < scale := div_pos (mul_pos hs ht) hσ
  let base (u : ℝ) := Real.exp (-Real.pi * u ^ 2)
  let shiftedProfile (y : ℝ) := base (y / scale)
  let c := s⁻¹ * t⁻¹ * Real.exp (-Real.pi * (x / σ) ^ 2)
  have hproduct (y : ℝ) :
      normalizedGaussian s (x - y) * normalizedGaussian t y = c * shiftedProfile (y - center) := by
    have hsquare : ((x - y) / s) ^ 2 + (y / t) ^ 2 =
        ((y - center) / scale) ^ 2 + (x / σ) ^ 2 :=
      complete_gaussian_square hs.ne' ht.ne' hσ.ne' hwidth x y
    have hexponents :
        -Real.pi * ((x - y) / s) ^ 2 + -Real.pi * (y / t) ^ 2 =
          -Real.pi * ((y - center) / scale) ^ 2 + -Real.pi * (x / σ) ^ 2 := by
      simp only [← mul_add, hsquare]
    have hexp : Real.exp (-Real.pi * ((x - y) / s) ^ 2) * Real.exp (-Real.pi * (y / t) ^ 2) =
        Real.exp (-Real.pi * ((y - center) / scale) ^ 2) * Real.exp (-Real.pi * (x / σ) ^ 2) := by
      rw [← Real.exp_add, ← Real.exp_add, hexponents]
    change (s⁻¹ * Real.exp (-Real.pi * ((x - y) / s) ^ 2)) *
        (t⁻¹ * Real.exp (-Real.pi * (y / t) ^ 2)) =
      (s⁻¹ * t⁻¹ * Real.exp (-Real.pi * (x / σ) ^ 2)) *
        Real.exp (-Real.pi * ((y - center) / scale) ^ 2)
    calc
      _ = (s⁻¹ * t⁻¹) *
          (Real.exp (-Real.pi * ((x - y) / s) ^ 2) * Real.exp (-Real.pi * (y / t) ^ 2)) := by ring
      _ = _ := by rw [hexp]; ring
  have hbase : Integrable base := integrable_exp_neg_mul_sq Real.pi_pos
  have hprofile : Integrable shiftedProfile := hbase.comp_div hscale.ne'
  have hshift : Integrable (fun y : ℝ => shiftedProfile (y - center)) := by
    simpa only [sub_eq_add_neg] using hprofile.comp_add_right (-center)
  have hmass : (∫ u : ℝ, base u) = 1 := by
    simpa only [base, div_self Real.pi_ne_zero, Real.sqrt_one] using integral_gaussian Real.pi
  have hprofileIntegral : (∫ y : ℝ, shiftedProfile (y - center)) = scale := by
    calc
      _ = ∫ y : ℝ, shiftedProfile y := by
        simpa only [sub_eq_add_neg] using integral_add_right_eq_self (μ := volume) shiftedProfile (-center)
      _ = |scale| • (∫ u : ℝ, base u) := MeasureTheory.Measure.integral_comp_div base scale
      _ = _ := by rw [abs_of_pos hscale, hmass, smul_eq_mul, mul_one]
  have hfactor : s⁻¹ * t⁻¹ * scale = σ⁻¹ := by
    dsimp only [scale]
    field_simp [hs.ne', ht.ne', hσ.ne']
  refine ⟨(hshift.const_mul c).congr (Filter.Eventually.of_forall fun y => (hproduct y).symm), ?_⟩
  calc
    _ = ∫ y : ℝ, c * shiftedProfile (y - center) :=
      integral_congr_ae (Filter.Eventually.of_forall hproduct)
    _ = c * scale := by rw [integral_const_mul, hprofileIntegral]
    _ = (s⁻¹ * t⁻¹ * scale) * Real.exp (-Real.pi * (x / σ) ^ 2) := by
      dsimp only [c]
      ring
    _ = _ := by
      change (s⁻¹ * t⁻¹ * scale) * Real.exp (-Real.pi * (x / σ) ^ 2) =
        σ⁻¹ * Real.exp (-Real.pi * (x / σ) ^ 2)
      rw [hfactor]

/-- Scaling the unit Gaussian gives the Fourier transform of the normalized kernel. -/
theorem fourier_normalized_gaussian_kernel {s : ℝ} (hs : 0 < s) (ξ : ℝ) :
    𝓕 (fun x : ℝ => (normalizedGaussian s x : ℂ)) ξ =
      Complex.exp (-(Real.pi : ℂ) * (s : ℂ) ^ 2 * (ξ : ℂ) ^ 2) := by
  let g (x : ℝ) := Complex.exp (-(Real.pi : ℂ) * (↑(x / s) : ℂ) ^ 2)
  have hg : 𝓕 g ξ = (s : ℂ) * Complex.exp (-(Real.pi : ℂ) * (s : ℂ) ^ 2 * (ξ : ℂ) ^ 2) := by
    simpa only [g, mul_zero, zero_mul, sub_zero, Complex.ofReal_zero, Complex.exp_zero, one_mul, mul_one]
      using fourier_modulated_shifted_scaled_gaussian hs 0 0 ξ
  calc
    _ = (s : ℂ)⁻¹ * 𝓕 g ξ := by
      rw [Real.fourier_real_eq_integral_exp_smul, Real.fourier_real_eq_integral_exp_smul]
      let integrand (x : ℝ) := Complex.exp ((↑(-2 * Real.pi * x * ξ) : ℂ) * Complex.I) • g x
      calc
        _ = ∫ x : ℝ, (s : ℂ)⁻¹ * integrand x := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
          simp only [normalizedGaussian, integrand, g, Complex.ofReal_mul, Complex.ofReal_inv,
            Complex.ofReal_exp, Complex.ofReal_pow, Complex.ofReal_neg, smul_eq_mul]
          ring
        _ = _ := integral_const_mul (s : ℂ)⁻¹ integrand
    _ = _ := by rw [hg, ← mul_assoc, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hs.ne'), one_mul]

/-- The Fourier transforms of both expressions in Exercise 6.4 agree. -/
theorem fourier_gaussian_convolution_comparison {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (ξ : ℝ) :
    (𝓕 (fun x : ℝ => (↑(∫ y : ℝ, normalizedGaussian s (x - y) * normalizedGaussian t y) : ℂ)) ξ =
      Complex.exp (-(Real.pi : ℂ) * (s : ℂ) ^ 2 * (ξ : ℂ) ^ 2) *
        Complex.exp (-(Real.pi : ℂ) * (t : ℂ) ^ 2 * (ξ : ℂ) ^ 2)) ∧
    (𝓕 (fun x : ℝ => (normalizedGaussian (Real.sqrt (s ^ 2 + t ^ 2)) x : ℂ)) ξ =
      Complex.exp (-(Real.pi : ℂ) * (↑(Real.sqrt (s ^ 2 + t ^ 2)) : ℂ) ^ 2 * (ξ : ℂ) ^ 2)) ∧
    (Complex.exp (-(Real.pi : ℂ) * (s : ℂ) ^ 2 * (ξ : ℂ) ^ 2) *
        Complex.exp (-(Real.pi : ℂ) * (t : ℂ) ^ 2 * (ξ : ℂ) ^ 2) =
      Complex.exp (-(Real.pi : ℂ) * (↑(Real.sqrt (s ^ 2 + t ^ 2)) : ℂ) ^ 2 * (ξ : ℂ) ^ 2)) := by
  let f (x : ℝ) := (normalizedGaussian s x : ℂ)
  let g (x : ℝ) := (normalizedGaussian t x : ℂ)
  have hf : Integrable f := (normalizedGaussian_integrable hs).ofReal
  have hg : Integrable g := (normalizedGaussian_integrable ht).ofReal
  have hfc : Continuous f := by
    dsimp only [f, normalizedGaussian]
    fun_prop
  have hgc : Continuous g := by
    dsimp only [g, normalizedGaussian]
    fun_prop
  have hconvolution :
      (fun x : ℝ => (↑(∫ y : ℝ, normalizedGaussian s (x - y) * normalizedGaussian t y) : ℂ)) =
        g ⋆[ContinuousLinearMap.mul ℂ ℂ] f := by
    funext x
    change (↑(∫ y : ℝ, normalizedGaussian s (x - y) * normalizedGaussian t y) : ℂ) =
      (g ⋆[ContinuousLinearMap.mul ℂ ℂ] f) x
    rw [convolution_mul, ← integral_complex_ofReal]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    simp only [f, g, Complex.ofReal_mul, mul_comm]
  have hσ : 0 < Real.sqrt (s ^ 2 + t ^ 2) := Real.sqrt_pos.2 (by positivity)
  have hw : (↑(Real.sqrt (s ^ 2 + t ^ 2)) : ℂ) ^ 2 = (s : ℂ) ^ 2 + (t : ℂ) ^ 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by positivity), Complex.ofReal_add,
      Complex.ofReal_pow, Complex.ofReal_pow]
  refine ⟨?_, fourier_normalized_gaussian_kernel hσ ξ, ?_⟩
  · rw [hconvolution, Real.fourier_mul_convolution_eq hg hf hgc hfc ξ]
    change 𝓕 (fun x : ℝ => (normalizedGaussian t x : ℂ)) ξ *
      𝓕 (fun x : ℝ => (normalizedGaussian s x : ℂ)) ξ = _
    rw [fourier_normalized_gaussian_kernel ht, fourier_normalized_gaussian_kernel hs, mul_comm]
  · rw [← Complex.exp_add, hw]
    congr 1
    ring

end
end MathLibrary.FourierAndHarmonicAnalysis
