import MathLibrary.OpticalCoherence.PupilAutocorrelation
import MathLibrary.OpticalCoherence.UniformLineSpatialCoherence

open MeasureTheory Set Real
open scoped ComplexConjugate

noncomputable section
namespace MathLibrary.OpticalCoherence

/-- The unit rectangular pupil of half-width `B`. -/
def rectangularPupil (B : ℝ) : ℝ → ℂ := (Icc (-B) B).indicator (fun _ => 1)

theorem rectangularPupil_integrable (B : ℝ) : Integrable (rectangularPupil B) := by
  apply memLp_one_iff_integrable.mp
  exact memLp_indicator_const 1 measurableSet_Icc 1 (Or.inr (by simp [volume_Icc]))

theorem rectangularPupil_memLp (B : ℝ) : MemLp (rectangularPupil B) 2 :=
  memLp_indicator_const 2 measurableSet_Icc 1 (Or.inr (by simp [volume_Icc]))

private theorem rectangularPupil_integrand (B x ξ : ℝ) :
    rectangularPupil B ξ * phase (2 * π * ξ * x) =
      (Icc (-B) B).indicator (fun t => phase ((2 * π * x) * t)) ξ := by
  by_cases hξ : ξ ∈ Icc (-B) B
  · simp only [rectangularPupil, indicator_of_mem hξ, one_mul]
    congr 1
    ring
  · simp [rectangularPupil, hξ]

/-- Math Workspace anchor: h-a31bc7de0ac98a3b. The exact inverse transform of the rectangular pupil. -/
theorem rectangularPupil_impulse {B : ℝ} (hB : 0 < B) (x : ℝ) :
    pupilImpulse (rectangularPupil B) x = ((2 * B : ℝ) : ℂ) * (Real.sinc (π * (2 * B * x)) : ℂ) := by
  have hW : 0 < 2 * B := mul_pos two_pos hB
  have hchar : charFun (uniformLineSource 0 (2 * B)) (2 * π * x) =
      ∫ ξ, phase ((2 * π * x) * ξ) ∂uniformLineSource 0 (2 * B) := by
    simp only [charFun_apply_real, phase, Complex.ofReal_mul]
  have hsinc := uniformLineSource_charFun 0 (2 * π * x) hW
  rw [hchar, uniformLineSource_integral _ _ hW] at hsinc
  have hs : (2 * B)⁻¹ • (∫ ξ in (-B)..B, phase ((2 * π * x) * ξ)) =
      (Real.sinc (π * (2 * B * x)) : ℂ) := by
    simpa only [zero_sub, zero_add, mul_div_cancel_left₀ B two_ne_zero, mul_zero, phase,
      Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul,
      show (2 * π * x) * (2 * B) / 2 = π * (2 * B * x) by ring] using hsinc
  rw [pupilImpulse_eq_integral]
  simp_rw [rectangularPupil_integrand]
  rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith : -B ≤ B), ← hs]
  change _ = ((2 * B : ℝ) : ℂ) * ((((2 * B)⁻¹ : ℝ) : ℂ) *
    (∫ ξ in (-B)..B, phase ((2 * π * x) * ξ)))
  rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hW.ne', Complex.ofReal_one, one_mul]

private theorem rectangularPupil_norm_sq (B ξ : ℝ) :
    ‖rectangularPupil B ξ‖ ^ 2 = (Icc (-B) B).indicator (fun _ => (1 : ℝ)) ξ := by
  by_cases hξ : ξ ∈ Icc (-B) B <;> simp [rectangularPupil, hξ]

theorem rectangularPupil_energy {B : ℝ} (hB : 0 < B) :
    intensity volume (rectangularPupil B) = 2 * B := by
  rw [intensity]
  simp_rw [rectangularPupil_norm_sq]
  have hB' : 0 ≤ B - -B := by linarith
  calc
    _ = (volume : Measure ℝ).real (Icc (-B) B) • (1 : ℝ) :=
      integral_indicator_const 1 measurableSet_Icc
    _ = _ := by
      rw [smul_eq_mul, mul_one, Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal hB']
      ring

private theorem rectangularPupil_overlap_integrand (B ν ξ : ℝ) :
    rectangularPupil B (ξ + ν) * conj (rectangularPupil B ξ) =
      (Icc (-B) B ∩ Icc (-B - ν) (B - ν)).indicator (fun _ => (1 : ℂ)) ξ := by
  have hmem : ξ + ν ∈ Icc (-B) B ↔ ξ ∈ Icc (-B - ν) (B - ν) := by
    simp only [mem_Icc, sub_le_iff_le_add, le_sub_iff_add_le]
  by_cases hξ : ξ ∈ Icc (-B) B <;> by_cases hξν : ξ + ν ∈ Icc (-B) B <;>
    simp [rectangularPupil, hξ, hξν, ← hmem]

theorem rectangularPupil_autocorrelation (B ν : ℝ) :
    pupilAutocorrelation (rectangularPupil B) ν = (max (2 * B - |ν|) 0 : ℝ) := by
  have hlength : min B (B - ν) - max (-B) (-B - ν) = 2 * B - |ν| := by
    rcases le_total 0 ν with hν | hν
    · rw [abs_of_nonneg hν, min_eq_right (by linarith), max_eq_left (by linarith)]
      ring
    · rw [abs_of_nonpos hν, min_eq_left (by linarith), max_eq_right (by linarith)]
      ring
  rw [pupilAutocorrelation]
  simp_rw [rectangularPupil_overlap_integrand]
  rw [integral_indicator_const 1 (measurableSet_Icc.inter measurableSet_Icc), Icc_inter_Icc,
    Measure.real, Real.volume_Icc]
  simp only [hlength, ENNReal.toReal_ofReal']
  change (max (2 * B - |ν|) 0 : ℝ) * (1 : ℂ) = _
  exact mul_one _

/-- Math Workspace anchor: h-a31bc7de0ac98a3b. The normalized OTF is the triangular function. -/
theorem rectangularPupil_opticalTransfer {B : ℝ} (hB : 0 < B) (ν : ℝ) :
    incoherentOpticalTransfer (rectangularPupil B) ν = (max (1 - |ν| / (2 * B)) 0 : ℝ) := by
  rw [incoherentOpticalTransfer_eq_autocorrelation (rectangularPupil_integrable B)
    (rectangularPupil_memLp B), rectangularPupil_energy hB, rectangularPupil_autocorrelation,
    ← Complex.ofReal_div]
  congr 1
  have hB' : 0 < 2 * B := mul_pos two_pos hB
  rw [div_eq_mul_inv, max_mul_of_nonneg _ _ (by positivity : 0 ≤ (2 * B)⁻¹), zero_mul]
  congr 1
  field_simp

theorem rectangularPupil_ne_zero_iff (B ν : ℝ) :
    rectangularPupil B ν ≠ 0 ↔ |ν| ≤ B := by
  rw [abs_le]
  change rectangularPupil B ν ≠ 0 ↔ ν ∈ Icc (-B) B
  by_cases h : ν ∈ Icc (-B) B <;> simp [rectangularPupil, h]

theorem rectangularPupil_opticalTransfer_zero_iff {B : ℝ} (hB : 0 < B) (ν : ℝ) :
    incoherentOpticalTransfer (rectangularPupil B) ν = 0 ↔ 2 * B ≤ |ν| := by
  rw [rectangularPupil_opticalTransfer hB, Complex.ofReal_eq_zero, max_eq_right_iff, sub_nonpos,
    le_div_iff₀ (mul_pos two_pos hB), one_mul]

end MathLibrary.OpticalCoherence
