import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # The square pulse and its triangular self-convolution -/

open Set MeasureTheory
open scoped Convolution FourierTransform

namespace MathLibrary.FourierAndHarmonicAnalysis

noncomputable section

private def pulseInterval : Set ℝ := Icc (-(1 / 2 : ℝ)) (1 / 2)

/-- The source's unit-height, unit-width pulse, including the endpoints. -/
def squarePulse : ℝ → ℂ := pulseInterval.indicator (fun _ => 1)

private def pulseOverlap (x : ℝ) : Set ℝ :=
  Icc (max (-(1 / 2 : ℝ)) (x - 1 / 2)) (min (1 / 2) (x + 1 / 2))

private theorem mem_pulseOverlap {x y : ℝ} :
    y ∈ pulseOverlap x ↔ y ∈ pulseInterval ∧ x - y ∈ pulseInterval := by
  change (max (-(1 / 2 : ℝ)) (x - 1 / 2) ≤ y ∧ y ≤ min (1 / 2) (x + 1 / 2)) ↔
    ((-(1 / 2 : ℝ)) ≤ y ∧ y ≤ 1 / 2) ∧ ((-(1 / 2 : ℝ)) ≤ x - y ∧ x - y ≤ 1 / 2)
  simp only [max_le_iff, le_min_iff]
  constructor
  · rintro ⟨⟨hy₁, hy₂⟩, ⟨hy₃, hy₄⟩⟩
    exact ⟨⟨hy₁, hy₃⟩, ⟨by linarith, by linarith⟩⟩
  · rintro ⟨⟨hy₁, hy₂⟩, ⟨hy₃, hy₄⟩⟩
    exact ⟨⟨hy₁, by linarith⟩, ⟨hy₂, by linarith⟩⟩

private theorem pulse_product (x y : ℝ) :
    squarePulse y * squarePulse (x - y) = (pulseOverlap x).indicator (fun _ => (1 : ℂ)) y := by
  classical
  by_cases hy : y ∈ pulseInterval <;> by_cases hxy : x - y ∈ pulseInterval <;>
    simp [squarePulse, mem_pulseOverlap, hy, hxy]

private theorem integrable_unit_indicator (a b : ℝ) :
    Integrable ((Icc a b).indicator (fun _ => (1 : ℂ))) volume := by
  apply (integrable_indicator_iff measurableSet_Icc).mpr
  refine integrableOn_const ?_ ?_
  · rw [Real.volume_Icc]
    exact ENNReal.ofReal_ne_top
  · simp

/-- The input pulse belongs to `L¹`. -/
theorem integrable_square_pulse : Integrable squarePulse volume :=
  integrable_unit_indicator _ _

private theorem overlap_length (x : ℝ) : volume.real (pulseOverlap x) = max (1 - |x|) 0 := by
  unfold pulseOverlap
  rw [Real.volume_real_Icc]
  by_cases hx : 0 ≤ x
  · rw [max_eq_right (by linarith : -(1 / 2 : ℝ) ≤ x - 1 / 2),
      min_eq_left (by linarith : (1 / 2 : ℝ) ≤ x + 1 / 2), abs_of_nonneg hx]
    congr 1
    ring
  · have hn : x ≤ 0 := (lt_of_not_ge hx).le
    rw [max_eq_left (by linarith : x - 1 / 2 ≤ -(1 / 2 : ℝ)),
      min_eq_right (by linarith : x + 1 / 2 ≤ (1 / 2 : ℝ)), abs_of_nonpos hn]
    congr 1
    ring

/-- Math Workspace anchor: h-96d0c8f37204724c

The overlap of the two pulse intervals gives the convolution at every point.
The integrability statement uses the order of factors in Mathlib's convolution definition. -/
theorem square_pulse_self_convolution (x : ℝ) :
    Integrable (fun y : ℝ => squarePulse y * squarePulse (x - y)) volume ∧
      (squarePulse ⋆[ContinuousLinearMap.mul ℂ ℂ] squarePulse) x =
        (↑(max (1 - |x|) 0) : ℂ) := by
  have h : (fun y : ℝ => squarePulse y * squarePulse (x - y)) =ᵐ[volume]
      (pulseOverlap x).indicator (fun _ => (1 : ℂ)) := Filter.Eventually.of_forall (pulse_product x)
  refine ⟨(integrable_unit_indicator _ _).congr h.symm, ?_⟩
  rw [convolution_mul]
  calc
    _ = ∫ y, (pulseOverlap x).indicator (fun _ => (1 : ℂ)) y := integral_congr_ae h
    _ = volume.real (pulseOverlap x) • (1 : ℂ) := integral_indicator_const 1 measurableSet_Icc
    _ = _ := by rw [overlap_length, Complex.real_smul, mul_one]

/-- The triangle, realized as a convolution, is integrable on the full real line. -/
theorem integrable_square_pulse_self_convolution :
    Integrable (squarePulse ⋆[ContinuousLinearMap.mul ℂ ℂ] squarePulse) volume :=
  integrable_square_pulse.integrable_convolution (L := ContinuousLinearMap.mul ℂ ℂ) integrable_square_pulse

private def phase (ξ x : ℝ) : ℂ :=
  Complex.exp ((↑(-2 * Real.pi * x * ξ) : ℂ) * Complex.I)

private theorem phase_add (ξ x y : ℝ) : phase ξ (x + y) = phase ξ x * phase ξ y := by
  unfold phase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private theorem fourier_square_pulse_interval (ξ : ℝ) :
    𝓕 squarePulse ξ = ∫ x in -(1 / 2 : ℝ)..(1 / 2 : ℝ), phase ξ x := by
  have hcut : (fun x : ℝ => phase ξ x * squarePulse x) = pulseInterval.indicator (phase ξ) := by
    classical
    funext x
    by_cases hx : x ∈ pulseInterval <;> simp [squarePulse, hx]
  rw [Real.fourier_real_eq_integral_exp_smul]
  simp only [smul_eq_mul]
  change (∫ x : ℝ, phase ξ x * squarePulse x) = _
  rw [hcut, integral_indicator (show MeasurableSet pulseInterval from measurableSet_Icc)]
  change (∫ x in Icc (-(1 / 2 : ℝ)) (1 / 2), phase ξ x) = _
  rw [integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le (by norm_num : -(1 / 2 : ℝ) ≤ 1 / 2)]

private theorem fourier_square_pulse_at_zero : 𝓕 squarePulse 0 = 1 := by
  rw [fourier_square_pulse_interval]
  simp only [phase, mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero]
  norm_num [intervalIntegral.integral_const, Complex.real_smul]

private theorem fourier_square_pulse_of_ne_zero {ξ : ℝ} (hξ : ξ ≠ 0) :
    𝓕 squarePulse ξ = (↑(Real.sin (Real.pi * ξ) / (Real.pi * ξ)) : ℂ) := by
  let z : ℂ := ↑(Real.pi * ξ)
  let c : ℂ := -2 * z * Complex.I
  have hz : z ≠ 0 := Complex.ofReal_ne_zero.mpr (mul_ne_zero Real.pi_ne_zero hξ)
  have hc : c ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) hz) Complex.I_ne_zero
  have hphase (x : ℝ) : phase ξ x = Complex.exp (c * (x : ℂ)) := by
    unfold phase
    congr 1
    dsimp only [c, z]
    push_cast
    ring
  have hhalf : (↑(1 / 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by norm_num
  have hpos : c * (↑(1 / 2 : ℝ) : ℂ) = -z * Complex.I := by
    rw [hhalf]
    dsimp only [c]
    ring
  have hneg : c * (↑(-(1 / 2 : ℝ)) : ℂ) = z * Complex.I := by
    rw [Complex.ofReal_neg, hhalf]
    dsimp only [c]
    ring
  have hsin : Complex.exp (-z * Complex.I) - Complex.exp (z * Complex.I) =
      -2 * Complex.sin z * Complex.I := by
    rw [Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
    ring
  rw [fourier_square_pulse_interval]
  calc
    _ = ∫ x in -(1 / 2 : ℝ)..(1 / 2 : ℝ), Complex.exp (c * (x : ℂ)) :=
        intervalIntegral.integral_congr fun x _ => hphase x
    _ = (Complex.exp (-z * Complex.I) - Complex.exp (z * Complex.I)) / c := by
        rw [integral_exp_mul_complex hc, hpos, hneg]
    _ = Complex.sin z / z := by
        rw [hsin]
        apply (div_eq_div_iff hc hz).2
        dsimp only [c]
        ring
    _ = _ := by simp only [z, Complex.ofReal_div, Complex.ofReal_sin]

private theorem fourier_square_pulse_convolution_product (ξ : ℝ) :
    𝓕 (squarePulse ⋆[ContinuousLinearMap.mul ℂ ℂ] squarePulse) ξ = (𝓕 squarePulse ξ) ^ 2 := by
  let g (x : ℝ) := phase ξ x * squarePulse x
  have hphase : Continuous (phase ξ) := by
    unfold phase
    fun_prop
  have hpulse : Measurable squarePulse := measurable_const.indicator measurableSet_Icc
  have hg_meas : Measurable g := hphase.measurable.mul hpulse
  have hg : Integrable g volume := by
    refine integrable_square_pulse.norm.mono' hg_meas.aestronglyMeasurable ?_
    filter_upwards with x
    simp only [g, phase, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, le_refl]
  have htwist (x : ℝ) : phase ξ x * (squarePulse ⋆[ContinuousLinearMap.mul ℂ ℂ] squarePulse) x =
      (g ⋆[ContinuousLinearMap.mul ℂ ℂ] g) x := by
    calc
      _ = ∫ y : ℝ, phase ξ x * (squarePulse y * squarePulse (x - y)) := by
        rw [convolution_mul]
        exact (integral_const_mul (μ := volume) (phase ξ x)
          (fun y : ℝ => squarePulse y * squarePulse (x - y))).symm
      _ = _ := by
        rw [convolution_mul]
        refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
        have hadd : y + (x - y) = x := by ring
        have hp := phase_add ξ y (x - y)
        rw [hadd] at hp
        dsimp only [g]
        rw [hp]
        ring
  simp only [Real.fourier_real_eq_integral_exp_smul, smul_eq_mul, pow_two]
  change (∫ x : ℝ, phase ξ x * (squarePulse ⋆[ContinuousLinearMap.mul ℂ ℂ] squarePulse) x) =
    (∫ x : ℝ, g x) * (∫ x : ℝ, g x)
  simp only [htwist]
  exact integral_convolution (ContinuousLinearMap.mul ℂ ℂ) hg hg

/-- The triangle has the square of the pulse's sine quotient as its transform,
with the value at zero obtained directly from the integral. -/
theorem fourier_square_pulse_self_convolution (ξ : ℝ) :
    𝓕 (squarePulse ⋆[ContinuousLinearMap.mul ℂ ℂ] squarePulse) ξ =
      if ξ = 0 then 1 else (↑(Real.sin (Real.pi * ξ) / (Real.pi * ξ)) : ℂ) ^ 2 := by
  rw [fourier_square_pulse_convolution_product]
  by_cases hξ : ξ = 0
  · rw [if_pos hξ]
    subst ξ
    rw [fourier_square_pulse_at_zero, one_pow]
  · rw [if_neg hξ, fourier_square_pulse_of_ne_zero hξ]

end
end MathLibrary.FourierAndHarmonicAnalysis
