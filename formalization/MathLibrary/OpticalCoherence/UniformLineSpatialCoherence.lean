import MathLibrary.OpticalCoherence.ParaxialSpatialCoherence
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Uniform line sources

The law is Lebesgue measure conditioned to a closed interval. The integral
formula uses the standard symmetric exponential integral and an actual
translation of the integration variable.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

noncomputable section

namespace MathLibrary.OpticalCoherence

def uniformLineSource (s₀ W : ℝ) : Measure ℝ :=
  ProbabilityTheory.cond volume (Icc (s₀ - W / 2) (s₀ + W / 2))

private theorem uniformLine_interval_volume (s₀ W : ℝ) :
    volume (Icc (s₀ - W / 2) (s₀ + W / 2)) = ENNReal.ofReal W := by
  rw [Real.volume_Icc]
  congr 1
  ring

theorem uniformLineSource_probability (s₀ : ℝ) {W : ℝ} (hW : 0 < W) :
    IsProbabilityMeasure (uniformLineSource s₀ W) := by
  unfold uniformLineSource
  exact cond_isProbabilityMeasure_of_finite
    (by rw [uniformLine_interval_volume, ENNReal.ofReal_ne_zero_iff]; exact hW)
    (by rw [uniformLine_interval_volume]; exact ENNReal.ofReal_ne_top)

theorem uniformLineSource_support (s₀ W : ℝ) :
    (uniformLineSource s₀ W).support ⊆ Icc (s₀ - W / 2) (s₀ + W / 2) := by
  apply Measure.support_subset_of_isClosed isClosed_Icc
  change uniformLineSource s₀ W (Icc (s₀ - W / 2) (s₀ + W / 2))ᶜ = 0
  unfold uniformLineSource
  rw [cond_apply' measurableSet_Icc.compl]
  simp

theorem uniformLineSource_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) (s₀ : ℝ) {W : ℝ} (hW : 0 < W) :
    (∫ s, f s ∂uniformLineSource s₀ W) = W⁻¹ • ∫ s in (s₀ - W / 2)..(s₀ + W / 2), f s := by
  rw [uniformLineSource, ProbabilityTheory.cond, uniformLine_interval_volume, integral_smul_measure,
    ENNReal.toReal_inv, ENNReal.toReal_ofReal hW.le, integral_Icc_eq_integral_Ioc,
    intervalIntegral.integral_of_le (by linarith : s₀ - W / 2 ≤ s₀ + W / 2)]

private theorem symmetric_line_phase_integral (q W : ℝ) :
    (∫ u in (-W / 2)..(W / 2), phase (q * u)) =
      (W : ℂ) * (Real.sinc (q * W / 2) : ℂ) := by
  by_cases hq : q = 0
  · subst q
    simp [phase, intervalIntegral.integral_const, show W / 2 - -W / 2 = W by ring]
    exact Complex.real_smul.trans (mul_one _)
  · have hqc : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq
    have hcos := integral_exp_mul_I_eq_sinc (q * W / 2)
    change (∫ u in -(q * W / 2)..(q * W / 2), phase u) = _ at hcos
    rw [intervalIntegral.integral_comp_mul_left phase hq,
      show q * (-W / 2) = -(q * W / 2) by ring, show q * (W / 2) = q * W / 2 by ring, hcos]
    change ((q⁻¹ : ℝ) : ℂ) * (2 * ↑(q * W / 2) * ↑(Real.sinc (q * W / 2))) = _
    push_cast
    field_simp

/-- The characteristic function of a line source centered at `s₀`.

Math Workspace anchor: h-cd7613655908896c
-/
theorem uniformLineSource_charFun (s₀ q : ℝ) {W : ℝ} (hW : 0 < W) :
    charFun (uniformLineSource s₀ W) q = phase (q * s₀) * (Real.sinc (q * W / 2) : ℂ) := by
  have hchar : charFun (uniformLineSource s₀ W) q = ∫ s, phase (q * s) ∂uniformLineSource s₀ W := by
    simp only [charFun_apply_real, phase, Complex.ofReal_mul]
  rw [hchar, uniformLineSource_integral _ _ hW]
  have hshift : (∫ s in (s₀ - W / 2)..(s₀ + W / 2), phase (q * s)) =
      ∫ u in (-W / 2)..(W / 2), phase (q * (u + s₀)) := by
    simpa only [show -W / 2 + s₀ = s₀ - W / 2 by ring, add_comm (W / 2) s₀] using
      (intervalIntegral.integral_comp_add_right (a := -W / 2) (b := W / 2) (fun s => phase (q * s)) s₀).symm
  have hphase (u : ℝ) : phase (q * (u + s₀)) = phase (q * s₀) * phase (q * u) := by
    unfold phase
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [hshift]
  simp_rw [hphase]
  have hlinear :
      (∫ u in (-W / 2)..(W / 2), phase (q * s₀) * phase (q * u)) =
        phase (q * s₀) * ∫ u in (-W / 2)..(W / 2), phase (q * u) :=
    intervalIntegral.integral_const_mul (phase (q * s₀)) (fun u => phase (q * u))
  rw [hlinear, symmetric_line_phase_integral]
  change ((W⁻¹ : ℝ) : ℂ) * (phase (q * s₀) * ((W : ℂ) * (Real.sinc (q * W / 2) : ℂ))) = _
  rw [Complex.ofReal_inv]
  have hWc : (W : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hW.ne'
  field_simp

/-- The paraxial degree at observer positions `-b/2` and `b/2`. -/
def symmetricParaxialDegree (ν : Measure ℝ) (wavelength z b : ℝ) : ℂ :=
  spatialParaxialDegree ν (2 * Real.pi / wavelength) z (-b / 2) (b / 2)

theorem symmetricParaxialDegree_eq_charFun (ν : Measure ℝ) (wavelength b : ℝ) {z : ℝ} (hz : 0 < z) :
    symmetricParaxialDegree ν wavelength z b = charFun ν ((2 * Real.pi / wavelength) * b / z) := by
  rw [symmetricParaxialDegree, spatialParaxialDegree_fourier _ _ hz,
    show (b / 2) ^ 2 - (-b / 2) ^ 2 = 0 by ring, show b / 2 - -b / 2 = b by ring]
  simp [phase]

/-- Exercise 3.1, the displaced line's complex degree with the translation phase retained.

Math Workspace anchor: h-57671cbbef1c5650
-/
theorem uniformLine_symmetric_degree (s₀ b : ℝ) {wavelength z W : ℝ}
    (hwavelength : 0 < wavelength) (hz : 0 < z) (hW : 0 < W) :
    symmetricParaxialDegree (uniformLineSource s₀ W) wavelength z b =
      phase ((2 * Real.pi / wavelength) * b / z * s₀) * (Real.sinc (Real.pi * W * b / (wavelength * z)) : ℂ) := by
  rw [symmetricParaxialDegree_eq_charFun _ _ _ hz, uniformLineSource_charFun _ _ hW]
  congr 3
  field_simp

theorem uniformLine_symmetric_visibility (s₀ b : ℝ) {wavelength z W : ℝ}
    (hwavelength : 0 < wavelength) (hz : 0 < z) (hW : 0 < W) :
    ‖symmetricParaxialDegree (uniformLineSource s₀ W) wavelength z b‖ =
      |Real.sinc (Real.pi * W * b / (wavelength * z))| := by
  rw [uniformLine_symmetric_degree s₀ b hwavelength hz hW, norm_mul, norm_phase, one_mul,
    Complex.norm_real, Real.norm_eq_abs]

theorem uniformLine_visibility_translation_invariant (s₀ t₀ b : ℝ) {wavelength z W : ℝ}
    (hwavelength : 0 < wavelength) (hz : 0 < z) (hW : 0 < W) :
    ‖symmetricParaxialDegree (uniformLineSource s₀ W) wavelength z b‖ =
      ‖symmetricParaxialDegree (uniformLineSource t₀ W) wavelength z b‖ := by
  rw [uniformLine_symmetric_visibility s₀ b hwavelength hz hW,
    uniformLine_symmetric_visibility t₀ b hwavelength hz hW]

/-- The first positive visibility zero is the same for every position of the line.

Math Workspace anchor: h-17854661e981e213
-/
theorem uniformLine_first_positive_zero (s₀ : ℝ) {wavelength z W : ℝ}
    (hwavelength : 0 < wavelength) (hz : 0 < z) (hW : 0 < W) :
    IsLeast {b : ℝ | 0 < b ∧ ‖symmetricParaxialDegree (uniformLineSource s₀ W) wavelength z b‖ = 0}
      (wavelength * z / W) := by
  have harg : Real.pi * W * (wavelength * z / W) / (wavelength * z) = Real.pi := by field_simp
  refine ⟨⟨by positivity, ?_⟩, ?_⟩
  · rw [uniformLine_symmetric_visibility s₀ _ hwavelength hz hW, harg, Real.sinc_of_ne_zero Real.pi_ne_zero,
      Real.sin_pi, zero_div, abs_zero]
  · intro b hb
    obtain ⟨hbpos, hbzero⟩ := hb
    by_contra! hblt
    have hpos : 0 < Real.pi * W * b / (wavelength * z) := by positivity
    have hlt : Real.pi * W * b / (wavelength * z) < Real.pi := by
      apply (div_lt_iff₀ (mul_pos hwavelength hz)).2
      calc
        _ < Real.pi * W * (wavelength * z / W) := mul_lt_mul_of_pos_left hblt (mul_pos Real.pi_pos hW)
        _ = _ := by field_simp
    rw [uniformLine_symmetric_visibility s₀ b hwavelength hz hW, Real.sinc_of_ne_zero hpos.ne'] at hbzero
    exact (abs_pos.mpr (div_pos (Real.sin_pos_of_pos_of_lt_pi hpos hlt) hpos).ne').ne' hbzero

theorem uniformLine_centered_intensity_even (P z x : ℝ) {W : ℝ} (hW : 0 < W) :
    spatialIntensity (uniformLineSource 0 W) P z (-x) = spatialIntensity (uniformLineSource 0 W) P z x := by
  have hd (s : ℝ) : spatialDistance z (-x) s = spatialDistance z x (-s) := by
    unfold spatialDistance
    congr 1
    ring
  unfold spatialIntensity
  simp_rw [hd, uniformLineSource_integral _ _ hW, zero_sub, zero_add, ← neg_div]
  have h := intervalIntegral.integral_comp_neg (a := -W / 2) (b := W / 2)
    (fun s => (spatialDistance z x s)⁻¹ ^ 2)
  rw [show -(W / 2) = -W / 2 by ring, show -(-W / 2) = W / 2 by ring] at h
  rw [h]

/-- Example 3.3, the `1.10 mm` first zero and the strict `10⁻⁶` error in SI units.

Math Workspace anchor: h-cd7613655908896c
-/
theorem centeredUniformLine_numerical_example {P : ℝ} (hP : 0 < P) :
    let wavelength : ℝ := 0.00000055
    let z : ℝ := 2
    let W : ℝ := 0.001
    let b : ℝ := 0.0011
    let ν := uniformLineSource 0 W
    wavelength * z / W = b ∧ ‖symmetricParaxialDegree ν wavelength z b‖ = 0 ∧
    visibility (spatialIntensity ν P z (-b / 2)) (spatialIntensity ν P z (b / 2))
      (spatialCoherence ν P (2 * Real.pi / wavelength) z (-b / 2) (b / 2)) < 0.000001 := by
  let wavelength : ℝ := 0.00000055
  let z : ℝ := 2
  let W : ℝ := 0.001
  let b : ℝ := 0.0011
  let M : ℝ := 0.00105
  let ν := uniformLineSource 0 W
  have hwavelength : 0 < wavelength := by norm_num [wavelength]
  have hz : 0 < z := by norm_num [z]
  have hW : 0 < W := by norm_num [W]
  letI : IsProbabilityMeasure ν := uniformLineSource_probability 0 hW
  have hb : wavelength * z / W = b := by norm_num [wavelength, z, W, b]
  have hzero := (uniformLine_first_positive_zero 0 hwavelength hz hW).1.2
  change ‖symmetricParaxialDegree ν wavelength z (wavelength * z / W)‖ = 0 at hzero
  rw [hb] at hzero
  refine ⟨hb, hzero, ?_⟩
  have hsupp (s : ℝ) (hs : s ∈ ν.support) : |-b / 2 - s| ≤ M ∧ |b / 2 - s| ≤ M := by
    have hs' := uniformLineSource_support 0 W hs
    obtain ⟨hl, hu⟩ := hs'
    constructor <;> apply abs_le.mpr <;> constructor <;> norm_num [W, b, M] at hl hu ⊢ <;> linarith
  have hI : spatialIntensity ν P z (-b / 2) = spatialIntensity ν P z (b / 2) := by
    simpa only [neg_div] using uniformLine_centered_intensity_even P z (b / 2) hW
  have hq : ‖charFun ν ((2 * Real.pi / wavelength) * (b / 2 - -b / 2) / z)‖ = 0 := by
    rw [show b / 2 - -b / 2 = b by ring, ← symmetricParaxialDegree_eq_charFun ν wavelength b hz]
    exact hzero
  have h := spatialVisibility_paraxial_error ν hP (by positivity : 0 ≤ 2 * Real.pi / wavelength) hz
    (-b / 2) (b / 2) hsupp hI
  rw [hq, sub_zero] at h
  have herr : 2 * (M / z) ^ 2 + (2 * Real.pi / wavelength) * M ^ 4 / (4 * z ^ 3) < 0.000001 := by
    norm_num [M, z, wavelength]
    linarith [Real.pi_lt_d2]
  exact (le_abs_self _).trans_lt (h.trans_lt herr)

end MathLibrary.OpticalCoherence
