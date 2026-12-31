import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.Ring

open Filter MeasureTheory Set
open scoped FourierTransform Topology

namespace MathLibrary.FourierAndHarmonicAnalysis

noncomputable section

/-- The unit-height pulse on the actual closed interval `[-a,a]`. -/
def rectangular_pulse (a : ℝ) : ℝ → ℂ := (Icc (-a) a).indicator (fun _ => 1)

/-- The pulse is integrable on the real line. -/
theorem integrable_rectangular_pulse (a : ℝ) : Integrable (rectangular_pulse a) volume := by
  unfold rectangular_pulse
  apply (integrable_indicator_iff measurableSet_Icc).mpr
  refine integrableOn_const ?_ (by simp)
  rw [Real.volume_Icc]
  exact ENNReal.ofReal_ne_top

private theorem fourier_rectangular_pulse_interval {a : ℝ} (ha : 0 ≤ a) (ξ : ℝ) :
    𝓕 (rectangular_pulse a) ξ =
      ∫ x in -a..a, Complex.exp ((↑((-2 * Real.pi * ξ) * x) : ℂ) * Complex.I) := by
  have hcut : (fun x : ℝ => Complex.exp ((↑(-2 * Real.pi * x * ξ) : ℂ) * Complex.I) *
      rectangular_pulse a x) =
      (Icc (-a) a).indicator (fun x : ℝ => Complex.exp ((↑((-2 * Real.pi * ξ) * x) : ℂ) * Complex.I)) := by
    classical
    funext x
    by_cases hx : x ∈ Icc (-a) a
    · simp [rectangular_pulse, hx]
      congr 1
      ring
    · simp [rectangular_pulse, hx]
  rw [Real.fourier_real_eq_integral_exp_smul]
  simp only [smul_eq_mul]
  rw [hcut, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    intervalIntegral.integral_of_le (by linarith)]

/-- Math Workspace anchor: h-d038df5475802a03

The full Fourier transform of the pulse is the scaled sinc function, including zero frequency. -/
theorem fourier_rectangular_pulse_sinc {a : ℝ} (ha : 0 < a) (ξ : ℝ) :
    𝓕 (rectangular_pulse a) ξ = (↑(2 * a * Real.sinc (2 * Real.pi * a * ξ)) : ℂ) := by
  rw [fourier_rectangular_pulse_interval ha.le]
  by_cases hξ : ξ = 0
  · subst ξ
    simp only [mul_zero, zero_mul, Complex.ofReal_zero, Complex.exp_zero, Real.sinc_zero, mul_one]
    rw [intervalIntegral.integral_const]
    change (↑(a - -a) : ℂ) * 1 = ↑(2 * a)
    rw [mul_one]
    congr 1
    ring
  let w : ℝ := -2 * Real.pi * ξ
  have hw : w ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) hξ
  have hwc : (w : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hw
  have harg : w * a = -(2 * Real.pi * a * ξ) := by
    dsimp only [w]
    ring
  have hsinc : Real.sinc (w * a) = Real.sinc (2 * Real.pi * a * ξ) := by rw [harg, Real.sinc_neg]
  change (∫ x in -a..a, Complex.exp ((↑(w * x) : ℂ) * Complex.I)) = _
  rw [intervalIntegral.integral_comp_mul_left (fun y : ℝ => Complex.exp ((y : ℂ) * Complex.I)) hw,
    mul_neg, integral_exp_mul_I_eq_sinc, hsinc]
  change (↑(w⁻¹ : ℝ) : ℂ) * (2 * ↑(w * a) * ↑(Real.sinc (2 * Real.pi * a * ξ))) = _
  push_cast
  calc
    _ = (↑w)⁻¹ * (↑w) * (2 * (a : ℂ) * (Real.sinc (2 * Real.pi * a * ξ) : ℂ)) := by ring
    _ = _ := by rw [inv_mul_cancel₀ hwc, one_mul]

/-- Math Workspace anchor: h-d038df5475802a03

At a nonzero frequency the transform is the sine quotient in the textbook. -/
theorem fourier_rectangular_pulse_of_ne_zero {a ξ : ℝ} (ha : 0 < a) (hξ : ξ ≠ 0) :
    𝓕 (rectangular_pulse a) ξ = (↑(Real.sin (2 * Real.pi * a * ξ) / (Real.pi * ξ)) : ℂ) := by
  have hscale : 2 * Real.pi * a * ξ ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) ha.ne') hξ
  rw [fourier_rectangular_pulse_sinc ha, Real.sinc_of_ne_zero hscale]
  congr 1
  rw [← mul_div_assoc]
  apply (div_eq_div_iff hscale (mul_ne_zero Real.pi_ne_zero hξ)).mpr
  ring

/-- Math Workspace anchor: h-d038df5475802a03

The zero-frequency value is the width of the pulse. -/
theorem fourier_rectangular_pulse_zero {a : ℝ} (ha : 0 < a) :
    𝓕 (rectangular_pulse a) 0 = (↑(2 * a) : ℂ) := by
  simp only [fourier_rectangular_pulse_sinc ha, mul_zero, Real.sinc_zero, mul_one]

/-- The nonzero-frequency formula extends continuously across the origin. -/
theorem continuous_fourier_rectangular_pulse {a : ℝ} (ha : 0 < a) :
    Continuous (𝓕 (rectangular_pulse a)) := by
  rw [show 𝓕 (rectangular_pulse a) = fun ξ : ℝ =>
    (↑(2 * a * Real.sinc (2 * Real.pi * a * ξ)) : ℂ) from funext (fourier_rectangular_pulse_sinc ha)]
  exact Complex.continuous_ofReal.comp
    ((Real.continuous_sinc.comp (continuous_const.mul continuous_id)).const_mul (2 * a))

/-- Math Workspace anchor: h-d038df5475802a03

Away from the origin the absolute transform is bounded by the explicit reciprocal decay. -/
theorem norm_fourier_rectangular_pulse_le {a ξ : ℝ} (ha : 0 < a) (hξ : ξ ≠ 0) :
    ‖𝓕 (rectangular_pulse a) ξ‖ ≤ 1 / (Real.pi * |ξ|) := by
  rw [fourier_rectangular_pulse_of_ne_zero ha hξ, Complex.norm_real, Real.norm_eq_abs,
    abs_div, abs_mul, abs_of_pos Real.pi_pos]
  exact div_le_div_of_nonneg_right (Real.abs_sin_le_one _) (by positivity)

private theorem norm_fourier_rectangular_pulse {a : ℝ} (ha : 0 < a) (ξ : ℝ) :
    ‖𝓕 (rectangular_pulse a) ξ‖ = 2 * a * |Real.sinc (2 * Real.pi * a * ξ)| := by
  rw [fourier_rectangular_pulse_sinc ha, Complex.norm_real, Real.norm_eq_abs, abs_mul,
    abs_of_pos (mul_pos zero_lt_two ha)]

/-- Math Workspace anchor: h-d038df5475802a03

The change of variables for the absolute spectrum holds on every finite positive-frequency cutoff. -/
theorem integral_norm_fourier_rectangular_pulse_cutoff {a : ℝ} (ha : 0 < a) (R : ℝ) :
    (∫ ξ in 0..R, ‖𝓕 (rectangular_pulse a) ξ‖) =
      (1 / Real.pi) * ∫ u in 0..(2 * Real.pi * a * R), |Real.sinc u| := by
  let b : ℝ := 2 * Real.pi * a
  have hb : 0 < b := mul_pos (mul_pos zero_lt_two Real.pi_pos) ha
  have hc : (2 * a) * b⁻¹ = 1 / Real.pi := by
    rw [← div_eq_mul_inv]
    apply (div_eq_div_iff hb.ne' Real.pi_ne_zero).mpr
    dsimp only [b]
    ring
  calc
    _ = (2 * a) * ∫ ξ in 0..R, |Real.sinc (b * ξ)| := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun ξ _ => norm_fourier_rectangular_pulse ha ξ
    _ = _ := by
      rw [intervalIntegral.integral_comp_mul_left (fun u : ℝ => |Real.sinc u|) hb.ne',
        mul_zero, smul_eq_mul, ← mul_assoc, hc]

private def sinc_lobe (j : ℕ) : Set ℝ :=
  Icc ((j : ℝ) * Real.pi + Real.pi / 6) ((j : ℝ) * Real.pi + 5 * Real.pi / 6)

private theorem sinc_lobe_disjoint : Pairwise (fun j k : ℕ => Disjoint (sinc_lobe j) (sinc_lobe k)) := by
  have ordered {j k : ℕ} (h : j < k) : Disjoint (sinc_lobe j) (sinc_lobe k) := by
    have hcast : (j : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast Nat.succ_le_of_lt h
    have hπ := mul_le_mul_of_nonneg_right hcast Real.pi_pos.le
    apply Set.disjoint_left.2
    intro u hj hk
    change (j : ℝ) * Real.pi + Real.pi / 6 ≤ u ∧ u ≤ (j : ℝ) * Real.pi + 5 * Real.pi / 6 at hj
    change (k : ℝ) * Real.pi + Real.pi / 6 ≤ u ∧ u ≤ (k : ℝ) * Real.pi + 5 * Real.pi / 6 at hk
    nlinarith [Real.pi_pos, hj.2, hk.1]
  intro j k h
  exact (lt_or_gt_of_ne h).elim ordered (fun hkj => (ordered hkj).symm)

private theorem sin_on_middle_arc {v : ℝ} (hl : Real.pi / 6 ≤ v) (hr : v ≤ 5 * Real.pi / 6) :
    (1 / 2 : ℝ) ≤ Real.sin v := by
  rw [← Real.sin_pi_div_six]
  by_cases h : v ≤ Real.pi / 2
  · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) h hl
  · rw [← Real.sin_pi_sub v]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos])
      (by linarith [lt_of_not_ge h]) (by linarith)

private theorem abs_sinc_lobe_pointwise (j : ℕ) {u : ℝ} (hu : u ∈ sinc_lobe j) :
    (1 / 2 : ℝ) / (((j : ℝ) + 1) * Real.pi) ≤ |Real.sinc u| := by
  change (j : ℝ) * Real.pi + Real.pi / 6 ≤ u ∧
    u ≤ (j : ℝ) * Real.pi + 5 * Real.pi / 6 at hu
  let v := u - (j : ℝ) * Real.pi
  have hvl : Real.pi / 6 ≤ v := by dsimp [v]; linarith [hu.1]
  have hvr : v ≤ 5 * Real.pi / 6 := by dsimp [v]; linarith [hu.2]
  have hu0 : 0 < u := lt_of_lt_of_le (by positivity) hu.1
  have humax : u ≤ ((j : ℝ) + 1) * Real.pi := by nlinarith [hu.2, Real.pi_pos]
  have hsin : (1 / 2 : ℝ) ≤ |Real.sin u| := by
    have heq : u = v + (j : ℝ) * Real.pi := by dsimp [v]; ring
    have hv0 : 0 ≤ Real.sin v := (by norm_num : (0 : ℝ) ≤ 1 / 2).trans (sin_on_middle_arc hvl hvr)
    rw [heq, Real.sin_add_nat_mul_pi, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg hv0]
    exact sin_on_middle_arc hvl hvr
  rw [Real.sinc_of_ne_zero hu0.ne', abs_div, abs_of_pos hu0]
  exact (div_le_div_of_nonneg_left (by norm_num) hu0 humax).trans
    (div_le_div_of_nonneg_right hsin hu0.le)

/-- Math Workspace anchor: h-d038df5475802a03

Each disjoint middle lobe contributes at least the textbook's harmonic lower bound. -/
theorem integral_abs_sinc_lobe_lower (j : ℕ) :
    1 / (3 * ((j : ℝ) + 1)) ≤ ∫ u in sinc_lobe j, |Real.sinc u| := by
  let q : ℝ := (1 / 2) / (((j : ℝ) + 1) * Real.pi)
  have hm : MeasurableSet (sinc_lobe j) := measurableSet_Icc
  have hk : IsCompact (sinc_lobe j) := isCompact_Icc
  have hq : IntegrableOn (fun _ : ℝ => q) (sinc_lobe j) volume :=
    continuous_const.continuousOn.integrableOn_compact hk
  have hS : IntegrableOn (fun u : ℝ => |Real.sinc u|) (sinc_lobe j) volume :=
    Real.continuous_sinc.abs.continuousOn.integrableOn_compact hk
  have hv : volume.real (sinc_lobe j) = 2 * Real.pi / 3 := by
    unfold sinc_lobe
    rw [Real.volume_real_Icc_of_le (by linarith [Real.pi_pos])]
    ring
  calc
    _ = ∫ u in sinc_lobe j, q := by
      rw [setIntegral_const, smul_eq_mul, hv]
      dsimp only [q]
      have hj : (j : ℝ) + 1 ≠ 0 := by positivity
      field_simp [Real.pi_ne_zero, hj]
    _ ≤ _ := setIntegral_mono_on hq hS hm (fun _ hu => abs_sinc_lobe_pointwise j hu)

/-- Math Workspace anchor: h-d038df5475802a03

The absolute sinc integral diverges already on the positive half-line. -/
theorem not_integrableOn_abs_sinc_positive :
    ¬ IntegrableOn (fun u : ℝ => |Real.sinc u|) (Ioi 0) volume := by
  intro h
  have hsub : (⋃ j, sinc_lobe j) ⊆ Ioi (0 : ℝ) := by
    intro u hu
    obtain ⟨j, hj⟩ := mem_iUnion.mp hu
    change (j : ℝ) * Real.pi + Real.pi / 6 ≤ u ∧
      u ≤ (j : ℝ) * Real.pi + 5 * Real.pi / 6 at hj
    exact lt_of_lt_of_le (by positivity) hj.1
  have hsum := (hasSum_integral_iUnion (fun _ => measurableSet_Icc) sinc_lobe_disjoint
    (h.mono_set hsub)).summable
  have hcompare := Summable.of_nonneg_of_le (fun j => by positivity) integral_abs_sinc_lobe_lower hsum
  have hshift : Summable (fun j : ℕ => 1 / ((j : ℝ) + 1)) := by
    refine (hcompare.mul_left (3 : ℝ)).congr fun j => ?_
    rw [← div_div, ← mul_div_assoc]
    norm_num
  apply Real.not_summable_one_div_natCast
  apply (summable_nat_add_iff (f := fun j : ℕ => 1 / (j : ℝ)) 1).mp
  simpa only [Nat.cast_add, Nat.cast_one] using hshift

/-- On the positive half-line the same divergence can be stated as `|sin u| / u`. -/
theorem not_integrableOn_abs_sin_div_positive :
    ¬ IntegrableOn (fun u : ℝ => |Real.sin u| / u) (Ioi 0) volume := by
  intro h
  apply not_integrableOn_abs_sinc_positive
  refine h.congr_fun (fun u hu => ?_) measurableSet_Ioi
  have hpos : 0 < u := hu
  rw [Real.sinc_of_ne_zero hpos.ne', abs_div, abs_of_pos hpos]

/-- Math Workspace anchor: h-d038df5475802a03

The Fourier transform of the rectangle is not absolutely integrable even on positive frequencies. -/
theorem not_integrableOn_norm_fourier_rectangular_pulse_positive {a : ℝ} (ha : 0 < a) :
    ¬ IntegrableOn (fun ξ : ℝ => ‖𝓕 (rectangular_pulse a) ξ‖) (Ioi 0) volume := by
  intro h
  let b : ℝ := 2 * Real.pi * a
  have hb : 0 < b := mul_pos (mul_pos zero_lt_two Real.pi_pos) ha
  have hscale (ξ : ℝ) : (2 * a)⁻¹ * ‖𝓕 (rectangular_pulse a) ξ‖ = |Real.sinc (b * ξ)| := by
    rw [norm_fourier_rectangular_pulse ha, ← mul_assoc, inv_mul_cancel₀ (by positivity : 2 * a ≠ 0), one_mul]
  have hscaled : IntegrableOn (fun ξ : ℝ => |Real.sinc (b * ξ)|) (Ioi 0) volume := by
    simpa only [hscale] using (Integrable.const_mul h (2 * a)⁻¹)
  apply not_integrableOn_abs_sinc_positive
  simpa only [mul_zero] using
    (integrableOn_Ioi_comp_mul_left_iff (fun u : ℝ => |Real.sinc u|) 0 hb).mp hscaled

/-- Math Workspace anchor: h-d038df5475802a03

The original `L¹` pulse has a vanishing but non-`L¹` Fourier transform. -/
theorem rectangular_pulse_fourier_decays_not_integrable {a : ℝ} (ha : 0 < a) :
    Tendsto (𝓕 (rectangular_pulse a)) (cocompact ℝ) (𝓝 0) ∧
      ¬ Integrable (𝓕 (rectangular_pulse a)) volume := by
  refine ⟨Real.zero_at_infty_fourier _, fun h => ?_⟩
  exact not_integrableOn_norm_fourier_rectangular_pulse_positive ha h.norm.integrableOn

end

end MathLibrary.FourierAndHarmonicAnalysis
