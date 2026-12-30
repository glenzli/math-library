import Mathlib.MeasureTheory.Integral.CircleIntegral
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! # Boundary poles on the positively oriented unit circle -/

namespace MathLibrary.ComplexAnalysis

open Complex Filter MeasureTheory Metric Set
open scoped Interval Topology

/-- The pullback of `(z - 1)⁻ᵐ dz` under the positive unit-circle parameter. -/
noncomputable def unitCirclePoleDensity (m : ℕ) (t : ℝ) : ℂ :=
  circleMap 0 1 t * I / (circleMap 0 1 t - 1) ^ m

theorem unitCirclePoleDensity_eq_pullback (m : ℕ) (t : ℝ) :
    unitCirclePoleDensity m t = deriv (circleMap 0 1) t •
      ((circleMap 0 1 t - 1) ^ m)⁻¹ := by
  rw [unitCirclePoleDensity, deriv_circleMap, smul_eq_mul, div_eq_mul_inv]

/-- The two integrals retained after removing the symmetric interval `(-ε, ε)`. -/
noncomputable def unitCirclePoleRight (m : ℕ) (ε : ℝ) : ℂ :=
  ∫ t in ε..Real.pi, unitCirclePoleDensity m t

noncomputable def unitCirclePoleLeft (m : ℕ) (ε : ℝ) : ℂ :=
  ∫ t in -Real.pi.. -ε, unitCirclePoleDensity m t

noncomputable def unitCirclePoleTruncated (m : ℕ) (ε : ℝ) : ℂ :=
  unitCirclePoleLeft m ε + unitCirclePoleRight m ε

private theorem sin_half_ne_zero {t : ℝ} (ht : |t| ≤ Real.pi) (h0 : t ≠ 0) :
    Real.sin (t / 2) ≠ 0 := by
  obtain ⟨hl, hr⟩ := abs_le.mp ht
  have hπ := Real.pi_pos
  exact fun hs => h0 (by linarith [(Real.sin_eq_zero_iff_of_lt_of_lt (by linarith) (by linarith)).mp hs])

private theorem unitCircle_eq_exp_half_mul_exp_half (t : ℝ) :
    circleMap 0 1 t = Complex.exp ((t : ℂ) / 2 * I) * Complex.exp ((t : ℂ) / 2 * I) := by
  rw [← Complex.exp_add]
  simp only [circleMap, Complex.ofReal_one, one_mul, zero_add]
  congr 1
  ring

theorem unitCircle_sub_one_half_angle (t : ℝ) :
    circleMap 0 1 t - 1 =
      2 * I * Complex.exp ((t : ℂ) / 2 * I) * (Real.sin (t / 2) : ℂ) := by
  let u : ℂ := (t : ℂ) / 2
  have hsin : (Real.sin (t / 2) : ℂ) = Complex.sin u := by
    rw [Complex.ofReal_sin, Complex.ofReal_div, Complex.ofReal_ofNat]
  have hdiff : Complex.exp (u * I) - Complex.exp (-(u * I)) = 2 * I * Complex.sin u := by
    rw [show -(u * I) = (-u) * I by ring, Complex.exp_mul_I, Complex.exp_mul_I,
      Complex.cos_neg, Complex.sin_neg]
    ring
  rw [unitCircle_eq_exp_half_mul_exp_half, hsin]
  change Complex.exp (u * I) * Complex.exp (u * I) - 1 =
    2 * I * Complex.exp (u * I) * Complex.sin u
  calc
    _ = Complex.exp (u * I) * (Complex.exp (u * I) - Complex.exp (-(u * I))) := by
      rw [mul_sub, ← Complex.exp_add (u * I) (-(u * I)), add_neg_cancel, Complex.exp_zero]
    _ = _ := by rw [hdiff]; ring

/-- Math Workspace anchor: h-a27ca9512d3da10c
The first-order density has an odd real part and constant imaginary part. -/
theorem unitCirclePoleDensity_one {t : ℝ} (ht : |t| ≤ Real.pi) (h0 : t ≠ 0) :
    unitCirclePoleDensity 1 t = (↑(Real.cot (t / 2) / 2) : ℂ) + I / 2 := by
  let u : ℂ := (t : ℂ) / 2
  let E := Complex.exp (u * I)
  have hs : (Real.sin (t / 2) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (sin_half_ne_zero ht h0)
  have hE : E ≠ 0 := Complex.exp_ne_zero _
  have hEuler : E = (Real.cos (t / 2) : ℂ) + (Real.sin (t / 2) : ℂ) * I := by
    have hu : ((t / 2 : ℝ) : ℂ) = u := by simp [u]
    rw [show E = Complex.exp (u * I) from rfl, ← hu, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
  rw [unitCirclePoleDensity, pow_one, unitCircle_sub_one_half_angle, unitCircle_eq_exp_half_mul_exp_half]
  change E * E * I / (2 * I * E * (Real.sin (t / 2) : ℂ)) = _
  calc
    _ = E / (2 * (Real.sin (t / 2) : ℂ)) := by
      field_simp [Complex.I_ne_zero, hE, hs]
    _ = _ := by
      rw [hEuler, Real.cot_eq_cos_div_sin, Complex.ofReal_div, Complex.ofReal_div, Complex.ofReal_ofNat]
      field_simp [hs]

/-- Math Workspace anchor: h-b372a17ef7154dfb
The second-order density is purely imaginary and even in the angle. -/
theorem unitCirclePoleDensity_two {t : ℝ} (ht : |t| ≤ Real.pi) (h0 : t ≠ 0) :
    unitCirclePoleDensity 2 t = -I / (4 * (Real.sin (t / 2) : ℂ) ^ 2) := by
  let E := Complex.exp ((t : ℂ) / 2 * I)
  have hs : (Real.sin (t / 2) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (sin_half_ne_zero ht h0)
  have hE : E ≠ 0 := Complex.exp_ne_zero _
  rw [unitCirclePoleDensity, unitCircle_sub_one_half_angle, unitCircle_eq_exp_half_mul_exp_half]
  change E * E * I / (2 * I * E * (Real.sin (t / 2) : ℂ)) ^ 2 = _
  rw [show (2 * I * E * (Real.sin (t / 2) : ℂ)) ^ 2 =
      (-4 : ℂ) * E ^ 2 * (Real.sin (t / 2) : ℂ) ^ 2 by
    simp only [mul_pow, Complex.I_sq]
    ring]
  field_simp [hE, hs]

theorem unitCirclePoleDensity_two_even {t : ℝ} (ht : |t| ≤ Real.pi) (h0 : t ≠ 0) :
    unitCirclePoleDensity 2 (-t) = unitCirclePoleDensity 2 t := by
  rw [unitCirclePoleDensity_two (abs_neg t ▸ ht) (neg_ne_zero.mpr h0),
    unitCirclePoleDensity_two ht h0, show (-t) / 2 = -(t / 2) by ring,
    Real.sin_neg, Complex.ofReal_neg, neg_sq]

private noncomputable def poleLogPrimitive (t : ℝ) : ℂ :=
  (Real.log (Real.sin (t / 2)) : ℂ) + (t : ℂ) * (I / 2)

private noncomputable def poleCotPrimitive (t : ℝ) : ℂ :=
  (Real.cot (t / 2) : ℂ) * (I / 2)

private theorem poleLogPrimitive_hasDerivAt {t : ℝ} (ht : |t| ≤ Real.pi) (h0 : t ≠ 0) :
    HasDerivAt poleLogPrimitive (unitCirclePoleDensity 1 t) t := by
  have hsin := (Real.hasDerivAt_sin (t / 2)).comp t ((hasDerivAt_id t).div_const 2)
  have hlog : HasDerivAt (fun x : ℝ => Real.log (Real.sin (x / 2))) (Real.cot (t / 2) / 2) t := by
    convert (Real.hasDerivAt_log (sin_half_ne_zero ht h0)).comp t hsin using 1
    simp only [Real.cot_eq_cos_div_sin, div_eq_mul_inv]
    ring
  rw [unitCirclePoleDensity_one ht h0]
  simpa only [poleLogPrimitive, Complex.ofReal_one, one_mul] using
    hlog.ofReal_comp.add ((hasDerivAt_id t).ofReal_comp.mul_const ((I : ℂ) / 2))

private theorem poleCotPrimitive_hasDerivAt {t : ℝ} (ht : |t| ≤ Real.pi) (h0 : t ≠ 0) :
    HasDerivAt poleCotPrimitive (unitCirclePoleDensity 2 t) t := by
  have hne := sin_half_ne_zero ht h0
  have hd := (hasDerivAt_id t).div_const 2
  have hsin := (Real.hasDerivAt_sin (t / 2)).comp t hd
  have hcos := (Real.hasDerivAt_cos (t / 2)).comp t hd
  have hcot : HasDerivAt (fun x : ℝ => Real.cot (x / 2)) (-1 / (2 * Real.sin (t / 2) ^ 2)) t := by
    simp only [Real.cot_eq_cos_div_sin]
    convert hcos.div hsin hne using 1
    simp only [Function.comp_apply, id_eq]
    field_simp [hne]
    linear_combination Real.sin_sq_add_cos_sq (t / 2)
  rw [unitCirclePoleDensity_two ht h0]
  have hcast : (↑(-1 / (2 * Real.sin (t / 2) ^ 2) : ℝ) : ℂ) * (I / 2) =
      -I / (4 * (Real.sin (t / 2) : ℂ) ^ 2) := by
    push_cast
    field_simp [ofReal_ne_zero.mpr hne]
    norm_num
  simpa only [poleCotPrimitive, hcast] using hcot.ofReal_comp.mul_const ((I : ℂ) / 2)

private theorem integral_unitCirclePoleDensity_eq_sub {m : ℕ} {a b : ℝ} {F : ℝ → ℂ}
    (hab : a ≤ b) (hu : ∀ t ∈ Icc a b, |t| ≤ Real.pi ∧ t ≠ 0)
    (hF : ∀ t, |t| ≤ Real.pi → t ≠ 0 → HasDerivAt F (unitCirclePoleDensity m t) t) :
    (∫ t in a..b, unitCirclePoleDensity m t) = F b - F a := by
  have hc : ContinuousOn (unitCirclePoleDensity m) (Icc a b) := by
    unfold unitCirclePoleDensity
    refine ((continuous_circleMap 0 1).mul continuous_const).continuousOn.div
      (((continuous_circleMap 0 1).sub continuous_const).pow m).continuousOn ?_
    intro t ht
    obtain ⟨htπ, ht0⟩ := hu t ht
    rw [unitCircle_sub_one_half_angle]
    exact pow_ne_zero m (mul_ne_zero (mul_ne_zero
      (mul_ne_zero (by norm_num) Complex.I_ne_zero) (Complex.exp_ne_zero _))
      (ofReal_ne_zero.mpr (sin_half_ne_zero htπ ht0)))
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt ?_ (hc.intervalIntegrable_of_Icc hab)
  rw [uIcc_of_le hab]
  exact fun t ht => hF t (hu t ht).1 (hu t ht).2

private theorem positive_cutoff_bounds {ε : ℝ} (hε : 0 < ε) {t : ℝ} (ht : t ∈ Icc ε Real.pi) :
    |t| ≤ Real.pi ∧ t ≠ 0 :=
  ⟨abs_le.mpr ⟨by linarith [ht.1, Real.pi_pos], ht.2⟩, (hε.trans_le ht.1).ne'⟩

private theorem negative_cutoff_bounds {ε : ℝ} (hε : 0 < ε) {t : ℝ}
    (ht : t ∈ Icc (-Real.pi) (-ε)) :
    |t| ≤ Real.pi ∧ t ≠ 0 :=
  ⟨abs_le.mpr ⟨ht.1, by linarith [ht.2, Real.pi_pos]⟩, (lt_of_le_of_lt ht.2 (neg_neg_of_pos hε)).ne⟩

/-- Math Workspace anchor: h-a27ca9512d3da10c
The two finite cutoff integrals for the first-order boundary pole. -/
theorem unitCirclePole_one_cutoffs {ε : ℝ} (hε : 0 < ε) (hπε : ε < Real.pi) :
    unitCirclePoleRight 1 ε = -(Real.log (Real.sin (ε / 2)) : ℂ) + (↑(Real.pi - ε) : ℂ) * (I / 2) ∧
    unitCirclePoleLeft 1 ε = (Real.log (Real.sin (ε / 2)) : ℂ) + (↑(Real.pi - ε) : ℂ) * (I / 2) := by
  constructor
  · rw [unitCirclePoleRight,
      integral_unitCirclePoleDensity_eq_sub hπε.le (fun _ ht => positive_cutoff_bounds hε ht)
        (fun _ ht h0 => poleLogPrimitive_hasDerivAt ht h0)]
    simp only [poleLogPrimitive, Real.sin_pi_div_two, Real.log_one, Complex.ofReal_zero, zero_add,
      Complex.ofReal_sub]
    ring
  · rw [unitCirclePoleLeft,
      integral_unitCirclePoleDensity_eq_sub (neg_le_neg hπε.le)
        (fun _ ht => negative_cutoff_bounds hε ht) (fun _ ht h0 => poleLogPrimitive_hasDerivAt ht h0)]
    simp only [poleLogPrimitive, neg_div, Real.sin_neg, Real.log_neg_eq_log, Real.sin_pi_div_two,
      Real.log_one, Complex.ofReal_zero, zero_add, Complex.ofReal_neg, Complex.ofReal_sub]
    ring

private theorem eventually_boundary_cutoff : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε ∧ ε < Real.pi :=
  (show ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε from self_mem_nhdsWithin).and
    (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds Real.pi_pos))

private theorem tendsto_sin_half_from_right :
    Tendsto (fun ε : ℝ => Real.sin (ε / 2)) (𝓝[>] 0) (𝓝[>] 0) := by
  have hf : Continuous (fun ε : ℝ => Real.sin (ε / 2)) :=
    Real.continuous_sin.comp (continuous_id.div_const 2)
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · simpa using (hf.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  · filter_upwards [eventually_boundary_cutoff] with ε hε
    exact Real.sin_pos_of_pos_of_lt_pi (by linarith [hε.1]) (by linarith [hε.2, Real.pi_pos])

/-- Math Workspace anchor: h-a27ca9512d3da10c
Real parts diverge with opposite signs on the two sides of the pole. -/
theorem unitCirclePole_one_cutoffs_diverge :
    Tendsto (fun ε => (unitCirclePoleRight 1 ε).re) (𝓝[>] 0) atTop ∧
    Tendsto (fun ε => (unitCirclePoleLeft 1 ε).re) (𝓝[>] 0) atBot := by
  have hlog : Tendsto (fun ε : ℝ => Real.log (Real.sin (ε / 2))) (𝓝[>] 0) atBot :=
    Real.tendsto_log_nhdsGT_zero.comp tendsto_sin_half_from_right
  constructor
  · refine (tendsto_neg_atTop_iff.mpr hlog).congr' ?_
    filter_upwards [eventually_boundary_cutoff] with ε hε
    rw [(unitCirclePole_one_cutoffs hε.1 hε.2).1]
    simp [Complex.mul_re]
  · refine hlog.congr' ?_
    filter_upwards [eventually_boundary_cutoff] with ε hε
    rw [(unitCirclePole_one_cutoffs hε.1 hε.2).2]
    simp [Complex.mul_re]

/-- Math Workspace anchor: h-a27ca9512d3da10c
Neither one-sided first-order cutoff integral has a finite limit. -/
theorem unitCirclePole_one_no_finite_one_sided_limits :
    (¬ ∃ L : ℂ, Tendsto (unitCirclePoleRight 1) (𝓝[>] 0) (𝓝 L)) ∧
    (¬ ∃ L : ℂ, Tendsto (unitCirclePoleLeft 1) (𝓝[>] 0) (𝓝 L)) := by
  obtain ⟨hr, hl⟩ := unitCirclePole_one_cutoffs_diverge
  constructor
  · rintro ⟨L, hL⟩
    exact not_tendsto_nhds_of_tendsto_atTop hr L.re (Complex.continuous_re.continuousAt.tendsto.comp hL)
  · rintro ⟨L, hL⟩
    exact not_tendsto_nhds_of_tendsto_atBot hl L.re (Complex.continuous_re.continuousAt.tendsto.comp hL)

/-- Math Workspace anchor: h-a27ca9512d3da10c
Symmetric truncation of the first-order boundary pole tends to `iπ`. -/
theorem unitCirclePole_one_symmetric_limit :
    Tendsto (unitCirclePoleTruncated 1) (𝓝[>] 0) (𝓝 ((Real.pi : ℂ) * I)) := by
  have hf : Continuous (fun ε : ℝ => (↑(Real.pi - ε) : ℂ) * I) := by fun_prop
  have hlim : Tendsto (fun ε : ℝ => (↑(Real.pi - ε) : ℂ) * I)
      (𝓝[>] 0) (𝓝 ((Real.pi : ℂ) * I)) := by
    simpa using (hf.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  refine hlim.congr' ?_
  filter_upwards [eventually_boundary_cutoff] with ε hε
  obtain ⟨hr, hl⟩ := unitCirclePole_one_cutoffs hε.1 hε.2
  rw [unitCirclePoleTruncated, hl, hr]
  ring

/-- Math Workspace anchor: h-a27ca9512d3da10c
The first-order boundary pole is not circle-integrable. -/
theorem not_circleIntegrable_unitCirclePole_one :
    ¬ CircleIntegrable (fun z : ℂ => 1 / (z - 1)) 0 1 := by
  simp [one_div, circleIntegrable_sub_inv_iff]

private theorem cot_half_neg (t : ℝ) : Real.cot (-t / 2) = -Real.cot (t / 2) := by
  rw [neg_div, Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin, Real.cos_neg, Real.sin_neg, div_neg]

private theorem cot_pi_half : Real.cot (Real.pi / 2) = 0 := by
  simp [Real.cot_eq_cos_div_sin]

/-- Math Workspace anchor: h-b372a17ef7154dfb
Both second-order one-sided cutoffs equal `-(i/2) cot(ε/2)`. -/
theorem unitCirclePole_two_cutoffs {ε : ℝ} (hε : 0 < ε) (hπε : ε < Real.pi) :
    unitCirclePoleRight 2 ε = -(Real.cot (ε / 2) : ℂ) * (I / 2) ∧
    unitCirclePoleLeft 2 ε = -(Real.cot (ε / 2) : ℂ) * (I / 2) := by
  constructor
  · rw [unitCirclePoleRight,
      integral_unitCirclePoleDensity_eq_sub hπε.le (fun _ ht => positive_cutoff_bounds hε ht)
        (fun _ ht h0 => poleCotPrimitive_hasDerivAt ht h0)]
    simp [poleCotPrimitive, cot_pi_half]
  · rw [unitCirclePoleLeft,
      integral_unitCirclePoleDensity_eq_sub (neg_le_neg hπε.le)
        (fun _ ht => negative_cutoff_bounds hε ht) (fun _ ht h0 => poleCotPrimitive_hasDerivAt ht h0)]
    simp [poleCotPrimitive, cot_half_neg, cot_pi_half]

/-- Math Workspace anchor: h-b372a17ef7154dfb
The exact symmetric truncation from Exercise 8.5. -/
theorem unitCirclePole_two_symmetric_truncation {ε : ℝ} (hε : 0 < ε) (hπε : ε < Real.pi) :
    unitCirclePoleTruncated 2 ε = -I * (Real.cot (ε / 2) : ℂ) := by
  obtain ⟨hr, hl⟩ := unitCirclePole_two_cutoffs hε hπε
  rw [unitCirclePoleTruncated, hl, hr]
  ring

theorem unitCirclePole_two_symmetric_im_diverges :
    Tendsto (fun ε => (unitCirclePoleTruncated 2 ε).im) (𝓝[>] 0) atBot := by
  have hf : Continuous (fun ε : ℝ => Real.cos (ε / 2)) :=
    Real.continuous_cos.comp (continuous_id.div_const 2)
  have hcos : Tendsto (fun ε : ℝ => Real.cos (ε / 2)) (𝓝[>] 0) (𝓝 1) := by
    simpa using (hf.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  have hi := tendsto_inv_nhdsGT_zero.comp tendsto_sin_half_from_right
  have hcot : Tendsto (fun ε : ℝ => Real.cot (ε / 2)) (𝓝[>] 0) atTop := by
    simpa only [Real.cot_eq_cos_div_sin, div_eq_mul_inv, mul_comm] using
      Filter.Tendsto.atTop_mul_pos zero_lt_one hi hcos
  refine (tendsto_neg_atBot_iff.mpr hcot).congr' ?_
  filter_upwards [eventually_boundary_cutoff] with ε hε
  rw [unitCirclePole_two_symmetric_truncation hε.1 hε.2]
  rw [neg_mul, Complex.neg_im, Complex.mul_im]
  simp only [Complex.I_re, Complex.I_im, Complex.ofReal_re, zero_mul, one_mul, zero_add]

/-- Math Workspace anchor: h-b372a17ef7154dfb
The second-order symmetric truncation has no finite limit, and the two ordinary
one-sided improper integrals cannot both converge. -/
theorem unitCirclePole_two_no_improper_limit :
    (¬ ∃ L : ℂ, Tendsto (unitCirclePoleTruncated 2) (𝓝[>] 0) (𝓝 L)) ∧
    (¬ ∃ L R : ℂ, Tendsto (unitCirclePoleLeft 2) (𝓝[>] 0) (𝓝 L) ∧
      Tendsto (unitCirclePoleRight 2) (𝓝[>] 0) (𝓝 R)) := by
  have hn : ¬ ∃ L : ℂ, Tendsto (unitCirclePoleTruncated 2) (𝓝[>] 0) (𝓝 L) := by
    rintro ⟨L, hL⟩
    exact not_tendsto_nhds_of_tendsto_atBot unitCirclePole_two_symmetric_im_diverges L.im
      (Complex.continuous_im.continuousAt.tendsto.comp hL)
  refine ⟨hn, ?_⟩
  rintro ⟨L, R, hL, hR⟩
  exact hn ⟨L + R, hL.add hR⟩

end MathLibrary.ComplexAnalysis
