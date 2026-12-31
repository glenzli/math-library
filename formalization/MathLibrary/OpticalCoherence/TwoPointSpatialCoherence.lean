import MathLibrary.OpticalCoherence.UniformLineSpatialCoherence

/-!
# Two spatial atoms

Unequal source weights prevent a complete loss of visibility. A reflected
two-point source shows that equality of all visibility readings need not
come from a translation of the source.
-/

open MeasureTheory Set
open scoped ComplexConjugate ENNReal NNReal

noncomputable section

namespace MathLibrary.OpticalCoherence

def twoPointSpatialSource (s t : ℝ) (p u : ℝ≥0) : Measure ℝ :=
  finiteSpatialMeasure ![s, t] ![p, u]

theorem twoPointSpatialSource_probability (s t : ℝ) (p u : ℝ≥0) (hw : p + u = 1) :
    IsProbabilityMeasure (twoPointSpatialSource s t p u) := by
  unfold twoPointSpatialSource
  apply finiteSpatialMeasure_probability
  simpa only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] using hw

theorem twoPointSpatialSource_eq (s t : ℝ) (p u : ℝ≥0) :
    twoPointSpatialSource s t p u = (p : ℝ≥0∞) • Measure.dirac s + (u : ℝ≥0∞) • Measure.dirac t := by
  simp [twoPointSpatialSource, finiteSpatialMeasure, Fin.sum_univ_two]

theorem twoPointSpatialSource_map (s t : ℝ) (p u : ℝ≥0) {f : ℝ → ℝ} (hf : Measurable f) :
    (twoPointSpatialSource s t p u).map f = twoPointSpatialSource (f s) (f t) p u := by
  simp only [twoPointSpatialSource_eq, Measure.map_add _ _ hf, Measure.map_smul, Measure.map_dirac' hf]

theorem twoPointSpatialSource_apply_singleton (s t x : ℝ) (p u : ℝ≥0) :
    twoPointSpatialSource s t p u {x} =
      (if s = x then (p : ℝ≥0∞) else 0) + (if t = x then (u : ℝ≥0∞) else 0) := by
  classical
  rw [twoPointSpatialSource_eq]
  simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ (measurableSet_singleton x), Set.indicator_apply, mem_singleton_iff, Pi.one_apply]
  split <;> split <;> simp

theorem twoPointSpatialSource_charFun (s t q : ℝ) (p u : ℝ≥0) :
    charFun (twoPointSpatialSource s t p u) q =
      ((p : ℝ) : ℂ) * phase (q * s) + ((u : ℝ) : ℂ) * phase (q * t) := by
  have he (x : ℝ) : Complex.exp ((q : ℂ) * (x : ℂ) * Complex.I) = phase (q * x) := by
    rw [phase, Complex.ofReal_mul]
  rw [charFun_apply_real]
  simp_rw [he]
  rw [twoPointSpatialSource, finiteSpatialMeasure_integral, Fin.sum_univ_two]
  rfl

def unequalSpatialSource (a : ℝ) : Measure ℝ := twoPointSpatialSource (-a / 2) (a / 2) (3 / 4) (1 / 4)

theorem unequalSpatialSource_probability (a : ℝ) : IsProbabilityMeasure (unequalSpatialSource a) :=
  twoPointSpatialSource_probability _ _ _ _ (by norm_num)

theorem unequalSpatialSource_charFun (a q : ℝ) : charFun (unequalSpatialSource a) q =
    (3 / 4 : ℂ) * phase (q * (-a / 2)) + (1 / 4 : ℂ) * phase (q * (a / 2)) := by
  rw [unequalSpatialSource, twoPointSpatialSource_charFun]
  norm_num

/-- Exercise 3.2, the true weighted two-point characteristic function has this squared modulus.

Math Workspace anchor: h-125cc59695baf3f3
-/
theorem unequalSpatialSource_norm_sq (a q : ℝ) :
    ‖charFun (unequalSpatialSource a) q‖ ^ 2 = 1 - (3 / 4) * Real.sin (q * a / 2) ^ 2 := by
  let t : ℝ := q * a / 2
  have hf : charFun (unequalSpatialSource a) q = (Real.cos t : ℂ) - (Real.sin t / 2 : ℝ) * Complex.I := by
    rw [unequalSpatialSource_charFun, show q * (-a / 2) = -t by dsimp [t]; ring,
      show q * (a / 2) = t by dsimp [t]; ring, phase, phase,
      Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
    push_cast
    ring
  rw [hf, Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, sub_zero, mul_one, add_zero, zero_sub]
  dsimp only [t]
  nlinarith [Real.sin_sq_add_cos_sq (q * a / 2)]

theorem unequalSpatialSource_norm_sq_cos (a q : ℝ) :
    ‖charFun (unequalSpatialSource a) q‖ ^ 2 = 5 / 8 + (3 / 8) * Real.cos (q * a) := by
  have hcos : Real.cos (q * a) = 2 * Real.cos (q * a / 2) ^ 2 - 1 := by
    calc
      _ = Real.cos (2 * (q * a / 2)) := congrArg Real.cos (by ring)
      _ = _ := Real.cos_two_mul _
  rw [unequalSpatialSource_norm_sq, hcos]
  nlinarith [Real.sin_sq_add_cos_sq (q * a / 2)]

def unequalSpatialVisibility (a wavelength z b : ℝ) : ℝ :=
  ‖symmetricParaxialDegree (unequalSpatialSource a) wavelength z b‖

theorem unequalSpatialVisibility_norm_sq (a b : ℝ) {wavelength z : ℝ}
    (hwavelength : 0 < wavelength) (hz : 0 < z) :
    unequalSpatialVisibility a wavelength z b ^ 2 =
      1 - (3 / 4) * Real.sin (Real.pi * a * b / (wavelength * z)) ^ 2 := by
  rw [unequalSpatialVisibility, symmetricParaxialDegree_eq_charFun _ _ _ hz, unequalSpatialSource_norm_sq]
  congr 4
  field_simp

theorem unequalSpatialVisibility_lower (a b : ℝ) {wavelength z : ℝ}
    (hwavelength : 0 < wavelength) (hz : 0 < z) : 1 / 2 ≤ unequalSpatialVisibility a wavelength z b := by
  have hsin := Real.abs_sin_le_one (Real.pi * a * b / (wavelength * z))
  have hs := pow_le_pow_left₀ (abs_nonneg _) hsin 2
  rw [sq_abs, one_pow] at hs
  have hv : 0 ≤ unequalSpatialVisibility a wavelength z b := norm_nonneg _
  apply (sq_le_sq₀ (by norm_num) hv).1
  rw [unequalSpatialVisibility_norm_sq a b hwavelength hz]
  linarith

/-- Exercise 3.2 answer, the first positive baseline attaining the minimum.

Math Workspace anchor: h-f55501af77d41b89
-/
theorem unequalSpatialVisibility_first_minimum {a wavelength z : ℝ}
    (ha : 0 < a) (hwavelength : 0 < wavelength) (hz : 0 < z) :
    IsLeast {b : ℝ | 0 < b ∧ unequalSpatialVisibility a wavelength z b = 1 / 2}
      (wavelength * z / (2 * a)) := by
  have harg : Real.pi * a * (wavelength * z / (2 * a)) / (wavelength * z) = Real.pi / 2 := by field_simp
  refine ⟨⟨by positivity, ?_⟩, ?_⟩
  · have hv : 0 ≤ unequalSpatialVisibility a wavelength z (wavelength * z / (2 * a)) := norm_nonneg _
    apply (sq_eq_sq₀ hv (by norm_num)).1
    rw [unequalSpatialVisibility_norm_sq a _ hwavelength hz, harg, Real.sin_pi_div_two]
    norm_num
  · intro b hb
    obtain ⟨hbpos, hbval⟩ := hb
    by_contra! hblt
    let t := Real.pi * a * b / (wavelength * z)
    have ht : 0 < t := by dsimp [t]; positivity
    have htlt : t < Real.pi / 2 := by
      change Real.pi * a * b / (wavelength * z) < _
      apply (div_lt_iff₀ (mul_pos hwavelength hz)).2
      calc
        _ < Real.pi * a * (wavelength * z / (2 * a)) :=
          mul_lt_mul_of_pos_left hblt (mul_pos Real.pi_pos ha)
        _ = _ := by field_simp
    have hs₀ := Real.sin_pos_of_pos_of_lt_pi ht (htlt.trans (half_lt_self Real.pi_pos))
    have hs₁ : Real.sin t < 1 := by
      have h := Real.strictMonoOn_sin (show t ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) from
          ⟨(neg_nonpos.mpr Real.pi_div_two_pos.le).trans ht.le, htlt.le⟩)
        (right_mem_Icc.mpr (by linarith [Real.pi_pos])) htlt
      simpa only [Real.sin_pi_div_two] using h
    have hs := pow_lt_pow_left₀ hs₁ hs₀.le (by norm_num : (2 : ℕ) ≠ 0)
    rw [one_pow] at hs
    have h := unequalSpatialVisibility_norm_sq a b hwavelength hz
    change unequalSpatialVisibility a wavelength z b ^ 2 = 1 - (3 / 4) * Real.sin t ^ 2 at h
    rw [hbval] at h
    linarith

theorem unequalSpatialVisibility_recurrence {a wavelength z : ℝ}
    (ha : 0 < a) (hwavelength : 0 < wavelength) (hz : 0 < z) (b : ℝ) :
    unequalSpatialVisibility a wavelength z b = 1 ↔ ∃ n : ℤ, b = (n : ℝ) * wavelength * z / a := by
  have hv : 0 ≤ unequalSpatialVisibility a wavelength z b := norm_nonneg _
  rw [← sq_eq_sq₀ hv zero_le_one, unequalSpatialVisibility_norm_sq a b hwavelength hz, one_pow]
  have hiff : 1 - (3 / 4) * Real.sin (Real.pi * a * b / (wavelength * z)) ^ 2 = 1 ↔
      Real.sin (Real.pi * a * b / (wavelength * z)) = 0 := by
    constructor
    · intro h
      apply eq_zero_of_pow_eq_zero (n := 2)
      linarith
    · intro h
      rw [h]
      norm_num
  rw [hiff, Real.sin_eq_zero_iff]
  constructor
  · rintro ⟨n, hn⟩
    have h : Real.pi * ((n : ℝ) * wavelength * z) = Real.pi * (a * b) := by
      calc
        _ = ((n : ℝ) * Real.pi) * (wavelength * z) := by ring
        _ = (Real.pi * a * b / (wavelength * z)) * (wavelength * z) := by rw [hn]
        _ = _ := by field_simp
    exact ⟨n, (eq_div_iff ha.ne').mpr (by simpa only [mul_comm b a] using
      (mul_left_cancel₀ Real.pi_ne_zero h).symm)⟩
  · rintro ⟨n, rfl⟩
    refine ⟨n, ?_⟩
    field_simp

def displacedSpatialPair (a : ℝ) : Measure ℝ := twoPointSpatialSource 0 a (1 / 4) (3 / 4)

def reflectedSpatialPair (a : ℝ) : Measure ℝ := (displacedSpatialPair a).map (fun s => -s)

theorem reflectedSpatialPair_eq (a : ℝ) : reflectedSpatialPair a = twoPointSpatialSource 0 (-a) (1 / 4) (3 / 4) := by
  rw [reflectedSpatialPair, displacedSpatialPair, twoPointSpatialSource_map _ _ _ _ (by fun_prop), neg_zero]

theorem displaced_and_reflectedSpatialPair_probability (a : ℝ) :
    IsProbabilityMeasure (displacedSpatialPair a) ∧ IsProbabilityMeasure (reflectedSpatialPair a) := by
  rw [displacedSpatialPair, reflectedSpatialPair_eq]
  exact ⟨twoPointSpatialSource_probability _ _ _ _ (by norm_num),
    twoPointSpatialSource_probability _ _ _ _ (by norm_num)⟩

theorem displacedSpatialPair_charFun (a q : ℝ) :
    charFun (displacedSpatialPair a) q = 1 / 4 + (3 / 4 : ℂ) * phase (q * a) := by
  rw [displacedSpatialPair, twoPointSpatialSource_charFun, mul_zero]
  norm_num [phase]

theorem reflectedSpatialPair_charFun (a q : ℝ) :
    charFun (reflectedSpatialPair a) q = conj (charFun (displacedSpatialPair a) q) := by
  rw [reflectedSpatialPair, show (fun s : ℝ => -s) = (fun s => -1 * s) by funext s; simp,
    charFun_map_mul, neg_one_mul, charFun_neg]

/-- Exercise 3.3, the mirrored laws have conjugate degrees on all symmetric baselines.

Math Workspace anchor: h-2b36e0dd241b948f
-/
theorem reflectedSpatialPair_symmetric_degree (a b wavelength : ℝ) {z : ℝ} (hz : 0 < z) :
    symmetricParaxialDegree (reflectedSpatialPair a) wavelength z b =
      conj (symmetricParaxialDegree (displacedSpatialPair a) wavelength z b) := by
  rw [symmetricParaxialDegree_eq_charFun _ _ _ hz, symmetricParaxialDegree_eq_charFun _ _ _ hz,
    reflectedSpatialPair_charFun]

theorem reflectedSpatialPair_same_visibility (a b wavelength : ℝ) {z : ℝ} (hz : 0 < z) :
    ‖symmetricParaxialDegree (reflectedSpatialPair a) wavelength z b‖ =
      ‖symmetricParaxialDegree (displacedSpatialPair a) wavelength z b‖ := by
  rw [reflectedSpatialPair_symmetric_degree _ _ _ hz, Complex.norm_conj]

theorem displacedSpatialPair_quarter_turn {a : ℝ} (ha : 0 < a) :
    charFun (displacedSpatialPair a) (Real.pi / (2 * a)) = 1 / 4 + (3 / 4 : ℂ) * Complex.I ∧
    charFun (reflectedSpatialPair a) (Real.pi / (2 * a)) = 1 / 4 - (3 / 4 : ℂ) * Complex.I ∧
    ‖charFun (displacedSpatialPair a) (Real.pi / (2 * a))‖ = Real.sqrt 10 / 4 ∧
    ‖charFun (reflectedSpatialPair a) (Real.pi / (2 * a))‖ = Real.sqrt 10 / 4 := by
  have harg : Real.pi / (2 * a) * a = Real.pi / 2 := by field_simp
  have hp : phase (Real.pi / 2) = Complex.I := by
    rw [phase, Complex.exp_ofReal_mul_I, Real.sin_pi_div_two, Real.cos_pi_div_two]
    norm_num
  have hvalue : charFun (displacedSpatialPair a) (Real.pi / (2 * a)) = 1 / 4 + (3 / 4 : ℂ) * Complex.I := by
    rw [displacedSpatialPair_charFun, harg, hp]
  have hnorm : ‖charFun (displacedSpatialPair a) (Real.pi / (2 * a))‖ = Real.sqrt 10 / 4 := by
    apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).1
    rw [hvalue, Complex.sq_norm, Complex.normSq_apply, div_pow, Real.sq_sqrt (by norm_num)]
    norm_num [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.div_re, Complex.div_im,
      Complex.normSq_apply]
  refine ⟨hvalue, ?_, hnorm, ?_⟩
  · rw [reflectedSpatialPair_charFun, hvalue]
    have h₃ : conj (3 : ℂ) = 3 := map_natCast (starRingEnd ℂ) 3
    have h₄ : conj (4 : ℂ) = 4 := map_natCast (starRingEnd ℂ) 4
    simp only [map_add, map_mul, map_div₀, map_one, h₃, h₄, Complex.conj_I]
    ring
  · rw [reflectedSpatialPair_charFun, Complex.norm_conj, hnorm]

theorem reflectedSpatialPair_symmetric_quarter_turn (b wavelength : ℝ) {a z : ℝ}
    (ha : 0 < a) (hz : 0 < z) (hq : (2 * Real.pi / wavelength) * b / z = Real.pi / (2 * a)) :
    symmetricParaxialDegree (displacedSpatialPair a) wavelength z b = 1 / 4 + (3 / 4 : ℂ) * Complex.I ∧
    symmetricParaxialDegree (reflectedSpatialPair a) wavelength z b = 1 / 4 - (3 / 4 : ℂ) * Complex.I ∧
    ‖symmetricParaxialDegree (displacedSpatialPair a) wavelength z b‖ = Real.sqrt 10 / 4 ∧
    ‖symmetricParaxialDegree (reflectedSpatialPair a) wavelength z b‖ = Real.sqrt 10 / 4 := by
  simp only [symmetricParaxialDegree_eq_charFun _ _ _ hz, hq]
  exact displacedSpatialPair_quarter_turn ha

/-- Exercise 3.3 answer, the unequal labeled masses rule out every translation.

Math Workspace anchor: h-0b7b0e8f6c5219d5
-/
theorem reflectedSpatialPair_not_translate {a : ℝ} (ha : 0 < a) :
    ¬ ∃ d : ℝ, (displacedSpatialPair a).map (fun s => s + d) = reflectedSpatialPair a := by
  rintro ⟨d, h⟩
  rw [displacedSpatialPair, reflectedSpatialPair_eq,
    twoPointSpatialSource_map _ _ _ _ (by fun_prop), zero_add] at h
  have hd := congrArg (fun ν : Measure ℝ => ν {d}) h
  change (twoPointSpatialSource d (a + d) (1 / 4) (3 / 4)) {d} =
    (twoPointSpatialSource 0 (-a) (1 / 4) (3 / 4)) {d} at hd
  have hmass : (twoPointSpatialSource d (a + d) (1 / 4) (3 / 4)) {d} = ((1 / 4 : ℝ≥0) : ℝ≥0∞) := by
    rw [twoPointSpatialSource_apply_singleton]
    simp [show a + d ≠ d by linarith]
  rw [hmass, twoPointSpatialSource_apply_singleton] at hd
  have hd0 : 0 = d := by
    by_contra hn
    by_cases hneg : -a = d
    · have hweights : ((1 / 4 : ℝ≥0) : ℝ≥0∞) = ((3 / 4 : ℝ≥0) : ℝ≥0∞) := by
        simpa only [if_neg hn, if_pos hneg, zero_add] using hd
      have hfinite := ENNReal.coe_inj.mp hweights
      norm_num at hfinite
    · norm_num [hn, hneg] at hd
  subst d
  have hm := congrArg (fun ν : Measure ℝ => ν {a}) h
  change (twoPointSpatialSource 0 (a + 0) (1 / 4) (3 / 4)) {a} =
    (twoPointSpatialSource 0 (-a) (1 / 4) (3 / 4)) {a} at hm
  rw [twoPointSpatialSource_apply_singleton, twoPointSpatialSource_apply_singleton] at hm
  norm_num [ha.ne', ha.ne, if_neg (by linarith : -a ≠ a)] at hm

end MathLibrary.OpticalCoherence
