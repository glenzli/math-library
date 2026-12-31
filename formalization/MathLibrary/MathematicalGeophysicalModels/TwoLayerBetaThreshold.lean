import MathLibrary.MathematicalGeophysicalModels.TwoLayerGrowthBand

namespace MathLibrary.MathematicalGeophysicalModels

/-- A growing normal mode in the model with a planetary vorticity gradient. -/
def twoLayerGrowingMode (F β U mean k ℓ : ℝ) (c : ℂ) : Prop :=
  0 < c.im ∧ ∃ v : Fin 2 → ℂ, (v 0 + v 1 ≠ 0 ∨ v 0 - v 1 ≠ 0) ∧
    twoLayerModeEquations (↑(k ^ 2 + ℓ ^ 2 : ℝ)) F β U (c - mean) v

/-- The shifted quadratic has a root with positive imaginary part exactly when its
real constant term is positive. -/
theorem twoLayer_exists_pos_im_shifted_square (M q : ℝ) :
    (∃ c : ℂ, 0 < c.im ∧ (c - M) ^ 2 + (q : ℂ) = 0) ↔ 0 < q := by
  constructor
  · rintro ⟨c, hc, hroot⟩
    set z : ℂ := c - M with hz_def
    have hzi : z.im = c.im := by simp [hz_def]
    have hi := congrArg Complex.im hroot
    simp only [pow_two, Complex.add_im, Complex.mul_im, Complex.ofReal_im, add_zero,
      Complex.zero_im] at hi
    have hzi₀ : z.im ≠ 0 := by rw [hzi]; exact hc.ne'
    have hzero : (2 * z.im) * z.re = 0 := by linear_combination hi
    have hzr : z.re = 0 := (mul_eq_zero.mp hzero).resolve_left (mul_ne_zero two_ne_zero hzi₀)
    have hr := congrArg Complex.re hroot
    simp only [pow_two, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
      Complex.zero_re, hzr, zero_mul, zero_sub, hzi] at hr
    have hsquare : q = c.im ^ 2 := by linear_combination hr
    rw [hsquare]
    exact pow_pos hc 2
  · intro hq
    let z : ℂ := (Real.sqrt q : ℝ) * Complex.I
    have hz : z ^ 2 + (q : ℂ) = 0 := by
      rw [show z = (Real.sqrt q : ℝ) * Complex.I from rfl, mul_pow, pow_two Complex.I,
        Complex.I_mul_I, mul_neg_one, ← Complex.ofReal_pow, Real.sq_sqrt hq.le, neg_add_cancel]
    refine ⟨(M : ℂ) + z, ?_, ?_⟩
    · simpa [z] using Real.sqrt_pos.mpr hq
    · simpa only [add_sub_cancel_left] using hz

/-- Multiplying the completed-square sign by the positive denominator gives the
polynomial growth test for each allowable wavenumber. -/
theorem twoLayer_beta_growth_polynomial (F β U mean k ℓ : ℝ) (hF : 0 < F) (hk : 0 < k) :
    let s : ℝ := k ^ 2 + ℓ ^ 2
    (∃ c, twoLayerGrowingMode F β U mean k ℓ c) ↔
      β ^ 2 * F ^ 2 < s ^ 2 * (4 * F ^ 2 - s ^ 2) * U ^ 2 := by
  dsimp only
  set s : ℝ := k ^ 2 + ℓ ^ 2 with hs_def
  have hs : 0 < s := by
    rw [hs_def]
    exact add_pos_of_pos_of_nonneg (pow_pos hk 2) (sq_nonneg ℓ)
  let t : ℝ := s + 2 * F
  have ht : 0 < t := add_pos hs (mul_pos (by norm_num) hF)
  let A : ℝ := β / s
  let B : ℝ := β / t
  let D : ℝ := (2 * F - s) / t
  let M : ℝ := mean - (A + B) / 2
  let q : ℝ := D * U ^ 2 - ((A - B) / 2) ^ 2
  have hdisp (c : ℂ) :
      twoLayerGrowingMode F β U mean k ℓ c ↔
        0 < c.im ∧ (c - M) ^ 2 + (q : ℂ) = 0 := by
    unfold twoLayerGrowingMode
    have h := twoLayer_dispersion_iff F β U mean k ℓ hF hk c
    change (_ ↔
      (c - mean + β / (s : ℂ)) * (c - mean + β / ((s : ℂ) + 2 * F)) +
        (2 * (F : ℂ) - s) / ((s : ℂ) + 2 * F) * (U : ℂ) ^ 2 = 0) at h
    have hscalar :
        (c - mean + β / (s : ℂ)) * (c - mean + β / ((s : ℂ) + 2 * F)) +
          (2 * (F : ℂ) - s) / ((s : ℂ) + 2 * F) * (U : ℂ) ^ 2 =
        (c - M) ^ 2 + (q : ℂ) := by
      dsimp only [M, q, A, B, D, t]
      push_cast
      ring
    rw [h, hscalar]
  simp only [hdisp, twoLayer_exists_pos_im_shifted_square]
  have hfactor : (s * t) ^ 2 * q = s ^ 2 * (4 * F ^ 2 - s ^ 2) * U ^ 2 - β ^ 2 * F ^ 2 := by
    dsimp only [q, D, A, B]
    field_simp [hs.ne', ht.ne']
    dsimp only [t]
    ring
  have hst : 0 < (s * t) ^ 2 := pow_pos (mul_pos hs ht) 2
  have hq : 0 < q ↔ 0 < (s * t) ^ 2 * q := (mul_pos_iff_of_pos_left hst).symm
  rw [hq, hfactor, sub_pos]

/-- The fixed-wavenumber criterion for exponential growth in Theorem 16.1.

Math Workspace anchor: h-309cf983d1ace644
-/
theorem twoLayer_beta_fixed_growth_iff (F β U mean k ℓ : ℝ) (hF : 0 < F) (hk : 0 < k) :
    let s : ℝ := k ^ 2 + ℓ ^ 2
    (∃ c, twoLayerGrowingMode F β U mean k ℓ c) ↔
      0 < s ∧ s < 2 * F ∧ β ^ 2 * F ^ 2 / (s ^ 2 * (4 * F ^ 2 - s ^ 2)) < U ^ 2 := by
  dsimp only
  set s : ℝ := k ^ 2 + ℓ ^ 2 with hs_def
  have hs : 0 < s := by
    rw [hs_def]
    exact add_pos_of_pos_of_nonneg (pow_pos hk 2) (sq_nonneg ℓ)
  have hb : 0 < 2 * F := mul_pos (by norm_num) hF
  have criterion : (∃ c, twoLayerGrowingMode F β U mean k ℓ c) ↔
      β ^ 2 * F ^ 2 < s ^ 2 * (4 * F ^ 2 - s ^ 2) * U ^ 2 :=
    twoLayer_beta_growth_polynomial F β U mean k ℓ hF hk
  rw [criterion]
  have gap (hlt : s < 2 * F) : 0 < 4 * F ^ 2 - s ^ 2 := by
    have hsq := (sq_lt_sq₀ hs.le hb.le).mpr hlt
    nlinarith
  constructor
  · intro h
    have hp : 0 < s ^ 2 * (4 * F ^ 2 - s ^ 2) * U ^ 2 :=
      (mul_nonneg (sq_nonneg _) (sq_nonneg _)).trans_lt h
    have hgap : 0 < 4 * F ^ 2 - s ^ 2 := by
      by_contra! hgap
      exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hgap) (sq_nonneg _))) hp
    have hsq : s ^ 2 < (2 * F) ^ 2 := by nlinarith
    have hlt := (sq_lt_sq₀ hs.le hb.le).mp hsq
    refine ⟨hs, hlt, (div_lt_iff₀ (mul_pos (pow_pos hs 2) (gap hlt))).mpr ?_⟩
    simpa only [mul_comm (U ^ 2) (s ^ 2 * (4 * F ^ 2 - s ^ 2))] using h
  · rintro ⟨_, hlt, h⟩
    simpa only [mul_comm (U ^ 2) (s ^ 2 * (4 * F ^ 2 - s ^ 2))] using
      (div_lt_iff₀ (mul_pos (pow_pos hs 2) (gap hlt))).mp h

/-- The continuous-wavenumber threshold expressed as a comparison of squares. -/
theorem twoLayer_beta_threshold_square (F β U : ℝ) (hF : 0 < F) :
    β ^ 2 * F ^ 2 < 4 * F ^ 4 * U ^ 2 ↔ |β| / (2 * F) < |U| := by
  have hb : 0 < 2 * F := mul_pos (by norm_num) hF
  have hleft : |β| ^ 2 * F ^ 2 = β ^ 2 * F ^ 2 := by rw [sq_abs]
  have hright : (2 * F * |U|) ^ 2 * F ^ 2 = 4 * F ^ 4 * U ^ 2 := by
    rw [mul_pow, sq_abs]
    ring
  rw [← hleft, ← hright, mul_lt_mul_iff_left₀ (pow_pos hF 2),
    sq_lt_sq₀ (abs_nonneg _) (mul_nonneg hb.le (abs_nonneg _)),
    div_lt_iff₀ hb, mul_comm |U| (2 * F)]

/-- The continuous wavenumber plane has a growing mode exactly above the stated threshold.

Math Workspace anchor: h-309cf983d1ace644
-/
theorem twoLayer_beta_continuous_growth_iff (F β U mean : ℝ) (hF : 0 < F) :
    (∃ (k ℓ : ℝ) (c : ℂ), 0 < k ∧ twoLayerGrowingMode F β U mean k ℓ c) ↔
      |β| / (2 * F) < |U| := by
  rw [← twoLayer_beta_threshold_square F β U hF]
  constructor
  · rintro ⟨k, ℓ, c, hk, hc⟩
    set s : ℝ := k ^ 2 + ℓ ^ 2
    have hmode : β ^ 2 * F ^ 2 < s ^ 2 * (4 * F ^ 2 - s ^ 2) * U ^ 2 :=
      (twoLayer_beta_growth_polynomial F β U mean k ℓ hF hk).mp ⟨c, hc⟩
    have hbound : s ^ 2 * (4 * F ^ 2 - s ^ 2) ≤ 4 * F ^ 4 := by
      nlinarith [sq_nonneg (s ^ 2 - 2 * F ^ 2)]
    exact hmode.trans_le (mul_le_mul_of_nonneg_right hbound (sq_nonneg U))
  · intro hthreshold
    let sMax : ℝ := F * Real.sqrt 2
    let kMax : ℝ := Real.sqrt sMax
    have hsMax : 0 < sMax := mul_pos hF (Real.sqrt_pos.mpr (by norm_num))
    have hkMax : 0 < kMax := Real.sqrt_pos.mpr hsMax
    have hkMax₂ : kMax ^ 2 = sMax := Real.sq_sqrt hsMax.le
    have hsMax₂ : sMax ^ 2 = 2 * F ^ 2 := by
      dsimp only [sMax]
      rw [mul_pow, Real.sq_sqrt (by norm_num : 0 ≤ (2 : ℝ)), mul_comm]
    have hmax : sMax ^ 2 * (4 * F ^ 2 - sMax ^ 2) = 4 * F ^ 4 := by
      rw [hsMax₂]
      ring
    have hmode : ∃ c, twoLayerGrowingMode F β U mean kMax 0 c := by
      apply (twoLayer_beta_growth_polynomial F β U mean kMax 0 hF hkMax).mpr
      rw [zero_pow two_ne_zero, add_zero, hkMax₂, hmax]
      exact hthreshold
    obtain ⟨c, hc⟩ := hmode
    exact ⟨kMax, 0, c, hkMax, hc⟩

/-- Above the continuous threshold, the two exact endpoints of the growth band.

Math Workspace anchor: h-309cf983d1ace644
-/
theorem twoLayer_beta_growth_interval (F β U mean k ℓ : ℝ) (hF : 0 < F) (hk : 0 < k)
    (hthreshold : |β| / (2 * F) < |U|) :
    let s : ℝ := k ^ 2 + ℓ ^ 2
    let radius := Real.sqrt (4 * F ^ 4 - β ^ 2 * F ^ 2 / U ^ 2)
    (∃ c, twoLayerGrowingMode F β U mean k ℓ c) ↔
      2 * F ^ 2 - radius < s ^ 2 ∧ s ^ 2 < 2 * F ^ 2 + radius := by
  dsimp only
  set s : ℝ := k ^ 2 + ℓ ^ 2
  set D : ℝ := 4 * F ^ 4 - β ^ 2 * F ^ 2 / U ^ 2 with hD_def
  have hU : U ≠ 0 := by
    intro hU
    rw [hU, abs_zero] at hthreshold
    exact (not_lt_of_ge (div_nonneg (abs_nonneg _) (mul_nonneg (by norm_num) hF.le))) hthreshold
  have hU₂ : 0 < U ^ 2 := sq_pos_of_ne_zero hU
  have hD : 0 < D := sub_pos.mpr ((div_lt_iff₀ hU₂).mpr
    ((twoLayer_beta_threshold_square F β U hF).mpr hthreshold))
  have hpoly : (∃ c, twoLayerGrowingMode F β U mean k ℓ c) ↔
      β ^ 2 * F ^ 2 < s ^ 2 * (4 * F ^ 2 - s ^ 2) * U ^ 2 :=
    twoLayer_beta_growth_polynomial F β U mean k ℓ hF hk
  have hdiff : 4 * F ^ 4 - s ^ 2 * (4 * F ^ 2 - s ^ 2) = (s ^ 2 - 2 * F ^ 2) ^ 2 := by ring
  have hsq : (s ^ 2 - 2 * F ^ 2) ^ 2 < D ↔ |s ^ 2 - 2 * F ^ 2| < Real.sqrt D := by
    calc
      (s ^ 2 - 2 * F ^ 2) ^ 2 < D ↔ |s ^ 2 - 2 * F ^ 2| ^ 2 < (Real.sqrt D) ^ 2 := by
        rw [sq_abs, Real.sq_sqrt hD.le]
      _ ↔ |s ^ 2 - 2 * F ^ 2| < Real.sqrt D := sq_lt_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)
  rw [hpoly, ← div_lt_iff₀ hU₂, ← sub_lt_sub_iff_left (4 * F ^ 4), hdiff, ← hD_def, hsq, abs_lt]
  constructor <;> rintro ⟨hl, hu⟩ <;> constructor <;> linarith

end MathLibrary.MathematicalGeophysicalModels
