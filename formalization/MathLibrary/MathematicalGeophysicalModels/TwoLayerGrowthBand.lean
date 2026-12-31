import MathLibrary.MathematicalGeophysicalModels.TwoLayerDispersion
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith

namespace MathLibrary.MathematicalGeophysicalModels

noncomputable section

/-- A growing two-layer normal mode when the planetary vorticity gradient is zero. -/
def twoLayerZeroBetaGrowingMode (F U mean k ℓ : ℝ) (c : ℂ) : Prop :=
  0 < c.im ∧ ∃ v : Fin 2 → ℂ, (v 0 + v 1 ≠ 0 ∨ v 0 - v 1 ≠ 0) ∧
    twoLayerModeEquations (↑(k ^ 2 + ℓ ^ 2 : ℝ)) F 0 U (c - mean) v

/-- The growth-rate expression of the equal-depth model at zero planetary gradient. -/
def twoLayerGrowthRate (F U k ℓ : ℝ) : ℝ :=
  let s : ℝ := k ^ 2 + ℓ ^ 2
  k * |U| * Real.sqrt ((2 * F - s) / (s + 2 * F))

/-- The growth criterion and rate in Theorem 15.2.

Math Workspace anchor: h-49634b8905d3e4ec
-/
theorem twoLayer_zero_beta_growth_band (F U mean k ℓ : ℝ)
    (hF : 0 < F) (hU : U ≠ 0) (hk : 0 < k) :
    let s : ℝ := k ^ 2 + ℓ ^ 2
    ((∃ c, twoLayerZeroBetaGrowingMode F U mean k ℓ c) ↔ 0 < s ∧ s < 2 * F) ∧
      ∀ c, twoLayerZeroBetaGrowingMode F U mean k ℓ c →
        k * c.im = twoLayerGrowthRate F U k ℓ := by
  dsimp only
  set s : ℝ := k ^ 2 + ℓ ^ 2 with hs_def
  set d : ℝ := (2 * F - s) / (s + 2 * F) with hd_def
  have hs : 0 < s := by
    rw [hs_def]
    exact add_pos_of_pos_of_nonneg (pow_pos hk 2) (sq_nonneg ℓ)
  have ht : 0 < s + 2 * F := add_pos hs (mul_pos (by norm_num) hF)
  have hU₂ : 0 < U ^ 2 := sq_pos_of_ne_zero hU
  have hdisp (c : ℂ) :
      (∃ v : Fin 2 → ℂ, (v 0 + v 1 ≠ 0 ∨ v 0 - v 1 ≠ 0) ∧
        twoLayerModeEquations s F 0 U (c - mean) v) ↔
      (c - mean) ^ 2 + ((d * U ^ 2 : ℝ) : ℂ) = 0 := by
    simpa [hs_def, hd_def, pow_two, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_sub]
      using twoLayer_dispersion_iff F 0 U mean k ℓ hF hk c
  have rate (c : ℂ) (hc : twoLayerZeroBetaGrowingMode F U mean k ℓ c) :
      0 < d ∧ c.im = |U| * Real.sqrt d := by
    obtain ⟨hci, hmode⟩ := hc
    set C : ℂ := c - mean with hC_def
    have hCi : C.im = c.im := by simp [hC_def]
    have hpol : C ^ 2 + ((d * U ^ 2 : ℝ) : ℂ) = 0 := (hdisp c).mp hmode
    have hIm := congrArg Complex.im hpol
    simp only [pow_two, Complex.add_im, Complex.mul_im, Complex.ofReal_im, add_zero,
      Complex.zero_im] at hIm
    have hz : (2 * C.im) * C.re = 0 := by linear_combination hIm
    have hre : C.re = 0 := (mul_eq_zero.mp hz).resolve_left
      (mul_ne_zero two_ne_zero (by rw [hCi]; exact hci.ne'))
    have hRe := congrArg Complex.re hpol
    simp only [pow_two, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.zero_re,
      hre, zero_mul, zero_sub, hCi] at hRe
    have him_sq : c.im ^ 2 = d * U ^ 2 := by linear_combination -hRe
    have hd : 0 < d := (mul_pos_iff_of_pos_right hU₂).mp (him_sq ▸ pow_pos hci 2)
    have hroot_sq : (|U| * Real.sqrt d) ^ 2 = d * U ^ 2 := by
      rw [mul_pow, sq_abs, Real.sq_sqrt hd.le, mul_comm]
    exact ⟨hd, (sq_eq_sq₀ hci.le (mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _))).mp
      (him_sq.trans hroot_sq.symm)⟩
  have witness (hd : 0 < d) : ∃ c, twoLayerZeroBetaGrowingMode F U mean k ℓ c := by
    let r : ℝ := |U| * Real.sqrt d
    let c : ℂ := mean + (r : ℂ) * Complex.I
    have hr : 0 < r := mul_pos (abs_pos.mpr hU) (Real.sqrt_pos.mpr hd)
    have hr_sq : r ^ 2 = d * U ^ 2 := by
      dsimp only [r]
      rw [mul_pow, sq_abs, Real.sq_sqrt hd.le, mul_comm]
    have hC : c - (mean : ℂ) = (r : ℂ) * Complex.I := by simp [c]
    refine ⟨c, by simpa [c] using hr, (hdisp c).mpr ?_⟩
    rw [hC, mul_pow, pow_two Complex.I, Complex.I_mul_I, mul_neg_one,
      ← Complex.ofReal_pow, hr_sq, neg_add_cancel]
  constructor
  · constructor
    · rintro ⟨c, hc⟩
      have hd : 0 < d := (rate c hc).1
      rw [hd_def, div_pos_iff_of_pos_right ht] at hd
      exact ⟨hs, sub_pos.mp hd⟩
    · rintro ⟨_, hlt⟩
      exact witness (div_pos (sub_pos.mpr hlt) ht)
  · intro c hc
    change k * c.im = k * |U| * Real.sqrt d
    rw [(rate c hc).2]
    ring

/-- The fastest growing mode in the continuous wavenumber plane has zero cross-flow
wavenumber and the stated along-flow wavenumber and growth rate.

Math Workspace anchor: h-49634b8905d3e4ec
-/
theorem twoLayer_zero_beta_fastest (F U mean : ℝ) (hF : 0 < F) (hU : U ≠ 0) :
    let a : ℝ := Real.sqrt 2 - 1
    let b : ℝ := 2 * F
    let kMax : ℝ := Real.sqrt (b * a)
    let σMax : ℝ := |U| * Real.sqrt b * a
    0 < kMax ∧ kMax ^ 2 = b * a ∧
    (∃ c, twoLayerZeroBetaGrowingMode F U mean kMax 0 c) ∧
    twoLayerGrowthRate F U kMax 0 = σMax ∧
    ∀ (k ℓ : ℝ) (c : ℂ), 0 < k → twoLayerZeroBetaGrowingMode F U mean k ℓ c →
      k * c.im ≤ σMax := by
  dsimp only
  set a : ℝ := Real.sqrt 2 - 1 with ha_def
  set b : ℝ := 2 * F with hb_def
  set kMax : ℝ := Real.sqrt (b * a) with hk_def
  set σMax : ℝ := |U| * Real.sqrt b * a with hσ_def
  have hb : 0 < b := mul_pos (by norm_num) hF
  have ha : 0 < a := sub_pos.mpr ((Real.lt_sqrt (by norm_num : 0 ≤ (1 : ℝ))).mpr (by norm_num))
  have ha₁ : a < 1 := by
    have h : Real.sqrt 2 < 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    rw [ha_def]
    linarith
  have ha₂ : a ^ 2 + 2 * a = 1 := by
    rw [ha_def]
    nlinarith [Real.sq_sqrt (by norm_num : 0 ≤ (2 : ℝ))]
  have hk : 0 < kMax := Real.sqrt_pos.mpr (mul_pos hb ha)
  have hk₂ : kMax ^ 2 = b * a := Real.sq_sqrt (mul_nonneg hb.le ha.le)
  have hσ : 0 ≤ σMax := mul_nonneg (mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)) ha.le
  have hσ₂ : σMax ^ 2 = U ^ 2 * b * a ^ 2 := by
    rw [hσ_def, mul_pow, mul_pow, sq_abs, Real.sq_sqrt hb.le]
  have normalize (s : ℝ) (hs : 0 < s) :
      s * ((b - s) / (s + b)) = b * ((s / b) * (1 - s / b) / (1 + s / b)) := by
    have hsb : (s + b) ≠ 0 := (add_pos hs hb).ne'
    have hden : 1 + s / b ≠ 0 := (add_pos one_pos (div_pos hs hb)).ne'
    field_simp [hb.ne', hsb, hden]
    ring
  have extremal (x : ℝ) (hx : 0 ≤ x) : x * (1 - x) / (1 + x) ≤ a ^ 2 := by
    apply (div_le_iff₀ (add_pos_of_pos_of_nonneg one_pos hx)).mpr
    calc
      x * (1 - x) ≤ x * (1 - x) + (x - a) ^ 2 := le_add_of_nonneg_right (sq_nonneg _)
      _ = a ^ 2 * (1 + x) := by linear_combination -x * ha₂
  have ha_best : a * (1 - a) / (1 + a) = a ^ 2 := by
    apply (div_eq_iff (add_pos one_pos ha).ne').mpr
    linear_combination -a * ha₂
  have rate_sq (k ℓ : ℝ) (hband : k ^ 2 + ℓ ^ 2 < b) :
      twoLayerGrowthRate F U k ℓ ^ 2 =
        k ^ 2 * U ^ 2 * ((b - (k ^ 2 + ℓ ^ 2)) / (k ^ 2 + ℓ ^ 2 + b)) := by
    have hd : 0 ≤ (b - (k ^ 2 + ℓ ^ 2)) / (k ^ 2 + ℓ ^ 2 + b) :=
      div_nonneg (sub_nonneg.mpr hband.le) (add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) hb.le)
    change (k * |U| * Real.sqrt ((b - (k ^ 2 + ℓ ^ 2)) / (k ^ 2 + ℓ ^ 2 + b))) ^ 2 = _
    rw [mul_pow, mul_pow, sq_abs, Real.sq_sqrt hd]
  have hk_lt : kMax ^ 2 + (0 : ℝ) ^ 2 < b := by
    rw [zero_pow two_ne_zero, add_zero, hk₂]
    simpa only [mul_one] using mul_lt_mul_of_pos_left ha₁ hb
  have hMaxExists : ∃ c, twoLayerZeroBetaGrowingMode F U mean kMax 0 c :=
    (twoLayer_zero_beta_growth_band F U mean kMax 0 hF hU hk).1.mpr
      ⟨add_pos_of_pos_of_nonneg (pow_pos hk 2) (sq_nonneg _), hk_lt⟩
  refine ⟨hk, hk₂, hMaxExists, ?_, ?_⟩
  · have hMaxProduct : kMax ^ 2 * ((b - kMax ^ 2) / (kMax ^ 2 + b)) = b * a ^ 2 := by
      rw [normalize _ (pow_pos hk 2), hk₂, mul_div_cancel_left₀ _ hb.ne', ha_best]
    have hrate : 0 ≤ twoLayerGrowthRate F U kMax 0 :=
      mul_nonneg (mul_nonneg hk.le (abs_nonneg _)) (Real.sqrt_nonneg _)
    apply (sq_eq_sq₀ hrate hσ).mp
    rw [rate_sq kMax 0 hk_lt, zero_pow two_ne_zero, add_zero, hσ₂]
    calc
      kMax ^ 2 * U ^ 2 * ((b - kMax ^ 2) / (kMax ^ 2 + b)) =
          U ^ 2 * (kMax ^ 2 * ((b - kMax ^ 2) / (kMax ^ 2 + b))) := by ring
      _ = U ^ 2 * b * a ^ 2 := by
        rw [hMaxProduct]
        ring
  · intro k ℓ c hkpos hc
    have hband := twoLayer_zero_beta_growth_band F U mean k ℓ hF hU hkpos
    have ⟨hs, hslt⟩ := hband.1.mp ⟨c, hc⟩
    let s : ℝ := k ^ 2 + ℓ ^ 2
    let d : ℝ := (b - s) / (s + b)
    have hd : 0 ≤ d := div_nonneg (sub_nonneg.mpr hslt.le) (add_nonneg hs.le hb.le)
    have hsd : s * d ≤ b * a ^ 2 := by
      change s * ((b - s) / (s + b)) ≤ b * a ^ 2
      rw [normalize s hs]
      exact mul_le_mul_of_nonneg_left (extremal (s / b) (div_nonneg hs.le hb.le)) hb.le
    have hk_le : k ^ 2 ≤ s := le_add_of_nonneg_right (sq_nonneg ℓ)
    have hrate : 0 ≤ twoLayerGrowthRate F U k ℓ :=
      mul_nonneg (mul_nonneg hkpos.le (abs_nonneg _)) (Real.sqrt_nonneg _)
    rw [hband.2 c hc]
    apply (sq_le_sq₀ hrate hσ).mp
    calc
      twoLayerGrowthRate F U k ℓ ^ 2 = k ^ 2 * U ^ 2 * d := rate_sq k ℓ hslt
      _ ≤ s * U ^ 2 * d := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hk_le (sq_nonneg U)) hd
      _ = U ^ 2 * (s * d) := by ring
      _ ≤ U ^ 2 * (b * a ^ 2) := mul_le_mul_of_nonneg_left hsd (sq_nonneg U)
      _ = σMax ^ 2 := by
        rw [hσ₂]
        ring

end

end MathLibrary.MathematicalGeophysicalModels
