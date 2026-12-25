import MathLibrary.Probability.Estimation.ProportionEstimators

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory

namespace MathLibrary.Probability.Estimation

noncomputable section

/-- The exact smoothed minus raw risk, with a positive denominator for nonempty samples. -/
theorem proportion_risk_difference {p : ℝ≥0} (hp : p ≤ 1) {n : ℕ} (hn : 0 < n) :
    let law := bernoulliCountLaw hp n
    estimatorMSE law (smoothedProportion n) (p : ℝ) - estimatorMSE law (rawProportion n) (p : ℝ) =
      ((2 * (n : ℝ) + 1) * (1 - 2 * (p : ℝ)) ^ 2 - ((n : ℝ) + 1)) /
        ((n : ℝ) * ((n : ℝ) + 2) ^ 2) := by
  dsimp only
  rw [(smoothedProportion_risk hp n).2.2, (rawProportion_risk hp hn).2.2]
  have hN : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  field_simp
  ring

/-- At positive sample sizes the crossover interval has two distinct interior endpoints. -/
theorem proportion_threshold_in_unit_interval {n : ℕ} (hn : 0 < n) :
    let d := Real.sqrt (((n : ℝ) + 1) / (2 * (n : ℝ) + 1))
    0 < d ∧ d < 1 := by
  dsimp only
  have hN : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hden : 0 < 2 * (n : ℝ) + 1 := by positivity
  have hpos : 0 < ((n : ℝ) + 1) / (2 * (n : ℝ) + 1) := by positivity
  refine ⟨Real.sqrt_pos.2 hpos, (Real.sqrt_lt hpos.le (by norm_num)).mpr ?_⟩
  rw [one_pow, div_lt_iff₀ hden, one_mul]
  linarith

/-- The three risk comparisons form the central open interval, its boundary and its exterior. -/
theorem proportion_risk_regions {p : ℝ≥0} (hp : p ≤ 1) {n : ℕ} (hn : 0 < n) :
    let law := bernoulliCountLaw hp n
    let raw := estimatorMSE law (rawProportion n) (p : ℝ)
    let smooth := estimatorMSE law (smoothedProportion n) (p : ℝ)
    let d := Real.sqrt (((n : ℝ) + 1) / (2 * (n : ℝ) + 1))
    let lower := (1 - d) / 2
    let upper := (1 + d) / 2
    (smooth < raw ↔ lower < (p : ℝ) ∧ (p : ℝ) < upper) ∧
      (smooth = raw ↔ (p : ℝ) = lower ∨ (p : ℝ) = upper) ∧
      (raw < smooth ↔ (p : ℝ) < lower ∨ upper < (p : ℝ)) := by
  dsimp only
  let law := bernoulliCountLaw hp n
  let raw := estimatorMSE law (rawProportion n) (p : ℝ)
  let smooth := estimatorMSE law (smoothedProportion n) (p : ℝ)
  let factor : ℝ := 2 * (n : ℝ) + 1
  let den : ℝ := (n : ℝ) * ((n : ℝ) + 2) ^ 2
  let c : ℝ := ((n : ℝ) + 1) / factor
  let d := Real.sqrt c
  let lower := (1 - d) / 2
  let upper := (1 + d) / 2
  let t := 1 - 2 * (p : ℝ)
  have hf : 0 < factor := by dsimp [factor]; positivity
  have hden : 0 < den := by dsimp [den]; positivity
  have hc : 0 < c := by dsimp [c, factor]; positivity
  have hd : 0 ≤ d := Real.sqrt_nonneg _
  have hs : d ^ 2 = c := Real.sq_sqrt hc.le
  have hdiff : smooth - raw = (factor * t ^ 2 - ((n : ℝ) + 1)) / den :=
    proportion_risk_difference hp hn
  have hlt : smooth < raw ↔ |t| < d := by
    rw [← sub_neg, hdiff, div_lt_iff₀ hden, zero_mul, sub_neg, mul_comm factor,
      ← lt_div_iff₀ hf]
    change t ^ 2 < c ↔ _
    rw [← hs, ← sq_abs t, sq_lt_sq₀ (abs_nonneg t) hd]
  have heq : smooth = raw ↔ |t| = d := by
    rw [← sub_eq_zero, hdiff, div_eq_zero_iff, or_iff_left hden.ne', sub_eq_zero,
      mul_comm factor, ← eq_div_iff hf.ne']
    change t ^ 2 = c ↔ _
    rw [← hs, sq_eq_sq_iff_abs_eq_abs, abs_of_nonneg hd]
  have hcentral : smooth < raw ↔ lower < (p : ℝ) ∧ (p : ℝ) < upper := by
    rw [hlt, abs_lt]
    dsimp [t, lower, upper]
    constructor <;> rintro ⟨ha,hb⟩ <;> constructor <;> linarith
  have hboundary : smooth = raw ↔ (p : ℝ) = lower ∨ (p : ℝ) = upper := by
    rw [heq]
    by_cases ht : 0 ≤ t
    · rw [abs_of_nonneg ht]
      dsimp [t, lower, upper] at *
      constructor
      · intro e
        left
        linarith
      · rintro (e | e) <;> linarith
    · rw [abs_of_neg (lt_of_not_ge ht)]
      dsimp [t, lower, upper] at *
      constructor
      · intro e
        right
        linarith
      · rintro (e | e) <;> linarith
  have houtside : raw < smooth ↔ (p : ℝ) < lower ∨ upper < (p : ℝ) := by
    rw [← not_le, le_iff_lt_or_eq, hcentral, hboundary]
    have hlu : lower ≤ upper := by dsimp [lower, upper]; linarith
    constructor
    · intro hn'
      by_cases hl : (p : ℝ) < lower
      · exact Or.inl hl
      · right
        by_contra! hu
        exact hn' (by
          rcases eq_or_lt_of_le (not_lt.mp hl) with he | he
          · exact Or.inr (Or.inl he.symm)
          · rcases eq_or_lt_of_le hu with hu' | hu'
            · exact Or.inr (Or.inr hu')
            · exact Or.inl ⟨he, hu'⟩)
    · rintro (he | he) hn'
      · rcases hn' with h | h
        · linarith [h.1]
        · rcases h with h | h <;> linarith
      · rcases hn' with h | h
        · linarith [h.2]
        · rcases h with h | h <;> linarith
  exact ⟨hcentral,hboundary,houtside⟩

/-- The shrinkage family around one half when four observations are taken. -/
def fourShrinkProportion (a : ℝ) (k : Fin 5) : ℝ := a * rawProportion 4 k + (1 - a) / 2

theorem fourShrinkProportion_bias_and_variance {p : ℝ≥0} (hp : p ≤ 1) (a : ℝ) :
    estimatorBias (bernoulliCountLaw hp 4) (fourShrinkProportion a) (p : ℝ) =
      (1 - a) * (1/2 - (p : ℝ)) ∧
      Var[fourShrinkProportion a; bernoulliCountLaw hp 4] =
        a ^ 2 / 4 * ((p : ℝ) * (1 - (p : ℝ))) := by
  have hT : fourShrinkProportion a = fun k => (a/4) * (k.val : ℝ) + (1 - a)/2 := by
    funext k
    norm_num [fourShrinkProportion, rawProportion]
    ring
  obtain ⟨hm, hv⟩ := binomial_affine_moments hp 4 (a/4) ((1 - a)/2)
  dsimp only at hm hv
  rw [← hT] at hm hv
  constructor
  · rw [estimatorBias, hm]
    norm_num
    ring
  · rw [hv]
    norm_num
    ring

theorem fourShrinkProportion_risk {p : ℝ≥0} (hp : p ≤ 1) (a : ℝ) :
    estimatorMSE (bernoulliCountLaw hp 4) (fourShrinkProportion a) (p : ℝ) =
      a ^ 2 / 4 * ((p : ℝ) * (1 - (p : ℝ))) + (1 - a) ^ 2 * ((p : ℝ) - 1/2) ^ 2 := by
  obtain ⟨hb, hv⟩ := fourShrinkProportion_bias_and_variance hp a
  rw [estimatorMSE_eq_variance_add_bias_sq _ _ _ MemLp.of_discrete, hb, hv]
  ring

/-- The attainable risks as the success probability ranges over the unit interval. -/
def fourShrinkRiskValues (a : ℝ) : Set ℝ :=
  Set.range fun p : {p : ℝ≥0 // p ≤ 1} =>
    estimatorMSE (bernoulliCountLaw p.property 4) (fourShrinkProportion a) (p.val : ℝ)

private theorem half_le_one : (1/2 : ℝ≥0) ≤ 1 := by
  change (1/2 : ℝ) ≤ 1
  norm_num

/-- The worst case is attained at the center or the boundary, as witnessed by their risks. -/
theorem fourShrinkProportion_worst (a : ℝ) :
    IsGreatest (fourShrinkRiskValues a) (max (a ^ 2 / 16) ((1 - a) ^ 2 / 4)) := by
  let A : ℝ := a ^ 2 / 16
  let B : ℝ := (1 - a) ^ 2 / 4
  constructor
  · by_cases h : A ≤ B
    · rw [max_eq_right h]
      refine ⟨⟨0, by norm_num⟩, ?_⟩
      change estimatorMSE (bernoulliCountLaw (p := 0) (by norm_num) 4) (fourShrinkProportion a) ((0 : ℝ≥0) : ℝ) = B
      rw [fourShrinkProportion_risk]
      norm_num [B]
      ring
    · rw [max_eq_left (le_of_not_ge h)]
      refine ⟨⟨1/2, half_le_one⟩, ?_⟩
      change estimatorMSE (bernoulliCountLaw half_le_one 4) (fourShrinkProportion a) ((1/2 : ℝ≥0) : ℝ) = A
      rw [fourShrinkProportion_risk]
      norm_num [A]
      ring
  · rintro _ ⟨p, rfl⟩
    let v : ℝ := p.val
    let w : ℝ := 4 * v * (1 - v)
    have hv0 : 0 ≤ v := p.val.coe_nonneg
    have hv1 : v ≤ 1 := by exact_mod_cast p.property
    have hw0 : 0 ≤ w := mul_nonneg (mul_nonneg (by norm_num) hv0) (sub_nonneg.mpr hv1)
    have hw1 : w ≤ 1 := by dsimp [w]; nlinarith [sq_nonneg (v - 1/2)]
    change estimatorMSE (bernoulliCountLaw p.property 4) (fourShrinkProportion a) v ≤ max A B
    rw [fourShrinkProportion_risk]
    calc
      _ = w * A + (1 - w) * B := by dsimp [w,A,B,v]; ring
      _ ≤ w * max A B + (1 - w) * max A B := add_le_add
        (mul_le_mul_of_nonneg_left (le_max_left _ _) hw0)
        (mul_le_mul_of_nonneg_left (le_max_right _ _) (sub_nonneg.mpr hw1))
      _ = max A B := by ring

/-- The exact worst risk is minimized uniquely by two thirds, which is in the allowed interval. -/
theorem fourShrinkProportion_minimax (a : ℝ) :
    let worst := max (a ^ 2 / 16) ((1 - a) ^ 2 / 4)
    1 / 36 ≤ worst ∧ (worst = 1 / 36 ↔ a = 2 / 3) := by
  dsimp only
  have hlt (h : a < 2 / 3) : (1 / 36 : ℝ) < (1 - a) ^ 2 / 4 := by
    nlinarith [mul_pos (sub_pos.mpr h) (show 0 < 4 / 3 - a by linarith)]
  have hgt (h : 2 / 3 < a) : (1 / 36 : ℝ) < a ^ 2 / 16 := by
    nlinarith [mul_pos (sub_pos.mpr h) (show 0 < a + 2 / 3 by linarith)]
  have he (h : a = 2 / 3) : max (a ^ 2 / 16) ((1 - a) ^ 2 / 4) = 1 / 36 := by
    rw [h]
    norm_num
  constructor
  · rcases lt_trichotomy a (2 / 3) with h | h | h
    · exact (hlt h).le.trans (le_max_right _ _)
    · exact (he h).ge
    · exact (hgt h).le.trans (le_max_left _ _)
  · refine ⟨?_,he⟩
    intro h
    rcases lt_trichotomy a (2 / 3) with hl | he' | hg
    · exact False.elim (not_lt_of_ge h.le ((hlt hl).trans_le (le_max_right _ _)))
    · exact he'
    · exact False.elim (not_lt_of_ge h.le ((hgt hg).trans_le (le_max_left _ _)))

/-- At the minimizing weight, the shrinkage statistic is the four-observation smoothed rule. -/
theorem fourShrinkProportion_at_optimum : fourShrinkProportion (2/3) = smoothedProportion 4 := by
  funext k
  norm_num [fourShrinkProportion, rawProportion, smoothedProportion]
  ring

end

end MathLibrary.Probability.Estimation
