import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.NumberTheory.Real.Irrational

/-! # Rational bisection and the cut for the square root of two -/

open Filter Set
open scoped Topology

namespace MathLibrary.Analysis

private def bisectSqrtTwo (p : ℚ × ℚ) : ℚ × ℚ :=
  let m := (p.1 + p.2) / 2
  if m ^ 2 < 2 then (m, p.2) else (p.1, m)

/-- The rational endpoints after `n` bisections, starting from `[1, 2]`. -/
def sqrtTwoBisect : ℕ → ℚ × ℚ
  | 0 => (1, 2)
  | n + 1 => bisectSqrtTwo (sqrtTwoBisect n)

private theorem rat_sq_ne_two_of_nonneg {q : ℚ} (hq : 0 ≤ q) : q ^ 2 ≠ 2 := by
  intro h
  have hs : (q : ℝ) ^ 2 = 2 := by exact_mod_cast h
  have hq' : (0 : ℝ) ≤ q := by exact_mod_cast hq
  have he : Real.sqrt 2 = (q : ℝ) := by rw [← hs, Real.sqrt_sq hq']
  exact irrational_sqrt_two.ne_rat q he

/-- All intervals keep the square root bracketed, stay inside `[1, 2]`,
and have the prescribed dyadic length. -/
theorem sqrtTwoBisect_invariants (n : ℕ) :
    let p := sqrtTwoBisect n
    1 ≤ p.1 ∧ p.1 ^ 2 < 2 ∧ 2 < p.2 ^ 2 ∧ p.2 ≤ 2 ∧ p.1 < p.2 ∧
      p.2 - p.1 = 1 / 2 ^ n := by
  induction n with
  | zero => norm_num [sqrtTwoBisect]
  | succ n ih =>
      dsimp only at ih
      obtain ⟨hone, hlo, hhi, htwo, hlt, hwidth⟩ := ih
      let l := (sqrtTwoBisect n).1
      let u := (sqrtTwoBisect n).2
      let m := (l + u) / 2
      have hmlo : l < m := by dsimp [m]; linarith
      have hmhi : m < u := by dsimp [m]; linarith
      have hmnn : 0 ≤ m := by linarith
      have hwidth' : (1 : ℚ) / 2 ^ (n + 1) = (u - l) / 2 := by
        rw [pow_succ, ← div_div, hwidth]
      by_cases hm : m ^ 2 < 2
      · have hs : sqrtTwoBisect (n + 1) = (m, u) := by
          change (if m ^ 2 < 2 then (m, u) else (l, m)) = (m, u)
          rw [if_pos hm]
        rw [hs]
        exact ⟨hone.trans hmlo.le, hm, hhi, htwo, hmhi,
          by rw [hwidth']; dsimp [m]; ring⟩
      · have hs : sqrtTwoBisect (n + 1) = (l, m) := by
          change (if m ^ 2 < 2 then (m, u) else (l, m)) = (l, m)
          rw [if_neg hm]
        have hm' : 2 < m ^ 2 := lt_of_le_of_ne (le_of_not_gt hm) (rat_sq_ne_two_of_nonneg hmnn).symm
        rw [hs]
        exact ⟨hone, hlo, hm', hmhi.le.trans htwo, hmlo,
          by rw [hwidth']; dsimp [m]; ring⟩

/-- Each rational interval is contained in the preceding one. -/
theorem sqrtTwoBisect_nested (n : ℕ) :
    (sqrtTwoBisect n).1 ≤ (sqrtTwoBisect (n + 1)).1 ∧
      (sqrtTwoBisect (n + 1)).2 ≤ (sqrtTwoBisect n).2 := by
  have hp := (sqrtTwoBisect_invariants n).2.2.2.2.1
  rw [sqrtTwoBisect]
  dsimp only [bisectSqrtTwo]
  split <;> constructor <;> dsimp only <;> linarith

theorem sqrtTwoBisect_initial_intervals :
    sqrtTwoBisect 0 = (1, 2) ∧ sqrtTwoBisect 1 = (1, 3 / 2) ∧
      sqrtTwoBisect 2 = (5 / 4, 3 / 2) ∧ sqrtTwoBisect 3 = (11 / 8, 3 / 2) := by
  norm_num [sqrtTwoBisect, bisectSqrtTwo]

/-- In the textbook's one-based numbering, interval `n+1` has length at most `1/(n+1)`. -/
theorem sqrtTwoBisect_width_le (n : ℕ) :
    (sqrtTwoBisect n).2 - (sqrtTwoBisect n).1 ≤ 1 / ((n : ℚ) + 1) := by
  have hp : n + 1 ≤ 2 ^ n := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ]; omega
  rw [(sqrtTwoBisect_invariants n).2.2.2.2.2]
  exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hp)

private theorem sqrtTwoBisect_width_real_le (n : ℕ) :
    ((sqrtTwoBisect n).2 : ℝ) - ((sqrtTwoBisect n).1 : ℝ) ≤ 1 / ((n : ℝ) + 1) := by
  have h : (↑((sqrtTwoBisect n).2 - (sqrtTwoBisect n).1) : ℝ) ≤
      (↑(1 / ((n : ℚ) + 1) : ℚ) : ℝ) := Rat.cast_le.mpr (sqrtTwoBisect_width_le n)
  push_cast at h
  exact h

private theorem tendsto_four_div_succ : Tendsto (fun n : ℕ ↦ 4 / ((n : ℝ) + 1)) atTop (𝓝 0) := by
  simpa [mul_div_assoc] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 4

/-- A real number in every rational interval is the square root of two.
The estimate uses the textbook's one-based index `n+1`. -/
theorem sqrtTwoBisect_sq_error {t : ℝ}
    (ht : ∀ n, ((sqrtTwoBisect n).1 : ℝ) ≤ t ∧ t ≤ ((sqrtTwoBisect n).2 : ℝ)) :
    t = Real.sqrt 2 ∧ ∀ n : ℕ, |t ^ 2 - 2| ≤ 4 / ((n : ℝ) + 1) := by
  have ht0 : 0 ≤ t := by have h := (ht 0).1; norm_num [sqrtTwoBisect] at h; linarith
  have herror (n : ℕ) : |t ^ 2 - 2| ≤ 4 / ((n : ℝ) + 1) := by
    let l : ℝ := (sqrtTwoBisect n).1
    let u : ℝ := (sqrtTwoBisect n).2
    obtain ⟨hone, hlo, hhi, htwo, hlt, _⟩ := sqrtTwoBisect_invariants n
    have hl1 : 1 ≤ l := by dsimp [l]; exact_mod_cast hone
    have hls : l ^ 2 < 2 := by dsimp [l]; exact_mod_cast hlo
    have hus : 2 < u ^ 2 := by dsimp [u]; exact_mod_cast hhi
    have hu2 : u ≤ 2 := by dsimp [u]; exact_mod_cast htwo
    have hlu : l < u := by dsimp [l, u]; exact_mod_cast hlt
    have hlt' : l ≤ t := (ht n).1
    have htu : t ≤ u := (ht n).2
    have hlt2 : l ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ (by linarith) hlt' _
    have htu2 : t ^ 2 ≤ u ^ 2 := pow_le_pow_left₀ ht0 htu _
    have hwidth : u - l ≤ 1 / ((n : ℝ) + 1) := sqrtTwoBisect_width_real_le n
    calc
      |t ^ 2 - 2| ≤ u ^ 2 - l ^ 2 := abs_le.mpr ⟨by linarith, by linarith⟩
      _ = (u + l) * (u - l) := by ring
      _ ≤ 4 * (1 / ((n : ℝ) + 1)) :=
        mul_le_mul (by linarith) hwidth (sub_nonneg.mpr hlu.le) (by norm_num)
      _ = 4 / ((n : ℝ) + 1) := by ring
  have hz : |t ^ 2 - 2| ≤ 0 :=
    le_of_tendsto_of_tendsto' tendsto_const_nhds tendsto_four_div_succ herror
  have hs : t ^ 2 = 2 := sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hz (abs_nonneg _)))
  exact ⟨by rw [← hs, Real.sqrt_sq ht0], herror⟩

/-- The nonnegative rational cut defined by the strict square inequality. -/
def sqrtTwoCut : Set ℚ := {q | 0 ≤ q ∧ q ^ 2 < 2}

private theorem sqrtTwoCut_upper_of_square {u : ℚ} (hu : 0 ≤ u) (hs : 2 ≤ u ^ 2) :
    u ∈ upperBounds sqrtTwoCut := by
  intro q hq
  change 0 ≤ q ∧ q ^ 2 < 2 at hq
  by_contra! h
  exact (not_lt_of_ge (hs.trans (pow_le_pow_left₀ hu h.le _))) hq.2

/-- Completeness gives the real supremum of the rational cut, which the
rational bisection identifies as `√2`. The cut has no rational supremum. -/
theorem sqrtTwoCut_real_and_rational_suprema :
    (1 : ℚ) ∈ sqrtTwoCut ∧ (2 : ℚ) ∈ upperBounds sqrtTwoCut ∧
      IsLUB ((fun q : ℚ ↦ (q : ℝ)) '' sqrtTwoCut) (Real.sqrt 2) ∧
      ¬ ∃ s : ℚ, IsLUB sqrtTwoCut s := by
  have hone : (1 : ℚ) ∈ sqrtTwoCut := by norm_num [sqrtTwoCut]
  have hu : (2 : ℚ) ∈ upperBounds sqrtTwoCut := sqrtTwoCut_upper_of_square (by norm_num) (by norm_num)
  have hl (n : ℕ) : (sqrtTwoBisect n).1 ∈ sqrtTwoCut := by
    obtain ⟨hn, hs, _⟩ := sqrtTwoBisect_invariants n
    exact ⟨by linarith, hs⟩
  have hu' (n : ℕ) : (sqrtTwoBisect n).2 ∈ upperBounds sqrtTwoCut := by
    obtain ⟨hn, _, hs, _, hlt, _⟩ := sqrtTwoBisect_invariants n
    exact sqrtTwoCut_upper_of_square (by linarith) hs.le
  let e : Set ℝ := (fun q : ℚ ↦ (q : ℝ)) '' sqrtTwoCut
  have hcast (u : ℚ) (h : u ∈ upperBounds sqrtTwoCut) : (u : ℝ) ∈ upperBounds e := by
    rintro _ ⟨q, hq, rfl⟩
    change (q : ℝ) ≤ (u : ℝ)
    exact_mod_cast h hq
  have hE : IsLUB e (sSup e) := isLUB_csSup ⟨_, mem_image_of_mem _ hone⟩ ⟨_, hcast 2 hu⟩
  have hreal : sSup e = Real.sqrt 2 := (sqrtTwoBisect_sq_error (fun n ↦
    ⟨hE.1 (mem_image_of_mem _ (hl n)), hE.2 (hcast _ (hu' n))⟩)).1
  refine ⟨hone, hu, hreal ▸ hE, ?_⟩
  rintro ⟨s, hs⟩
  have hsreal : (s : ℝ) = Real.sqrt 2 := (sqrtTwoBisect_sq_error (fun n ↦
    ⟨by exact_mod_cast hs.1 (hl n), by exact_mod_cast hs.2 (hu' n)⟩)).1
  exact irrational_sqrt_two.ne_rat s hsreal.symm

/-- The lower endpoints are a bounded monotone rational sequence, with
real limit `√2` and no rational limit. -/
theorem sqrtTwoBisect_lower_endpoints :
    Monotone (fun n ↦ (sqrtTwoBisect n).1) ∧
      (∀ n, (sqrtTwoBisect n).1 ≤ 2) ∧
      Tendsto (fun n ↦ ((sqrtTwoBisect n).1 : ℝ)) atTop (𝓝 (Real.sqrt 2)) ∧
      ¬ ∃ q : ℚ, Tendsto (fun n ↦ (sqrtTwoBisect n).1) atTop (𝓝 q) := by
  have hbox (n : ℕ) : ((sqrtTwoBisect n).1 : ℝ) ≤ Real.sqrt 2 ∧
      Real.sqrt 2 ≤ ((sqrtTwoBisect n).2 : ℝ) := by
    obtain ⟨hn, hlo, hhi, _, hlt, _⟩ := sqrtTwoBisect_invariants n
    have hlq : 0 ≤ (sqrtTwoBisect n).1 := by linarith
    have huq : 0 ≤ (sqrtTwoBisect n).2 := hlq.trans hlt.le
    have hl : 0 ≤ ((sqrtTwoBisect n).1 : ℝ) := by exact_mod_cast hlq
    have hu : 0 ≤ ((sqrtTwoBisect n).2 : ℝ) := by exact_mod_cast huq
    have hls : ((sqrtTwoBisect n).1 : ℝ) ^ 2 ≤ 2 := by exact_mod_cast hlo.le
    have hus : 2 ≤ ((sqrtTwoBisect n).2 : ℝ) ^ 2 := by exact_mod_cast hhi.le
    exact ⟨by simpa only [Real.sqrt_sq hl] using Real.sqrt_le_sqrt hls,
      by simpa only [Real.sqrt_sq hu] using Real.sqrt_le_sqrt hus⟩
  have hlim : Tendsto (fun n ↦ ((sqrtTwoBisect n).1 : ℝ)) atTop (𝓝 (Real.sqrt 2)) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    refine squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ ?_) tendsto_one_div_add_atTop_nhds_zero_nat
    obtain ⟨hl, hu⟩ := hbox n
    have hw := sqrtTwoBisect_width_real_le n
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hl)]
    linarith
  refine ⟨monotone_nat_of_le_succ (fun n ↦ (sqrtTwoBisect_nested n).1), ?_, hlim, ?_⟩
  · intro n
    obtain ⟨_, _, _, htwo, hlt, _⟩ := sqrtTwoBisect_invariants n
    exact hlt.le.trans htwo
  · rintro ⟨q, hq⟩
    exact irrational_sqrt_two.ne_rat q
      (tendsto_nhds_unique hlim ((Rat.continuous_coe_real.tendsto q).comp hq))

end MathLibrary.Analysis
