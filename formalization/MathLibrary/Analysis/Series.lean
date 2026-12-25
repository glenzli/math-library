import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Tactic

/-!
# Ordered real series and explicit remainder estimates

A term at index `k : ℕ` is the textbook's term number `k+1`. The textbook's
`N`-term partial sum is over `Finset.range N`, including the empty sum at `N=0`.
For an ordered series with possible sign cancellation, convergence is expressed
through its partial sums, equivalently through `SummationFilter.conditional ℕ`.
-/

open Filter Finset
open scoped Topology BigOperators

namespace MathLibrary.Analysis

/-- The alternating remainder has the sign of the first omitted term, and its
magnitude is no larger than that term. The coefficient sequence may fail to
be summable, as it does for the alternating harmonic series. -/
theorem alternating_series_signed_remainder {b : ℕ → ℝ}
    (_hb_nonneg : ∀ n, 0 ≤ b n) (hb_anti : Antitone b) (hb_zero : Tendsto b atTop (𝓝 0)) :
    ∃ S : ℝ, Tendsto (fun N ↦ ∑ k ∈ range N, (-1 : ℝ) ^ k * b k) atTop (𝓝 S) ∧
      ∀ N : ℕ,
        0 ≤ (-1 : ℝ) ^ N * (S - ∑ k ∈ range N, (-1 : ℝ) ^ k * b k) ∧
          (-1 : ℝ) ^ N * (S - ∑ k ∈ range N, (-1 : ℝ) ^ k * b k) ≤ b N := by
  obtain ⟨S, hS⟩ := hb_anti.tendsto_alternating_series_of_tendsto_zero hb_zero
  let p (N : ℕ) : ℝ := ∑ k ∈ range N, (-1 : ℝ) ^ k * b k
  have hlo (n : ℕ) : p (2 * n) ≤ S := hb_anti.alternating_series_le_tendsto hS n
  have hhi (n : ℕ) : S ≤ p (2 * n + 1) := hb_anti.tendsto_le_alternating_series hS n
  have hstep (n : ℕ) : p (n + 1) = p n + (-1 : ℝ) ^ n * b n := sum_range_succ _ _
  refine ⟨S, hS, fun N ↦ ?_⟩
  change 0 ≤ (-1 : ℝ) ^ N * (S - p N) ∧ (-1 : ℝ) ^ N * (S - p N) ≤ b N
  let n := N / 2
  by_cases heven : N % 2 = 0
  · have hrep : N = 2 * n := by dsimp [n]; omega
    rw [hrep]
    have hsign : (-1 : ℝ) ^ (2 * n) = 1 := by simp
    have hs := hstep (2 * n)
    rw [hsign, one_mul] at hs
    rw [hsign, one_mul]
    exact ⟨sub_nonneg.mpr (hlo n), by linarith only [hhi n, hs]⟩
  · have hrep : N = 2 * n + 1 := by dsimp [n]; omega
    rw [hrep]
    have hsign : (-1 : ℝ) ^ (2 * n + 1) = -1 := by simp [pow_succ]
    have hk : 2 * (n + 1) = 2 * n + 1 + 1 := by omega
    have hs := hstep (2 * n + 1)
    rw [hsign, neg_one_mul] at hs
    have hlo' := hlo (n + 1)
    rw [hk, hs] at hlo'
    rw [hsign, neg_one_mul]
    exact ⟨by linarith only [hhi n], by linarith only [hlo']⟩

/-- Consecutive finite groups with increasing cut indices have the same limit
as the original ordered series. -/
theorem tendsto_consecutive_groups {a : ℕ → ℝ} {S : ℝ} {cut : ℕ → ℕ}
    (hstart : cut 0 = 0) (hcut : StrictMono cut)
    (hlimit : Tendsto (fun N ↦ ∑ k ∈ range N, a k) atTop (𝓝 S)) :
    Tendsto (fun J ↦ ∑ j ∈ range J, ∑ k ∈ Ico (cut j) (cut (j + 1)), a k) atTop (𝓝 S) := by
  let p (N : ℕ) : ℝ := ∑ k ∈ range N, a k
  have hblock (j : ℕ) : ∑ k ∈ Ico (cut j) (cut (j + 1)), a k = p (cut (j + 1)) - p (cut j) :=
    sum_Ico_eq_sub a (hcut.monotone (Nat.le_succ j))
  have hp (J : ℕ) : (∑ j ∈ range J, ∑ k ∈ Ico (cut j) (cut (j + 1)), a k) = p (cut J) := by
    simp_rw [hblock]
    change (∑ j ∈ range J, ((p ∘ cut) (j + 1) - (p ∘ cut) j)) = (p ∘ cut) J
    rw [sum_range_sub, Function.comp_apply, Function.comp_apply, hstart]
    simp [p]
  have hfun : (fun J ↦ ∑ j ∈ range J, ∑ k ∈ Ico (cut j) (cut (j + 1)), a k) = p ∘ cut :=
    funext hp
  rw [hfun]
  exact hlimit.comp hcut.tendsto_atTop

/-- The positive majorant `1/(n(n+1))`, in zero-based indexing. -/
noncomputable def telescoping_reciprocal_term (n : ℕ) : ℝ :=
  1 / (((n : ℝ) + 1) * ((n : ℝ) + 2))

/-- The infinite tail of the telescoping majorant after `N` terms is `1/(N+1)`. -/
theorem hasSum_telescoping_reciprocal_tail (N : ℕ) :
    HasSum (fun n ↦ telescoping_reciprocal_term (n + N)) (1 / ((N : ℝ) + 1)) := by
  let c (n : ℕ) : ℝ := 1 / ((↑(n + N) : ℝ) + 1)
  have hstep (n : ℕ) : telescoping_reciprocal_term (n + N) = c n - c (n + 1) := by
    have hindex : (↑(n + 1 + N) : ℝ) + 1 = (↑(n + N) : ℝ) + 2 := by push_cast; ring
    dsimp only [telescoping_reciprocal_term, c]
    rw [hindex]
    have h₁ : 0 < (↑(n + N) : ℝ) + 1 := by positivity
    have h₂ : 0 < (↑(n + N) : ℝ) + 2 := by positivity
    field_simp
    ring
  have hp (m : ℕ) : (∑ k ∈ range m, telescoping_reciprocal_term (k + N)) = c 0 - c m := by
    simp only [hstep, sum_range_sub']
  have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hc : Tendsto c atTop (𝓝 0) := h0.comp (tendsto_add_atTop_nat N)
  have hnonneg (n : ℕ) : 0 ≤ telescoping_reciprocal_term (n + N) := by
    dsimp [telescoping_reciprocal_term]
    positivity
  apply (hasSum_iff_tendsto_nat_of_nonneg hnonneg _).mpr
  simpa only [hp, sub_zero, c, Nat.zero_add] using (tendsto_const_nhds (x := c 0)).sub hc

/-- Pointwise domination by the telescoping majorant gives absolute convergence
and the uniform-in-the-series error bound `1/(N+1)` after `N` terms. -/
theorem reciprocal_majorant_series_bound {a : ℕ → ℝ}
    (h : ∀ n, |a n| ≤ telescoping_reciprocal_term n) :
    Summable (fun n ↦ |a n|) ∧ Summable a ∧
      ∀ N : ℕ, |(∑' n, a n) - ∑ k ∈ range N, a k| ≤ 1 / ((N : ℝ) + 1) := by
  have hb : Summable telescoping_reciprocal_term := by
    simpa only [Nat.add_zero] using (hasSum_telescoping_reciprocal_tail 0).summable
  have ha_abs := Summable.of_nonneg_of_le (fun n ↦ abs_nonneg (a n)) h hb
  have ha : Summable a := Summable.of_norm (by simpa only [Real.norm_eq_abs] using ha_abs)
  refine ⟨ha_abs, ha, fun N ↦ ?_⟩
  have htail := hasSum_telescoping_reciprocal_tail N
  have ha_tail := (summable_nat_add_iff N).mpr ha_abs
  calc
    |(∑' n, a n) - ∑ k ∈ range N, a k| = |∑' k, a (k + N)| := by
      rw [← ha.sum_add_tsum_nat_add N, add_sub_cancel_left]
    _ ≤ ∑' k, |a (k + N)| := by
      simpa only [Real.norm_eq_abs] using
        (norm_tsum_le_tsum_norm (f := fun k ↦ a (k + N))
          (by simpa only [Real.norm_eq_abs] using ha_tail))
    _ ≤ ∑' k, telescoping_reciprocal_term (k + N) :=
      Summable.tsum_le_tsum (fun k ↦ h (k + N)) ha_tail htail.summable
    _ = _ := htail.tsum_eq

/-- The majorant itself attains the uniform remainder bound after every truncation. -/
theorem reciprocal_majorant_series_bound_attained :
    HasSum telescoping_reciprocal_term 1 ∧
      ∀ N : ℕ, |(1 : ℝ) - ∑ k ∈ range N, telescoping_reciprocal_term k| = 1 / ((N : ℝ) + 1) := by
  have hsum : HasSum telescoping_reciprocal_term 1 := by
    simpa using hasSum_telescoping_reciprocal_tail 0
  refine ⟨hsum, fun N ↦ ?_⟩
  have htail := hasSum_telescoping_reciprocal_tail N
  have hsplit := hsum.summable.sum_add_tsum_nat_add N
  rw [hsum.tsum_eq, htail.tsum_eq] at hsplit
  rw [show (1 : ℝ) - ∑ k ∈ range N, telescoping_reciprocal_term k =
    1 / ((N : ℝ) + 1) by linarith only [hsplit], abs_of_nonneg (by positivity)]

/-- The inverse-square series converges, and the error after any positive number
`N` of terms is between zero and `1/N`. -/
theorem inverse_square_series_remainder :
    let a (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1) ^ 2
    Summable a ∧
      ∀ N : ℕ, 0 < N →
        0 ≤ (∑' k, a k) - ∑ k ∈ range N, a k ∧
          (∑' k, a k) - ∑ k ∈ range N, a k ≤ 1 / (N : ℝ) := by
  intro a
  have ha : Summable a := by
    simpa [a, Nat.cast_add] using (summable_nat_add_iff 1).mpr
      ((Real.summable_one_div_nat_pow (p := 2)).mpr (by norm_num))
  refine ⟨ha, fun N hN ↦ ?_⟩
  obtain ⟨M, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  have htail := hasSum_telescoping_reciprocal_tail M
  have ha_tail := (summable_nat_add_iff (M + 1)).mpr ha
  have hpoint (k : ℕ) : a (k + (M + 1)) ≤ telescoping_reciprocal_term (k + M) := by
    let x : ℝ := (↑(k + M) : ℝ) + 1
    have hx : 0 < x := by dsimp [x]; positivity
    have hindex : (↑(k + (M + 1)) : ℝ) + 1 = x + 1 := by dsimp [x]; push_cast; ring
    dsimp [a, telescoping_reciprocal_term]
    have hdenom : (↑(k + M) : ℝ) + 2 = x + 1 := by dsimp [x]; ring
    rw [hindex, hdenom]
    change 1 / (x + 1) ^ 2 ≤ 1 / (x * (x + 1))
    exact one_div_le_one_div_of_le (by positivity) (by nlinarith only [hx])
  have hsplit := ha.sum_add_tsum_nat_add (M + 1)
  rw [← hsplit, add_sub_cancel_left]
  refine ⟨tsum_nonneg (fun n ↦ by dsimp [a]; positivity), ?_⟩
  calc
    _ ≤ ∑' k, telescoping_reciprocal_term (k + M) :=
      Summable.tsum_le_tsum hpoint ha_tail htail.summable
    _ = _ := by simpa using htail.tsum_eq

/-- The first `N` terms of the series with term `1/(n(n+2))` have an explicit sum. -/
theorem two_step_reciprocal_partial_sum (N : ℕ) :
    (∑ k ∈ range N, 1 / (((k : ℝ) + 1) * ((k : ℝ) + 3))) =
      3 / 4 - (1 / ((N : ℝ) + 1) + 1 / ((N : ℝ) + 2)) / 2 := by
  induction N with
  | zero => norm_num
  | succ n ih =>
    rw [sum_range_succ, ih]
    push_cast
    have h₁ : 0 < (n : ℝ) + 1 := by positivity
    have h₂ : 0 < (n : ℝ) + 2 := by positivity
    have h₃ : 0 < (n : ℝ) + 3 := by positivity
    have h₂' : 0 < (n : ℝ) + 1 + 1 := by positivity
    have h₃' : 0 < (n : ℝ) + 1 + 2 := by positivity
    field_simp
    ring

/-- The series with term `1/(n(n+2))` has sum `3/4`, and `99` is the least
positive number of terms giving absolute error strictly below `1/100`. -/
theorem two_step_reciprocal_limit_and_least_truncation :
    let a (k : ℕ) : ℝ := 1 / (((k : ℝ) + 1) * ((k : ℝ) + 3))
    HasSum a (3 / 4) ∧
      IsLeast {N : ℕ | 0 < N ∧ |(3 / 4 : ℝ) - ∑ k ∈ range N, a k| < 1 / 100} 99 := by
  intro a
  have hsum (N : ℕ) : (∑ k ∈ range N, a k) =
      3 / 4 - (1 / ((N : ℝ) + 1) + 1 / ((N : ℝ) + 2)) / 2 :=
    two_step_reciprocal_partial_sum N
  have herror (N : ℕ) : |(3 / 4 : ℝ) - ∑ k ∈ range N, a k| =
      (1 / ((N : ℝ) + 1) + 1 / ((N : ℝ) + 2)) / 2 := by
    rw [hsum, sub_sub_cancel, abs_of_nonneg (by positivity)]
  constructor
  · have hrec : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hrec' : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) := by
      simpa [Function.comp_def, Nat.cast_add, add_assoc, one_add_one_eq_two] using
        hrec.comp (tendsto_add_atTop_nat 1)
    apply (hasSum_iff_tendsto_nat_of_nonneg (fun k ↦ by dsimp [a]; positivity) _).mpr
    simpa only [hsum, add_zero, zero_div, sub_zero] using
      (tendsto_const_nhds (x := (3 / 4 : ℝ))).sub ((hrec.add hrec').div_const 2)
  · refine ⟨⟨by norm_num, ?_⟩, ?_⟩
    · rw [herror]
      norm_num
    · rintro N ⟨_hN_pos, hN⟩
      by_contra! hbefore
      have hcast : (N : ℝ) ≤ 98 := by exact_mod_cast (show N ≤ 98 by omega)
      have h₁ : (1 : ℝ) / 99 ≤ 1 / ((N : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by linarith only [hcast])
      have h₂ : (1 : ℝ) / 100 ≤ 1 / ((N : ℝ) + 2) :=
        one_div_le_one_div_of_le (by positivity) (by linarith only [hcast])
      rw [herror] at hN
      nlinarith only [h₁, h₂, hN]

/-- The alternating harmonic series converges conditionally. The partial sum
with one thousand terms is below its limit and has error less than `1/1000`. -/
theorem alternating_harmonic_conditional_truncation :
    let a (n : ℕ) : ℝ := (-1 : ℝ) ^ n * (1 / ((n : ℝ) + 1))
    ∃ S : ℝ, Tendsto (fun N ↦ ∑ k ∈ range N, a k) atTop (𝓝 S) ∧
      (¬ Summable (fun n ↦ |a n|)) ∧
      0 ≤ S - ∑ k ∈ range 1000, a k ∧
      |S - ∑ k ∈ range 1000, a k| < 1 / 1000 := by
  intro a
  let b (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hb0 : ∀ n, 0 < b n := by intro n; dsimp [b]; positivity
  have hb_anti : Antitone b := by
    intro i j hij
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (Nat.succ_le_succ hij))
  obtain ⟨S, hS, hbound⟩ := alternating_series_signed_remainder
    (fun n ↦ (hb0 n).le) hb_anti tendsto_one_div_add_atTop_nhds_zero_nat
  refine ⟨S, hS, ?_, ?_⟩
  · intro hs
    have heq (n : ℕ) : |a n| = b n := by
      dsimp [a]
      rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_pos (hb0 n)]
    simp only [heq] at hs
    apply Real.not_summable_one_div_natCast
    exact (summable_nat_add_iff 1).mp (by simpa only [b, Nat.cast_add, Nat.cast_one] using hs)
  · have h := hbound 1000
    rw [show (-1 : ℝ) ^ 1000 = 1 by norm_num, one_mul] at h
    exact ⟨h.1, by rw [abs_of_nonneg h.1]; exact h.2.trans_lt (by norm_num [b])⟩

end MathLibrary.Analysis
