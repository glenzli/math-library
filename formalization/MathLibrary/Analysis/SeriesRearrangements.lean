import MathLibrary.Analysis.Series
import Mathlib.Data.Nat.Find
import Mathlib.Tactic

/-!
# Grouping and rearranging real series

An ordered series is treated as a sequence of partial sums. Term indices
start at zero, while the partial-sum index is the number of terms.
-/

open Filter Finset
open scoped Topology BigOperators

namespace MathLibrary.Analysis

/-- The number of terms in the first `k` balanced blocks. -/
def balanced_block_cut (k : ℕ) : ℕ := k * (k + 1)

theorem balanced_block_cut_succ (k : ℕ) :
    balanced_block_cut (k + 1) = balanced_block_cut k + 2 * (k + 1) := by
  unfold balanced_block_cut
  ring

private theorem balanced_block_cut_strictMono : StrictMono balanced_block_cut :=
  strictMono_nat_of_lt_succ fun k ↦ by rw [balanced_block_cut_succ]; omega

private theorem balanced_block_exists (n : ℕ) : ∃ k, n < balanced_block_cut (k + 1) := by
  have hle (k : ℕ) : k ≤ balanced_block_cut k := by
    unfold balanced_block_cut
    simpa using Nat.mul_le_mul_left k (show 1 ≤ k + 1 by omega)
  exact ⟨n, (Nat.lt_succ_self n).trans_le (hle (n + 1))⟩

private def balanced_block_index (n : ℕ) : ℕ := Nat.find (balanced_block_exists n)

private theorem balanced_block_location (n : ℕ) :
    balanced_block_cut (balanced_block_index n) ≤ n ∧
      n < balanced_block_cut (balanced_block_index n + 1) := by
  refine ⟨?_, Nat.find_spec (balanced_block_exists n)⟩
  by_contra! h
  have hpos : 0 < balanced_block_index n := by
    by_contra! hz
    have heq : balanced_block_index n = 0 := by omega
    simp [heq, balanced_block_cut] at h
  have hlt : balanced_block_index n - 1 < balanced_block_index n := by omega
  have hmin := Nat.find_min (balanced_block_exists n) hlt
  exact hmin (by rwa [Nat.sub_add_cancel (by omega)])

/-- Block `k` has `k+1` terms of value `1/(k+1)`, then `k+1` terms
of the opposite value. -/
noncomputable def balanced_block_term (n : ℕ) : ℝ :=
  let k := balanced_block_index n
  if n < balanced_block_cut k + (k + 1) then 1 / ((k : ℝ) + 1) else -(1 / ((k : ℝ) + 1))

/-- The formula for a term at any valid offset within a balanced block. -/
theorem balanced_block_term_at (k j : ℕ) (hj : j < 2 * (k + 1)) :
    balanced_block_term (balanced_block_cut k + j) =
      if j < k + 1 then 1 / ((k : ℝ) + 1) else -(1 / ((k : ℝ) + 1)) := by
  let n := balanced_block_cut k + j
  have hlo : balanced_block_cut k ≤ n := by dsimp [n]; omega
  have hhi : n < balanced_block_cut (k + 1) := by
    rw [balanced_block_cut_succ]
    exact Nat.add_lt_add_left hj _
  have hfind_le : balanced_block_index n ≤ k := Nat.find_min' (balanced_block_exists n) hhi
  have hk_le : k ≤ balanced_block_index n := by
    by_contra! h
    have hcut := balanced_block_cut_strictMono.monotone (Nat.succ_le_of_lt h)
    exact (not_lt_of_ge (hcut.trans hlo)) (balanced_block_location n).2
  have hindex : balanced_block_index n = k := le_antisymm hfind_le hk_le
  change balanced_block_term n = _
  dsimp only [balanced_block_term]
  rw [hindex]
  have heq : n < balanced_block_cut k + (k + 1) ↔ j < k + 1 := by dsimp [n]; omega
  simp only [heq]

/-- Each grouped sum is zero, but the original partial sums are one at
all block midpoints and zero at the block endpoints. The terms tend to zero. -/
theorem balanced_block_grouping_counterexample :
    Tendsto balanced_block_term atTop (𝓝 0) ∧
      (∀ k, (∑ n ∈ Ico (balanced_block_cut k) (balanced_block_cut (k + 1)), balanced_block_term n) = 0) ∧
      Tendsto (fun K : ℕ ↦ ∑ k ∈ range K,
        ∑ n ∈ Ico (balanced_block_cut k) (balanced_block_cut (k + 1)), balanced_block_term n)
        atTop (𝓝 0) ∧
      (∀ k, (∑ n ∈ range (balanced_block_cut k), balanced_block_term n) = 0) ∧
      (∀ k, (∑ n ∈ range (balanced_block_cut k + (k + 1)), balanced_block_term n) = 1) ∧
      ¬ ∃ L : ℝ, Tendsto (fun N ↦ ∑ n ∈ range N, balanced_block_term n) atTop (𝓝 L) := by
  let p (N : ℕ) : ℝ := ∑ n ∈ range N, balanced_block_term n
  let mid (k : ℕ) := balanced_block_cut k + (k + 1)
  have hfirst (k : ℕ) : (∑ n ∈ Ico (balanced_block_cut k) (mid k), balanced_block_term n) = 1 := by
    have hterm (n : ℕ) (hn : n ∈ Ico (balanced_block_cut k) (mid k)) :
        balanced_block_term n = 1 / ((k : ℝ) + 1) := by
      have hN := Finset.mem_Ico.mp hn
      have hoff : n - balanced_block_cut k < k + 1 := by dsimp [mid] at hN; omega
      have hn' : balanced_block_cut k + (n - balanced_block_cut k) = n := by omega
      have h := balanced_block_term_at k (n - balanced_block_cut k) (by omega)
      rw [hn', if_pos hoff] at h
      exact h
    calc
      _ = ∑ n ∈ Ico (balanced_block_cut k) (mid k), (1 / ((k : ℝ) + 1)) :=
        Finset.sum_congr rfl hterm
      _ = _ := by
        rw [sum_const, Nat.card_Ico, show mid k - balanced_block_cut k = k + 1 by dsimp [mid]; omega,
          nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
        exact (mul_one_div_cancel (by positivity : (k : ℝ) + 1 ≠ 0))
  have hsecond (k : ℕ) : (∑ n ∈ Ico (mid k) (balanced_block_cut (k + 1)), balanced_block_term n) =
      -1 := by
    have hterm (n : ℕ) (hn : n ∈ Ico (mid k) (balanced_block_cut (k + 1))) :
        balanced_block_term n = -(1 / ((k : ℝ) + 1)) := by
      have hN := Finset.mem_Ico.mp hn
      have hh := balanced_block_cut_succ k
      dsimp [mid] at hN
      have hoff : ¬ n - balanced_block_cut k < k + 1 := by omega
      have hn' : balanced_block_cut k + (n - balanced_block_cut k) = n := by omega
      have h := balanced_block_term_at k (n - balanced_block_cut k) (by omega)
      rw [hn', if_neg hoff] at h
      exact h
    calc
      _ = ∑ n ∈ Ico (mid k) (balanced_block_cut (k + 1)), (-(1 / ((k : ℝ) + 1))) :=
        Finset.sum_congr rfl hterm
      _ = _ := by
        rw [sum_const, Nat.card_Ico, show balanced_block_cut (k + 1) - mid k = k + 1 by
          dsimp [mid]; rw [balanced_block_cut_succ]; omega, nsmul_eq_mul, Nat.cast_add, Nat.cast_one,
          mul_neg, mul_one_div_cancel (by positivity : (k : ℝ) + 1 ≠ 0)]
  have hmidlo (k : ℕ) : balanced_block_cut k ≤ mid k := by dsimp [mid]; omega
  have hmidhi (k : ℕ) : mid k ≤ balanced_block_cut (k + 1) := by
    dsimp [mid]
    rw [balanced_block_cut_succ]
    omega
  have hgroup (k : ℕ) : (∑ n ∈ Ico (balanced_block_cut k) (balanced_block_cut (k + 1)),
      balanced_block_term n) = 0 := by
    rw [← sum_Ico_consecutive _ (hmidlo k) (hmidhi k), hfirst, hsecond, add_neg_cancel]
  have hend (k : ℕ) : p (balanced_block_cut k) = 0 := by
    induction k with
    | zero => simp [p, balanced_block_cut]
    | succ k ih =>
      have hg := hgroup k
      rw [sum_Ico_eq_sub _ (balanced_block_cut_strictMono.monotone (Nat.le_succ k))] at hg
      change p (balanced_block_cut (k + 1)) - p (balanced_block_cut k) = 0 at hg
      linarith only [hg, ih]
  have hmid (k : ℕ) : p (mid k) = 1 := by
    have hg := hfirst k
    rw [sum_Ico_eq_sub _ (hmidlo k)] at hg
    change p (mid k) - p (balanced_block_cut k) = 1 at hg
    linarith only [hg, hend k]
  have hmid_mono : StrictMono mid := by
    intro i j hij
    have hc := balanced_block_cut_strictMono hij
    dsimp [mid]
    omega
  have hterm_zero : Tendsto balanced_block_term atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨K, hK⟩ := exists_nat_gt (1 / ε)
    refine ⟨balanced_block_cut K, fun n hn ↦ ?_⟩
    let k := balanced_block_index n
    have hk : K ≤ k := by
      by_contra! h
      have hcut := balanced_block_cut_strictMono.monotone (Nat.succ_le_of_lt h)
      exact (not_lt_of_ge (hcut.trans hn)) (balanced_block_location n).2
    have hcast : (K : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hbig : 1 / ε < (k : ℝ) + 1 := by linarith
    have herr : 1 / ((k : ℝ) + 1) < ε := (div_lt_iff₀ (by positivity)).mpr
      (by simpa only [mul_comm] using (div_lt_iff₀ hε).mp hbig)
    rw [Real.dist_eq, sub_zero]
    change |if n < balanced_block_cut k + (k + 1) then
      1 / ((k : ℝ) + 1) else -(1 / ((k : ℝ) + 1))| < ε
    have hnonneg : 0 ≤ (1 : ℝ) / ((k : ℝ) + 1) := by positivity
    split_ifs <;> simpa only [abs_neg, abs_of_nonneg hnonneg] using herr
  refine ⟨hterm_zero, hgroup, ?_, hend, hmid, ?_⟩
  · simpa only [hgroup, Finset.sum_const_zero] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (0 : ℝ)) atTop (𝓝 0))
  · rintro ⟨L, hL⟩
    have hzero : Tendsto (fun _ : ℕ ↦ (0 : ℝ)) atTop (𝓝 L) := by
      have ht := hL.comp balanced_block_cut_strictMono.tendsto_atTop
      change Tendsto (fun k ↦ p (balanced_block_cut k)) atTop (𝓝 L) at ht
      simpa only [hend] using ht
    have hone : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 L) := by
      have ht := hL.comp hmid_mono.tendsto_atTop
      change Tendsto (fun k ↦ p (mid k)) atTop (𝓝 L) at ht
      simpa only [hmid] using ht
    exact one_ne_zero ((tendsto_nhds_unique tendsto_const_nhds hone).trans
      (tendsto_nhds_unique hzero tendsto_const_nhds))


private def harmonic_three_forward (n : ℕ) : ℕ :=
  if n % 3 = 0 then 2 * (n / 3)
  else if n % 3 = 1 then 4 * (n / 3) + 1
  else 4 * (n / 3) + 3

private def harmonic_three_inverse (n : ℕ) : ℕ :=
  if n % 2 = 0 then 3 * (n / 2)
  else if n % 4 = 1 then 3 * (n / 4) + 1
  else 3 * (n / 4) + 2

/-- Reorder the alternating harmonic terms by taking one odd denominator
followed by the two even denominators assigned to that group. -/
def harmonic_three_shuffle : ℕ ≃ ℕ where
  toFun := harmonic_three_forward
  invFun := harmonic_three_inverse
  left_inv n := by
    unfold harmonic_three_inverse harmonic_three_forward
    split_ifs <;> omega
  right_inv n := by
    unfold harmonic_three_inverse harmonic_three_forward
    split_ifs <;> omega

theorem harmonic_three_shuffle_indices (m : ℕ) :
    harmonic_three_shuffle (3 * m) = 2 * m ∧
      harmonic_three_shuffle (3 * m + 1) = 4 * m + 1 ∧
      harmonic_three_shuffle (3 * m + 2) = 4 * m + 3 := by
  change harmonic_three_forward _ = _ ∧ harmonic_three_forward _ = _ ∧ harmonic_three_forward _ = _
  unfold harmonic_three_forward
  split_ifs <;> omega

/-- The terms of the alternating harmonic series in their original order. -/
noncomputable def alternating_harmonic_term (n : ℕ) : ℝ :=
  (-1 : ℝ) ^ n * (1 / ((n : ℝ) + 1))

/-- The alternating harmonic terms in the explicit three-term rearrangement. -/
noncomputable def harmonic_three_rearranged_term (n : ℕ) : ℝ :=
  alternating_harmonic_term (harmonic_three_shuffle n)

private theorem alternating_harmonic_term_even (m : ℕ) :
    alternating_harmonic_term (2 * m) = 1 / (2 * (m : ℝ) + 1) := by
  have hs : (-1 : ℝ) ^ (2 * m) = 1 := by simp
  norm_num [alternating_harmonic_term, hs, Nat.cast_mul]

private theorem alternating_harmonic_term_odd (m : ℕ) :
    alternating_harmonic_term (2 * m + 1) = -(1 / (2 * (m : ℝ) + 2)) := by
  have hs : (-1 : ℝ) ^ (2 * m + 1) = -1 := by simp [pow_succ]
  norm_num [alternating_harmonic_term, hs, Nat.cast_mul, Nat.cast_add, add_assoc]

/-- In each group, the denominators are exactly `2j−1`, `4j−2`, and `4j`,
with the last two terms negative. -/
theorem harmonic_three_rearranged_terms (m : ℕ) :
    harmonic_three_rearranged_term (3 * m) = 1 / (2 * (m : ℝ) + 1) ∧
      harmonic_three_rearranged_term (3 * m + 1) = -(1 / (4 * (m : ℝ) + 2)) ∧
      harmonic_three_rearranged_term (3 * m + 2) = -(1 / (4 * (m : ℝ) + 4)) := by
  have h := harmonic_three_shuffle_indices m
  unfold harmonic_three_rearranged_term
  refine ⟨?_, ?_, ?_⟩
  · rw [h.1, alternating_harmonic_term_even]
  · rw [h.2.1, show 4 * m + 1 = 2 * (2 * m) + 1 by omega, alternating_harmonic_term_odd]
    push_cast
    ring
  · rw [h.2.2, show 4 * m + 3 = 2 * (2 * m + 1) + 1 by omega, alternating_harmonic_term_odd]
    push_cast
    ring

/-- After a full group, the rearranged partial sum is half the corresponding
even partial sum in the original order. -/
theorem harmonic_three_rearranged_partial_sums (m : ℕ) :
    (∑ n ∈ range (3 * m), harmonic_three_rearranged_term n) =
      (1 / 2 : ℝ) * ∑ n ∈ range (2 * m), alternating_harmonic_term n := by
  let p (N : ℕ) : ℝ := ∑ n ∈ range N, alternating_harmonic_term n
  let q (N : ℕ) : ℝ := ∑ n ∈ range N, harmonic_three_rearranged_term n
  have hpsucc (N : ℕ) : p (N + 1) = p N + alternating_harmonic_term N := sum_range_succ _ _
  have hqsucc (N : ℕ) : q (N + 1) = q N + harmonic_three_rearranged_term N := sum_range_succ _ _
  have hp (j : ℕ) : p (2 * (j + 1)) =
      p (2 * j) + (1 / (2 * (j : ℝ) + 1) - 1 / (2 * (j : ℝ) + 2)) := by
    rw [show 2 * (j + 1) = 2 * j + 1 + 1 by omega, hpsucc, hpsucc,
      alternating_harmonic_term_even, alternating_harmonic_term_odd]
    ring
  have hq (j : ℕ) : q (3 * (j + 1)) =
      q (3 * j) + (1 / 2 : ℝ) * (1 / (2 * (j : ℝ) + 1) - 1 / (2 * (j : ℝ) + 2)) := by
    have ht := harmonic_three_rearranged_terms j
    have hthird : harmonic_three_rearranged_term (3 * j + 1 + 1) = -(1 / (4 * (j : ℝ) + 4)) := by
      simpa only [add_assoc, one_add_one_eq_two] using ht.2.2
    rw [show 3 * (j + 1) = 3 * j + 1 + 1 + 1 by omega, hqsucc, hqsucc, hqsucc,
      ht.1, ht.2.1, hthird]
    have hscale (x : ℝ) : (1 : ℝ) / (2 * x) = (1 / 2 : ℝ) * (1 / x) := by
      rw [one_div_mul_one_div]
    have h₁ : 1 / (4 * (j : ℝ) + 2) = (1 / 2 : ℝ) * (1 / (2 * (j : ℝ) + 1)) := by
      rw [show 4 * (j : ℝ) + 2 = 2 * (2 * (j : ℝ) + 1) by ring]
      exact hscale _
    have h₂ : 1 / (4 * (j : ℝ) + 4) = (1 / 2 : ℝ) * (1 / (2 * (j : ℝ) + 2)) := by
      rw [show 4 * (j : ℝ) + 4 = 2 * (2 * (j : ℝ) + 2) by ring]
      exact hscale _
    rw [h₁, h₂]
    ring
  change q (3 * m) = (1 / 2 : ℝ) * p (2 * m)
  induction m with
  | zero => norm_num [p, q]
  | succ m ih =>
    rw [hq, hp, ih]
    ring

/-- An interruption at any of the first two terms of a group changes the
last group-end sum by at most the sum of those two absolute values. -/
theorem harmonic_three_rearranged_inside_group_error (m r : ℕ) (hr : r < 3) :
    |(∑ n ∈ range (3 * m + r), harmonic_three_rearranged_term n) -
      ∑ n ∈ range (3 * m), harmonic_three_rearranged_term n| ≤
      1 / (2 * (m : ℝ) + 1) + 1 / (4 * (m : ℝ) + 2) := by
  let q (N : ℕ) : ℝ := ∑ n ∈ range N, harmonic_three_rearranged_term n
  have hstep (N : ℕ) : q (N + 1) = q N + harmonic_three_rearranged_term N := sum_range_succ _ _
  have ht := harmonic_three_rearranged_terms m
  have hpos₁ : 0 < (1 : ℝ) / (2 * (m : ℝ) + 1) := by positivity
  have hpos₂ : 0 < (1 : ℝ) / (4 * (m : ℝ) + 2) := by positivity
  change |q (3 * m + r) - q (3 * m)| ≤ _
  have hr' : r = 0 ∨ r = 1 ∨ r = 2 := by omega
  rcases hr' with rfl | rfl | rfl
  · simpa only [add_zero, sub_self, abs_zero] using (add_nonneg hpos₁.le hpos₂.le)
  · rw [hstep, ht.1, add_sub_cancel_left, abs_of_pos hpos₁]
    exact le_add_of_nonneg_right hpos₂.le
  · rw [show 3 * m + 2 = 3 * m + 1 + 1 by omega, hstep, hstep, ht.1, ht.2.1]
    rw [show q (3 * m) + 1 / (2 * (m : ℝ) + 1) + -(1 / (4 * (m : ℝ) + 2)) - q (3 * m) =
      1 / (2 * (m : ℝ) + 1) + -(1 / (4 * (m : ℝ) + 2)) by ring]
    simpa only [abs_neg, abs_of_pos hpos₁, abs_of_pos hpos₂] using
      (abs_add_le ((1 : ℝ) / (2 * (m : ℝ) + 1)) (-(1 / (4 * (m : ℝ) + 2))))

/-- Both orders are conditionally convergent. If the original sum is `S`,
the reordered sum is the different value `S/2`, with a bound at every
finite stopping point. -/
theorem harmonic_three_rearrangement_limit_and_error :
    let p (N : ℕ) := ∑ n ∈ range N, alternating_harmonic_term n
    let q (N : ℕ) := ∑ n ∈ range N, harmonic_three_rearranged_term n
    ∃ S : ℝ, Tendsto p atTop (𝓝 S) ∧
      (¬ Summable (fun n ↦ |alternating_harmonic_term n|)) ∧
      Tendsto q atTop (𝓝 (S / 2)) ∧
      (¬ Summable (fun n ↦ |harmonic_three_rearranged_term n|)) ∧
      1 / 2 ≤ S ∧ S / 2 ≠ S ∧
      ∀ N : ℕ, |q N - S / 2| ≤ 2 / (2 * (↑(N / 3) : ℝ) + 1) := by
  intro p q
  let b (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hb_nonneg : ∀ n, 0 ≤ b n := by intro n; dsimp [b]; positivity
  have hb_anti : Antitone b := by
    intro i j hij
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (Nat.succ_le_succ hij))
  obtain ⟨S, hS, htail⟩ := alternating_series_signed_remainder hb_nonneg hb_anti
    tendsto_one_div_add_atTop_nhds_zero_nat
  change Tendsto p atTop (𝓝 S) at hS
  change ∀ N : ℕ, 0 ≤ (-1 : ℝ) ^ N * (S - p N) ∧ (-1 : ℝ) ^ N * (S - p N) ≤ b N at htail
  obtain ⟨_, _, habs, _, _⟩ := alternating_harmonic_conditional_truncation
  change ¬ Summable (fun n ↦ |alternating_harmonic_term n|) at habs
  have habs' : ¬ Summable (fun n ↦ |harmonic_three_rearranged_term n|) := by
    intro h
    exact habs ((harmonic_three_shuffle.summable_iff (f := fun n ↦ |alternating_harmonic_term n|)).mp h)
  have hposS : 1 / 2 ≤ S := by
    have h := (htail 2).1
    have hp₂ : p 2 = 1 / 2 := by norm_num [p, sum_range_succ, alternating_harmonic_term]
    norm_num [hp₂] at h ⊢
    linarith only [h]
  have herr (N : ℕ) : |q N - S / 2| ≤ 2 / (2 * (↑(N / 3) : ℝ) + 1) := by
    let m := N / 3
    let r := N % 3
    have hN : 3 * m + r = N := by dsimp [m, r]; omega
    have hr : r < 3 := by dsimp [r]; omega
    have hdecomp := harmonic_three_rearranged_inside_group_error m r hr
    change |q (3 * m + r) - q (3 * m)| ≤ _ at hdecomp
    have hsign : (-1 : ℝ) ^ (2 * m) = 1 := by simp
    have hpm := htail (2 * m)
    rw [hsign, one_mul] at hpm
    have hpbound : |p (2 * m) - S| ≤ 1 / (2 * (m : ℝ) + 1) := by
      rw [abs_sub_comm, abs_of_nonneg hpm.1]
      simpa only [b, Nat.cast_mul, Nat.cast_ofNat] using hpm.2
    have heq : q (3 * m) = (1 / 2 : ℝ) * p (2 * m) := harmonic_three_rearranged_partial_sums m
    have hhalf : |q (3 * m) - S / 2| ≤ (1 / 2 : ℝ) * (1 / (2 * (m : ℝ) + 1)) := by
      rw [heq, show (1 / 2 : ℝ) * p (2 * m) - S / 2 = (1 / 2 : ℝ) * (p (2 * m) - S) by ring,
        abs_mul, abs_of_pos (by norm_num : 0 < (1 / 2 : ℝ))]
      exact mul_le_mul_of_nonneg_left hpbound (by norm_num)
    calc
      |q N - S / 2| ≤ |q N - q (3 * m)| + |q (3 * m) - S / 2| := abs_sub_le _ _ _
      _ ≤ (1 / (2 * (m : ℝ) + 1) + 1 / (4 * (m : ℝ) + 2)) +
          (1 / 2 : ℝ) * (1 / (2 * (m : ℝ) + 1)) := by
        rw [← hN]
        exact add_le_add hdecomp hhalf
      _ = _ := by
        change _ = 2 / (2 * (m : ℝ) + 1)
        rw [show 4 * (m : ℝ) + 2 = 2 * (2 * (m : ℝ) + 1) by ring,
          ← one_div_mul_one_div]
        ring
  refine ⟨S, hS, habs, ?_, habs', hposS, by intro h; linarith only [h, hposS], herr⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨M, hM⟩ := exists_nat_gt (2 / ε)
  refine ⟨3 * M, fun N hN ↦ ?_⟩
  have hcast : (M : ℝ) ≤ (↑(N / 3) : ℝ) := by exact_mod_cast (show M ≤ N / 3 by omega)
  have hmzero : 0 ≤ (↑(N / 3) : ℝ) := by positivity
  have hbig : 2 / ε < 2 * (↑(N / 3) : ℝ) + 1 := by linarith
  have hsmall : 2 / (2 * (↑(N / 3) : ℝ) + 1) < ε :=
    (div_lt_iff₀ (by positivity)).mpr (by simpa only [mul_comm] using (div_lt_iff₀ hε).mp hbig)
  rw [Real.dist_eq]
  exact (herr N).trans_lt hsmall

end MathLibrary.Analysis
