import MathLibrary.ClassicalNumberTheory.PrimeDivisorSampling
import Mathlib.Analysis.Normed.Group.Tannery

/-! # Moments of repeated prime factors -/

namespace MathLibrary.ClassicalNumberTheory

open ArithmeticFunction Filter Finset Real
open scoped ArithmeticFunction.omega ArithmeticFunction.Omega BigOperators Topology

/-- The count of occurrences of a fixed prime after its first occurrence.
Math Workspace anchor: h-a7255a632193e63d -/
def primeRepeatedCount (p n : ℕ) : ℕ := n.factorization p - 1

private theorem omega_eq_sum_factorization (n : ℕ) : Ω n = ∑ p ∈ n.primeFactors, n.factorization p := by
  rw [cardFactors_eq_sum_factorization, Finsupp.sum, Nat.support_factorization]

/-- Counting repetitions prime by prime recovers the excess of `Ω` over `ω`.
Math Workspace anchor: h-a7255a632193e63d -/
theorem primeRepeatedCount_sum {N n : ℕ} (hn : 0 < n) (hnN : n ≤ N) :
    (Ω n : ℝ) - (ω n : ℝ) = ∑ p ∈ primesUpToReal N, (primeRepeatedCount p n : ℝ) := by
  have hsub : n.primeFactors ⊆ primesUpToReal N := by
    intro p hp
    exact mem_primesUpToReal.mpr ⟨Nat.prime_of_mem_primeFactors hp,
      by exact_mod_cast (Nat.le_of_mem_primeFactors hp).trans hnN⟩
  have he : (∑ p ∈ n.primeFactors, (primeRepeatedCount p n : ℝ)) =
      ∑ p ∈ n.primeFactors, ((n.factorization p : ℝ) - 1) := by
    refine sum_congr rfl fun p hp => ?_
    have hpos := (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd hn.ne' (Nat.dvd_of_mem_primeFactors hp)
    rw [primeRepeatedCount, Nat.cast_sub hpos, Nat.cast_one]
  have hc : (n.primeFactors.card : ℝ) = ∑ _ ∈ n.primeFactors, (1 : ℝ) := by simp
  rw [omega_eq_sum_factorization, Nat.cast_sum, cardDistinctFactors_eq_card_primeFactors, hc, ← sum_sub_distrib]
  rw [← he]
  refine sum_subset hsub fun p _ hp => ?_
  have hz : n.factorization p = 0 := Finsupp.notMem_support_iff.mp (by simpa only [Nat.support_factorization] using hp)
  simp [primeRepeatedCount, hz]

/-- The multiplicity count always dominates the distinct-factor count.
Math Workspace anchor: h-a7255a632193e63d -/
theorem cardDistinctFactors_le_cardFactors (n : ℕ) : ω n ≤ Ω n := by
  by_cases hn : n = 0
  · simp [hn]
  have h := primeRepeatedCount_sum (N := n) (Nat.pos_of_ne_zero hn) le_rfl
  have hnneg : 0 ≤ ∑ p ∈ primesUpToReal n, (primeRepeatedCount p n : ℝ) := sum_nonneg fun _ _ => by positivity
  exact_mod_cast (sub_nonneg.mp (h ▸ hnneg) : (ω n : ℝ) ≤ (Ω n : ℝ))

private theorem primeRepeatedCount_filter {N p n : ℕ} (hp : p.Prime) (hn : 0 < n) (hnN : n ≤ N) :
    (range N).filter (fun j => p ^ (j + 2) ∣ n) = range (primeRepeatedCount p n) := by
  have hv : n.factorization p < n :=
    (Nat.lt_pow_self hp.one_lt).trans_le (Nat.le_of_dvd hn ((hp.pow_dvd_iff_le_factorization hn.ne').mpr le_rfl))
  ext j
  simp only [mem_filter, mem_range, hp.pow_dvd_iff_le_factorization hn.ne', primeRepeatedCount]
  omega

/-- One unit is recorded for each power of exponent at least two that divides the sample.
Math Workspace anchor: h-a7255a632193e63d -/
theorem primeRepeatedCount_eq_indicators {N p n : ℕ} (hp : p.Prime) (hn : 0 < n) (hnN : n ≤ N) :
    (primeRepeatedCount p n : ℝ) = ∑ j ∈ range N, divisorIndicator (p ^ (j + 2)) n := by
  simp only [divisorIndicator, ← sum_filter, primeRepeatedCount_filter hp hn hnN, sum_const, card_range,
    nsmul_eq_mul, mul_one]

private theorem sum_range_odd_real (m : ℕ) : (∑ j ∈ range m, (2 * (j : ℝ) + 1)) = (m : ℝ) ^ 2 := by
  induction m with
  | zero => simp
  | succ m ih => rw [sum_range_succ, ih, Nat.cast_succ]; ring

/-- The odd differences of squares give the exact weight of each higher-power indicator.
Math Workspace anchor: h-a7255a632193e63d -/
theorem primeRepeatedCount_square_eq_indicators {N p n : ℕ} (hp : p.Prime) (hn : 0 < n) (hnN : n ≤ N) :
    (primeRepeatedCount p n : ℝ) ^ 2 =
      ∑ j ∈ range N, (2 * (j : ℝ) + 1) * divisorIndicator (p ^ (j + 2)) n := by
  simp only [divisorIndicator, mul_ite, mul_one, mul_zero, ← sum_filter, primeRepeatedCount_filter hp hn hnN,
    sum_range_odd_real]

private theorem primeRepeatedCount_mean_formula (N : ℕ) {p : ℕ} (hp : p.Prime) :
    uniformNatMean N (fun n => (primeRepeatedCount p n : ℝ)) =
      ∑ j ∈ range N, uniformNatMean N (divisorIndicator (p ^ (j + 2))) := by
  rw [show uniformNatMean N (fun n => (primeRepeatedCount p n : ℝ)) =
    uniformNatMean N (fun n => ∑ j ∈ range N, divisorIndicator (p ^ (j + 2)) n) from
      UniformNatMean.congr fun n hn => primeRepeatedCount_eq_indicators hp (mem_Ioc.mp hn).1 (mem_Ioc.mp hn).2,
    UniformNatMean.sum]

/-- The exact finite second moment for a single prime.
Math Workspace anchor: h-bc6642c587a72fa1 -/
theorem primeRepeatedCount_square_mean_formula (N : ℕ) {p : ℕ} (hp : p.Prime) :
    uniformNatMean N (fun n => (primeRepeatedCount p n : ℝ) ^ 2) =
      ∑ j ∈ range N, (2 * (j : ℝ) + 1) * uniformNatMean N (divisorIndicator (p ^ (j + 2))) := by
  rw [show uniformNatMean N (fun n => (primeRepeatedCount p n : ℝ) ^ 2) =
    uniformNatMean N (fun n => ∑ j ∈ range N, (2 * (j : ℝ) + 1) * divisorIndicator (p ^ (j + 2)) n) from
      UniformNatMean.congr fun n hn => primeRepeatedCount_square_eq_indicators hp (mem_Ioc.mp hn).1 (mem_Ioc.mp hn).2,
    UniformNatMean.sum]
  exact sum_congr rfl fun j _ => UniformNatMean.const_mul N _ _

private theorem inv_prime_norm_lt_one {p : ℕ} (hp : 2 ≤ p) : ‖(p : ℝ)⁻¹‖ < 1 := by
  have hp2 : 2 ≤ (p : ℝ) := by exact_mod_cast hp
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact (inv_lt_one₀ (by linarith : 0 < (p : ℝ))).mpr (by linarith)

private theorem primePower_reciprocal_hasSum {p : ℕ} (hp : 2 ≤ p) :
    HasSum (fun j : ℕ => 1 / (p : ℝ) ^ (j + 2)) (1 / ((p : ℝ) * ((p : ℝ) - 1))) := by
  have hp2 : 2 ≤ (p : ℝ) := by exact_mod_cast hp
  have hp0 : (p : ℝ) ≠ 0 := by linarith
  have h := (hasSum_geometric_of_norm_lt_one (inv_prime_norm_lt_one hp)).mul_left ((p : ℝ)⁻¹ ^ (2 : ℕ))
  convert h using 1
  · funext j
    simp only [pow_add, one_div, mul_inv_rev, inv_pow]
  · field_simp

/-- The odd-weighted geometric series, evaluated at the reciprocal of the fixed prime.
Math Workspace anchor: h-bc6642c587a72fa1 -/
theorem primeRepeatedCount_series_hasSum {p : ℕ} (hp : 2 ≤ p) :
    HasSum (fun j : ℕ => (2 * (j : ℝ) + 1) / (p : ℝ) ^ (j + 2))
      (((p : ℝ) + 1) / ((p : ℝ) * ((p : ℝ) - 1) ^ 2)) := by
  have hp2 : 2 ≤ (p : ℝ) := by exact_mod_cast hp
  have hp0 : (p : ℝ) ≠ 0 := by linarith
  have h := (((hasSum_coe_mul_geometric_of_norm_lt_one (inv_prime_norm_lt_one hp)).mul_left (2 : ℝ)).add
    (hasSum_geometric_of_norm_lt_one (inv_prime_norm_lt_one hp))).mul_left ((p : ℝ)⁻¹ ^ (2 : ℕ))
  convert h using 1
  · funext j
    simp only [pow_add, inv_pow, div_eq_mul_inv, mul_inv_rev]
    ring
  · have hsub : (1 - (p : ℝ)⁻¹) ≠ 0 := by
      have := (inv_lt_one₀ (by linarith : 0 < (p : ℝ))).mpr (by linarith : 1 < (p : ℝ))
      linarith
    field_simp
    ring

private noncomputable def reciprocalPrimePowerPrefix (N p : ℕ) : ℝ := ∑ j ∈ range N, 1 / (p : ℝ) ^ (j + 2)

private theorem reciprocalPrimePowerPrefix_nonneg (N p : ℕ) : 0 ≤ reciprocalPrimePowerPrefix N p :=
  sum_nonneg fun _ _ => by positivity

private theorem reciprocalPrimePowerPrefix_le (N : ℕ) {p : ℕ} (hp : 2 ≤ p) :
    reciprocalPrimePowerPrefix N p ≤ 1 / ((p : ℝ) * ((p : ℝ) - 1)) :=
  ((primePower_reciprocal_hasSum hp).summable.sum_le_tsum _ (fun _ _ => by positivity)).trans_eq
    (primePower_reciprocal_hasSum hp).tsum_eq

private theorem reciprocal_consecutive_sum_eq (m : ℕ) (hm : 1 ≤ m) :
    (∑ n ∈ Ioc 1 m, (1 : ℝ) / ((n : ℝ) * ((n : ℝ) - 1))) = 1 - 1 / (m : ℝ) := by
  induction m, hm using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    have he : Ioc 1 (m + 1) = insert (m + 1) (Ioc 1 m) := by
      ext k
      simp only [mem_Ioc, mem_insert]
      omega
    have hn : m + 1 ∉ Ioc 1 m := by simp
    have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
    rw [he, sum_insert hn, ih, Nat.cast_add, Nat.cast_one]
    rw [add_sub_cancel_right]
    field_simp [hmR.ne']
    ring

private theorem primeReciprocal_consecutive_sum_le_one (y : ℝ) :
    (∑ p ∈ primesUpToReal y, 1 / ((p : ℝ) * ((p : ℝ) - 1))) ≤ 1 := by
  let m := ⌊y⌋₊
  have hsub : primesUpToReal y ⊆ Ioc 1 m := by
    intro p hp
    have hP := mem_filter.mp hp
    exact mem_Ioc.mpr ⟨hP.2.one_lt, (mem_Ioc.mp hP.1).2⟩
  refine (sum_le_sum_of_subset_of_nonneg hsub (fun p hp _ => ?_)).trans ?_
  · have hpR : 1 < (p : ℝ) := by exact_mod_cast (mem_Ioc.mp hp).1
    exact div_nonneg zero_le_one (mul_nonneg (by positivity) (by linarith))
  · by_cases hm : 1 ≤ m
    · rw [reciprocal_consecutive_sum_eq m hm]
      exact sub_le_self _ (by positivity)
    · rw [Ioc_eq_empty_of_le (by omega : m ≤ 1), sum_empty]
      norm_num

/-- The sum of squared prime reciprocals is uniformly bounded by one.
Math Workspace anchor: h-9c7d375af1fb60ae -/
theorem primeReciprocal_square_sum_le_one (y : ℝ) :
    (∑ p ∈ primesUpToReal y, (1 / (p : ℝ)) ^ 2) ≤ 1 := by
  refine (sum_le_sum fun p hp => ?_).trans (primeReciprocal_consecutive_sum_le_one y)
  have hp2 : 2 ≤ (p : ℝ) := by exact_mod_cast (mem_primesUpToReal.mp hp).1.two_le
  have hp0 : 0 < (p : ℝ) := by linarith
  rw [div_pow, one_pow]
  exact div_le_div_of_nonneg_left zero_le_one (mul_pos hp0 (by linarith)) (by nlinarith)

private theorem reciprocalPrimePowerPrefix_sum_le_one (N : ℕ) :
    (∑ p ∈ primesUpToReal N, reciprocalPrimePowerPrefix N p) ≤ 1 :=
  (sum_le_sum fun _ hp => reciprocalPrimePowerPrefix_le N (mem_primesUpToReal.mp hp).1.two_le).trans
    (primeReciprocal_consecutive_sum_le_one N)

private theorem primeRepeatedCount_mean_le_prefix {N p : ℕ} (hN : 0 < N) (hp : p.Prime) :
    uniformNatMean N (fun n => (primeRepeatedCount p n : ℝ)) ≤ reciprocalPrimePowerPrefix N p := by
  rw [primeRepeatedCount_mean_formula N hp, reciprocalPrimePowerPrefix]
  refine sum_le_sum fun j _ => ?_
  have hb := (uniformNatMean_divisorIndicator_rounding hN (pow_pos hp.pos (j + 2))).1
  push_cast at hb
  exact sub_nonneg.mp hb

/-- The mean number of repeat occurrences is at most one.
Math Workspace anchor: h-a7255a632193e63d -/
theorem primeRepeated_mean_le_one {N : ℕ} (hN : 0 < N) :
    uniformNatMean N (fun n => (Ω n : ℝ) - (ω n : ℝ)) ≤ 1 := by
  rw [show uniformNatMean N (fun n => (Ω n : ℝ) - (ω n : ℝ)) =
      uniformNatMean N (fun n => ∑ p ∈ primesUpToReal N, (primeRepeatedCount p n : ℝ)) from
    UniformNatMean.congr fun n hn => primeRepeatedCount_sum (mem_Ioc.mp hn).1 (mem_Ioc.mp hn).2,
    UniformNatMean.sum]
  exact (sum_le_sum fun p hp => primeRepeatedCount_mean_le_prefix hN (mem_primesUpToReal.mp hp).1).trans
    (reciprocalPrimePowerPrefix_sum_le_one N)

/-- The odd weights at the geometric ratio one half sum to six.
Math Workspace anchor: h-a7255a632193e63d -/
theorem odd_weight_half_hasSum : HasSum (fun j : ℕ => (2 * (j : ℝ) + 1) * (1 / 2 : ℝ) ^ j) 6 := by
  have h := (primeRepeatedCount_series_hasSum (p := 2) (by decide)).mul_left 4
  norm_num only [Nat.cast_ofNat] at h
  convert h using 1
  · funext j
    rw [pow_add, one_div_pow]
    ring

private theorem primeRepeatedCount_square_mean_le {N p : ℕ} (hN : 0 < N) (hp : p.Prime) :
    uniformNatMean N (fun n => (primeRepeatedCount p n : ℝ) ^ 2) ≤ 6 * (1 / (p : ℝ)) ^ 2 := by
  have hpR : 2 ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hp0 : 0 < (p : ℝ) := by linarith
  have h₂ := odd_weight_half_hasSum.mul_left ((1 / (p : ℝ)) ^ 2)
  have h := h₂.summable.sum_le_tsum (range N) (fun _ _ => by positivity)
  rw [h₂.tsum_eq] at h
  rw [primeRepeatedCount_square_mean_formula N hp]
  refine (sum_le_sum fun j _ => ?_).trans (h.trans_eq (by ring))
  have hf : uniformNatMean N (divisorIndicator (p ^ (j + 2))) ≤ 1 / (p : ℝ) ^ (j + 2) := by
    have hf := (uniformNatMean_divisorIndicator_rounding hN (pow_pos hp.pos (j + 2))).1
    push_cast at hf
    exact sub_nonneg.mp hf
  have hinv := reciprocal_prime_le_half hp
  have hbound := pow_le_pow_left₀ (by positivity : 0 ≤ 1 / (p : ℝ)) hinv j
  calc
    _ ≤ (2 * (j : ℝ) + 1) * (1 / (p : ℝ) ^ (j + 2)) := mul_le_mul_of_nonneg_left hf (by positivity)
    _ = (1 / (p : ℝ)) ^ 2 * ((2 * (j : ℝ) + 1) * (1 / (p : ℝ)) ^ j) := by
      simp only [pow_add, one_div_pow]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hbound (by positivity)) (by positivity)

private theorem primeRepeatedCount_cross_mean_le {N p q : ℕ} (hN : 0 < N)
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    uniformNatMean N (fun n => (primeRepeatedCount p n : ℝ) * (primeRepeatedCount q n : ℝ)) ≤
      reciprocalPrimePowerPrefix N p * reciprocalPrimePowerPrefix N q := by
  have he : uniformNatMean N (fun n => (primeRepeatedCount p n : ℝ) * (primeRepeatedCount q n : ℝ)) =
      uniformNatMean N (fun n => ∑ i ∈ range N, ∑ j ∈ range N,
        divisorIndicator (p ^ (i + 2)) n * divisorIndicator (q ^ (j + 2)) n) := by
    refine UniformNatMean.congr fun n hn => ?_
    obtain ⟨hn0, hnN⟩ := mem_Ioc.mp hn
    rw [primeRepeatedCount_eq_indicators hp hn0 hnN, primeRepeatedCount_eq_indicators hq hn0 hnN, sum_mul_sum]
  rw [he, UniformNatMean.sum, reciprocalPrimePowerPrefix, reciprocalPrimePowerPrefix, sum_mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [UniformNatMean.sum]
  refine sum_le_sum fun j _ => ?_
  have hc : (p ^ (i + 2)).Coprime (q ^ (j + 2)) := Nat.coprime_pow_primes _ _ hp hq hpq
  rw [show uniformNatMean N (fun n => divisorIndicator (p ^ (i + 2)) n * divisorIndicator (q ^ (j + 2)) n) =
      uniformNatMean N (divisorIndicator (p ^ (i + 2) * q ^ (j + 2))) from
    UniformNatMean.congr fun n _ => divisorIndicator_mul_of_coprime hc n,
    one_div_mul_one_div, ← Nat.cast_pow, ← Nat.cast_pow, ← Nat.cast_mul]
  exact sub_nonneg.mp (uniformNatMean_divisorIndicator_rounding hN (Nat.mul_pos (pow_pos hp.pos _) (pow_pos hq.pos _))).1

/-- The two-prime terms and the one-prime terms contribute at most one and six, respectively.
Math Workspace anchor: h-a7255a632193e63d -/
theorem primeRepeated_square_mean_le_seven {N : ℕ} (hN : 0 < N) :
    uniformNatMean N (fun n => ((Ω n : ℝ) - (ω n : ℝ)) ^ 2) ≤ 7 := by
  let P := primesUpToReal N
  let F (p n : ℕ) := (primeRepeatedCount p n : ℝ)
  let A := reciprocalPrimePowerPrefix N
  have hF : uniformNatMean N (fun n => ((Ω n : ℝ) - (ω n : ℝ)) ^ 2) =
      uniformNatMean N (fun n => (∑ p ∈ P, F p n) ^ 2) := by
    refine UniformNatMean.congr fun n hn => ?_
    rw [primeRepeatedCount_sum (mem_Ioc.mp hn).1 (mem_Ioc.mp hn).2]
  have hRow (p : ℕ) (hp : p ∈ P) :
      (∑ q ∈ P, uniformNatMean N (fun n => F p n * F q n)) ≤
        6 * (1 / (p : ℝ)) ^ 2 + ∑ q ∈ P, A p * A q := by
    have hp' := (mem_primesUpToReal.mp hp).1
    have hdiag : uniformNatMean N (fun n => F p n * F p n) ≤ 6 * (1 / (p : ℝ)) ^ 2 := by
      simpa only [pow_two, F] using primeRepeatedCount_square_mean_le hN hp'
    calc
      _ = uniformNatMean N (fun n => F p n * F p n) +
          ∑ q ∈ P.erase p, uniformNatMean N (fun n => F p n * F q n) := by
        rw [add_comm, sum_erase_add _ _ hp]
      _ ≤ 6 * (1 / (p : ℝ)) ^ 2 + ∑ q ∈ P.erase p, A p * A q := by
        refine add_le_add hdiag (sum_le_sum fun q hq => ?_)
        obtain ⟨hne, hq⟩ := mem_erase.mp hq
        exact primeRepeatedCount_cross_mean_le hN hp' (mem_primesUpToReal.mp hq).1 hne.symm
      _ ≤ _ := add_le_add_right
        (sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (fun q _ _ =>
          mul_nonneg (reciprocalPrimePowerPrefix_nonneg N p) (reciprocalPrimePowerPrefix_nonneg N q))) _
  have hA0 : 0 ≤ ∑ p ∈ P, A p := sum_nonneg fun p _ => reciprocalPrimePowerPrefix_nonneg N p
  have hA1 : (∑ p ∈ P, A p) ≤ 1 := reciprocalPrimePowerPrefix_sum_le_one N
  have hOne : (∑ p ∈ P, A p) ^ 2 ≤ 1 := by simpa using pow_le_pow_left₀ hA0 hA1 2
  rw [hF, UniformNatMean.sum_square]
  refine (sum_le_sum hRow).trans ?_
  rw [sum_add_distrib, ← mul_sum, ← sum_mul_sum, ← pow_two]
  have hSix := mul_le_mul_of_nonneg_left (primeReciprocal_square_sum_le_one (N : ℝ)) (by norm_num : (0 : ℝ) ≤ 6)
  linarith [hSix, hOne]

/-! ## The finite examples and the fixed-prime limit -/

/-- The prime and higher prime-power cutoff sets, with their corresponding multiple counts.
Math Workspace anchor: h-7738af03dade28b3 -/
theorem primeDivisor_twelve_multiple_tables :
    primesUpToReal 12 = {2, 3, 5, 7, 11} ∧
    ((Ioc (0 : ℕ) 12).filter (fun n => IsPrimePow n ∧ ¬ n.Prime)) = {4, 8, 9} ∧
    [12 / 2, 12 / 3, 12 / 5, 12 / 7, 12 / 11] = ([6, 4, 2, 1, 1] : List ℕ) ∧
    [12 / 4, 12 / 8, 12 / 9] = ([3, 1, 1] : List ℕ) := by
  refine ⟨?_, by decide +kernel, by decide, by decide⟩
  rw [primesUpToReal, show ⌊(12 : ℝ)⌋₊ = 12 by norm_num]
  decide

/-- The two means at twelve, evaluated by summing multiple counts rather than factoring the sample.
Math Workspace anchor: h-7738af03dade28b3 -/
theorem primeDivisor_twelve_means :
    uniformNatMean 12 (fun n => (ω n : ℝ)) = (7 / 6 : ℝ) ∧
      uniformNatMean 12 (fun n => (Ω n : ℝ)) = (19 / 12 : ℝ) := by
  have hP := primeDivisor_twelve_multiple_tables.1
  have hSmall : (∑ p ∈ primesUpToReal 12, 12 / p) = 14 := by rw [hP]; decide +kernel
  have hHigh : (∑ p ∈ primesUpToReal 12, ∑ j ∈ range 12, 12 / p ^ (j + 2)) = 5 := by rw [hP]; decide +kernel
  have hw : uniformNatMean 12 (fun n => (ω n : ℝ)) = 7 / 6 := by
    rw [cardDistinctFactors_mean_formula, ← sum_div, ← Nat.cast_sum]
    simp only [Nat.cast_ofNat]
    rw [hSmall]
    norm_num
  have hd : uniformNatMean 12 (fun n => (Ω n : ℝ) - (ω n : ℝ)) = 5 / 12 := by
    have he : uniformNatMean 12 (fun n => (Ω n : ℝ) - (ω n : ℝ)) =
        uniformNatMean 12 (fun n => ∑ p ∈ primesUpToReal 12, (primeRepeatedCount p n : ℝ)) :=
      UniformNatMean.congr fun n hn => primeRepeatedCount_sum (mem_Ioc.mp hn).1 (mem_Ioc.mp hn).2
    rw [he, UniformNatMean.sum]
    have hs : (∑ p ∈ primesUpToReal 12, uniformNatMean 12 (fun n => (primeRepeatedCount p n : ℝ))) =
        ∑ p ∈ primesUpToReal 12, ∑ j ∈ range 12, ((12 / p ^ (j + 2) : ℕ) : ℝ) / 12 := by
      refine sum_congr rfl fun p hp => ?_
      rw [primeRepeatedCount_mean_formula 12 (mem_primesUpToReal.mp hp).1]
      simp only [uniformNatMean_divisorIndicator, Nat.cast_ofNat]
    rw [hs]
    simp only [← sum_div, ← Nat.cast_sum, hHigh, Nat.cast_ofNat]
  rw [UniformNatMean.sub, hw] at hd
  exact ⟨hw, by linarith⟩

/-- For a fixed prime the repeat count's second moment tends to the stated rational expression.
Math Workspace anchor: h-bc6642c587a72fa1 -/
theorem primeRepeatedCount_square_mean_tendsto {p : ℕ} (hp : p.Prime) :
    Tendsto (fun N : ℕ => uniformNatMean N (fun n => (primeRepeatedCount p n : ℝ) ^ 2)) atTop
      (𝓝 (((p : ℝ) + 1) / ((p : ℝ) * ((p : ℝ) - 1) ^ 2))) := by
  let F (N j : ℕ) := (2 * (j : ℝ) + 1) * uniformNatMean N (divisorIndicator (p ^ (j + 2)))
  let G (j : ℕ) := (2 * (j : ℝ) + 1) / (p : ℝ) ^ (j + 2)
  have hG := primeRepeatedCount_series_hasSum hp.two_le
  have hlimit (j : ℕ) : Tendsto (fun N => F N j) atTop (𝓝 (G j)) := by
    have h := (uniformNatMean_divisorIndicator_tendsto (pow_pos hp.pos (j + 2))).const_mul (2 * (j : ℝ) + 1)
    simpa only [F, G, Nat.cast_pow, mul_one_div] using h
  have hbound : ∀ᶠ N : ℕ in atTop, ∀ j : ℕ, ‖F N j‖ ≤ G j := by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
    intro j
    have hf := sub_nonneg.mp (uniformNatMean_divisorIndicator_rounding hN (pow_pos hp.pos (j + 2))).1
    have h0 : 0 ≤ uniformNatMean N (divisorIndicator (p ^ (j + 2))) := by rw [uniformNatMean_divisorIndicator]; positivity
    have hF0 : 0 ≤ F N j := mul_nonneg (by positivity) h0
    rw [Real.norm_eq_abs, abs_of_nonneg hF0]
    simpa only [F, G, mul_one_div, Nat.cast_pow] using mul_le_mul_of_nonneg_left hf (by positivity : 0 ≤ 2 * (j : ℝ) + 1)
  have he (N : ℕ) : (∑' j, F N j) = uniformNatMean N (fun n => (primeRepeatedCount p n : ℝ) ^ 2) := by
    rw [tsum_eq_sum (s := range N), primeRepeatedCount_square_mean_formula N hp]
    intro j hj
    have hge : N ≤ j := Nat.le_of_not_gt (fun h => hj (mem_range.mpr h))
    have hlt : N < p ^ (j + 2) := (hge.trans (by omega : j ≤ j + 2)).trans_lt (Nat.lt_pow_self hp.one_lt)
    simp [F, uniformNatMean_divisorIndicator, Nat.div_eq_of_lt hlt]
  have h := tendsto_tsum_of_dominated_convergence hG.summable hlimit hbound
  rw [hG.tsum_eq] at h
  exact h.congr he

end MathLibrary.ClassicalNumberTheory
