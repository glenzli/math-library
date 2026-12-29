import MathLibrary.ClassicalNumberTheory.PrimeMertensEstimates
import Mathlib.Algebra.BigOperators.Expect

/-! # Uniform sampling of prime divisors in an initial interval -/

namespace MathLibrary.ClassicalNumberTheory

open ArithmeticFunction Filter Finset Real
open scoped ArithmeticFunction.omega ArithmeticFunction.Omega BigOperators Topology

/-! ## The finite uniform expectation -/

/-- Average a real-valued function over the positive integers up to `N`.
Math Workspace anchor: h-33fd77e7fc33ace2 -/
noncomputable def uniformNatMean (N : ℕ) (f : ℕ → ℝ) : ℝ := (Ioc 0 N).expect f

/-- Cardinality of an event divided by the sample size.
Math Workspace anchor: h-9c7d375af1fb60ae -/
noncomputable def uniformNatProportion (N : ℕ) (event : ℕ → Prop) : ℝ := by
  classical
  exact (((Ioc 0 N).filter event).card : ℝ) / N

/-- The sample average, with the exact denominator of the textbook.
Math Workspace anchor: h-33fd77e7fc33ace2 -/
theorem uniformNatMean_eq_sum_div (N : ℕ) (f : ℕ → ℝ) :
    uniformNatMean N f = (∑ n ∈ Ioc 0 N, f n) / (N : ℝ) := by
  rw [uniformNatMean, expect_eq_sum_div_card, Nat.card_Ioc, Nat.sub_zero]

namespace UniformNatMean

/-- The mean depends only on the values in the sampling interval.
Math Workspace anchor: h-33fd77e7fc33ace2 -/
theorem congr {N : ℕ} {f g : ℕ → ℝ} (h : ∀ n ∈ Ioc 0 N, f n = g n) :
    uniformNatMean N f = uniformNatMean N g := Finset.expect_congr rfl h

/-- Pointwise order on the sampling interval is preserved by the mean.
Math Workspace anchor: h-9c7d375af1fb60ae -/
theorem mono {N : ℕ} {f g : ℕ → ℝ} (h : ∀ n ∈ Ioc 0 N, f n ≤ g n) :
    uniformNatMean N f ≤ uniformNatMean N g := by
  simp only [uniformNatMean_eq_sum_div]
  exact div_le_div_of_nonneg_right (sum_le_sum h) (Nat.cast_nonneg N)

/-- A nonnegative function on the sampling interval has nonnegative mean.
Math Workspace anchor: h-9c7d375af1fb60ae -/
theorem nonneg {N : ℕ} {f : ℕ → ℝ} (h : ∀ n ∈ Ioc 0 N, 0 ≤ f n) : 0 ≤ uniformNatMean N f := by
  rw [uniformNatMean_eq_sum_div]
  exact div_nonneg (sum_nonneg h) (Nat.cast_nonneg N)

/-- On a nonempty sample the mean of a constant is that constant.
Math Workspace anchor: h-9c7d375af1fb60ae -/
theorem const {N : ℕ} (hN : 0 < N) (c : ℝ) : uniformNatMean N (fun _ => c) = c :=
  expect_const ⟨N, mem_Ioc.mpr ⟨hN, le_rfl⟩⟩ c

/-- The sample mean distributes over addition.
Math Workspace anchor: h-9c7d375af1fb60ae -/
theorem add (N : ℕ) (f g : ℕ → ℝ) :
    uniformNatMean N (fun n => f n + g n) = uniformNatMean N f + uniformNatMean N g :=
  expect_add_distrib _ _ _

/-- The sample mean distributes over subtraction.
Math Workspace anchor: h-9c7d375af1fb60ae -/
theorem sub (N : ℕ) (f g : ℕ → ℝ) :
    uniformNatMean N (fun n => f n - g n) = uniformNatMean N f - uniformNatMean N g :=
  expect_sub_distrib _ _ _

/-- Constant factors commute with the sample mean.
Math Workspace anchor: h-9c7d375af1fb60ae -/
theorem const_mul (N : ℕ) (c : ℝ) (f : ℕ → ℝ) :
    uniformNatMean N (fun n => c * f n) = c * uniformNatMean N f :=
  (mul_expect _ _ _).symm

/-- The mean commutes with the finite sum over the indexing set.
Math Workspace anchor: h-33fd77e7fc33ace2 -/
theorem sum {ι : Type*} (N : ℕ) (S : Finset ι) (f : ι → ℕ → ℝ) :
    uniformNatMean N (fun n => ∑ i ∈ S, f i n) = ∑ i ∈ S, uniformNatMean N (f i) :=
  expect_sum_comm (Ioc 0 N) S (fun n i => f i n)

/-- Expanding a square of finite sums gives the pairwise moments.
Math Workspace anchor: h-9c7d375af1fb60ae -/
theorem sum_square {ι : Type*} (N : ℕ) (S : Finset ι) (f : ι → ℕ → ℝ) :
    uniformNatMean N (fun n => (∑ i ∈ S, f i n) ^ 2) =
      ∑ i ∈ S, ∑ j ∈ S, uniformNatMean N (fun n => f i n * f j n) := by
  simp only [pow_two, sum_mul_sum, sum]

/-- Cauchy–Schwarz for the actual uniform sample.
Math Workspace anchor: h-9c7d375af1fb60ae -/
theorem abs_mul_le {N : ℕ} (hN : 0 < N) (f g : ℕ → ℝ) :
    |uniformNatMean N (fun n => f n * g n)| ≤
      √(uniformNatMean N (fun n => f n ^ 2)) * √(uniformNatMean N (fun n => g n ^ 2)) := by
  have hN0 : 0 < (N : ℝ) := by exact_mod_cast hN
  have hfs : 0 ≤ ∑ n ∈ Ioc 0 N, f n ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have hgs : 0 ≤ ∑ n ∈ Ioc 0 N, g n ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have hraw : |∑ n ∈ Ioc 0 N, f n * g n| ≤ √(∑ n ∈ Ioc 0 N, f n ^ 2) * √(∑ n ∈ Ioc 0 N, g n ^ 2) := by
    calc
      _ ≤ ∑ n ∈ Ioc 0 N, |f n| * |g n| := by
        simpa only [abs_mul] using abs_sum_le_sum_abs (fun n => f n * g n) (Ioc 0 N)
      _ ≤ _ := by
        simpa only [sq_abs] using Real.sum_mul_le_sqrt_mul_sqrt (Ioc 0 N) (fun n => |f n|) (fun n => |g n|)
  simp only [uniformNatMean_eq_sum_div, abs_div, abs_of_pos hN0, Real.sqrt_div hfs, Real.sqrt_div hgs]
  exact (div_le_div_of_nonneg_right hraw hN0.le).trans_eq (by
    rw [div_mul_div_comm, ← pow_two, Real.sq_sqrt hN0.le])

end UniformNatMean

/-- The event proportion is the mean of its indicator.
Math Workspace anchor: h-9c7d375af1fb60ae -/
theorem uniformNatProportion_eq_mean (N : ℕ) (event : ℕ → Prop) :
    uniformNatProportion N event = uniformNatMean N (fun n => @ite ℝ (event n) (Classical.propDecidable _) 1 0) := by
  classical
  rw [uniformNatProportion, uniformNatMean_eq_sum_div, ← sum_filter]
  simp

/-- An event proportion is nonnegative.
Math Workspace anchor: h-9c7d375af1fb60ae -/
theorem uniformNatProportion_nonneg (N : ℕ) (event : ℕ → Prop) : 0 ≤ uniformNatProportion N event := by
  unfold uniformNatProportion
  positivity

/-- Event inclusion on the sampling interval implies an inequality of proportions.
Math Workspace anchor: h-9c7d375af1fb60ae -/
theorem uniformNatProportion_mono {N : ℕ} {P Q : ℕ → Prop}
    (h : ∀ n ∈ Ioc 0 N, P n → Q n) : uniformNatProportion N P ≤ uniformNatProportion N Q := by
  classical
  rw [uniformNatProportion_eq_mean, uniformNatProportion_eq_mean]
  refine UniformNatMean.mono fun n hn => ?_
  by_cases hp : P n <;> by_cases hq : Q n <;> simp_all

/-- An event covered by two others has proportion at most their sum.
Math Workspace anchor: h-9b5614e93ef8298d -/
theorem uniformNatProportion_le_add {N : ℕ} {P Q R : ℕ → Prop}
    (h : ∀ n ∈ Ioc 0 N, P n → Q n ∨ R n) :
    uniformNatProportion N P ≤ uniformNatProportion N Q + uniformNatProportion N R := by
  classical
  rw [uniformNatProportion_eq_mean, uniformNatProportion_eq_mean, uniformNatProportion_eq_mean, ← UniformNatMean.add]
  refine UniformNatMean.mono fun n hn => ?_
  by_cases hp : P n
  · have ho := h n hn hp
    by_cases hq : Q n <;> by_cases hr : R n <;> simp_all
  · simp only [if_neg hp]
    split_ifs <;> norm_num

/-- Bounding the event indicator by a normalized square gives the finite Chebyshev estimate.
Math Workspace anchor: h-9c7d375af1fb60ae -/
theorem uniformNatProportion_abs_gt_le {N : ℕ} {r : ℝ} (hr : 0 < r) (f : ℕ → ℝ) :
    uniformNatProportion N (fun n => r < |f n|) ≤ uniformNatMean N (fun n => f n ^ 2) / r ^ 2 := by
  classical
  rw [uniformNatProportion_eq_mean, div_eq_inv_mul, ← UniformNatMean.const_mul]
  refine UniformNatMean.mono fun n _ => ?_
  by_cases he : r < |f n|
  · rw [if_pos he, inv_mul_eq_div, le_div_iff₀ (by positivity)]
    simpa only [one_mul, sq_abs] using pow_le_pow_left₀ hr.le he.le 2
  · rw [if_neg he]
    positivity

/-! ## Single and joint divisibility frequencies -/

/-- The zero-one indicator of divisibility by `d`.
Math Workspace anchor: h-33fd77e7fc33ace2 -/
def divisorIndicator (d n : ℕ) : ℝ := if d ∣ n then 1 else 0

/-- A divisibility indicator is zero or one and equals its square.
Math Workspace anchor: h-9c7d375af1fb60ae -/
theorem divisorIndicator_sq (d n : ℕ) : divisorIndicator d n ^ 2 = divisorIndicator d n := by
  by_cases h : d ∣ n <;> simp [divisorIndicator, h]

/-- Simultaneous divisibility by coprime factors is divisibility by their product.
Math Workspace anchor: h-9c7d375af1fb60ae -/
theorem divisorIndicator_mul_of_coprime {a b : ℕ} (h : a.Coprime b) (n : ℕ) :
    divisorIndicator a n * divisorIndicator b n = divisorIndicator (a * b) n := by
  have hd : a * b ∣ n ↔ a ∣ n ∧ b ∣ n :=
    ⟨fun h => ⟨(dvd_mul_right _ _).trans h, (dvd_mul_left _ _).trans h⟩,
      fun hab => h.mul_dvd_of_dvd_of_dvd hab.1 hab.2⟩
  by_cases ha : a ∣ n <;> by_cases hb : b ∣ n <;> simp [divisorIndicator, hd, ha, hb]

/-- Count multiples in the uniform sample.
Math Workspace anchor: h-33fd77e7fc33ace2 -/
theorem uniformNatMean_divisorIndicator (N d : ℕ) :
    uniformNatMean N (divisorIndicator d) = ((N / d : ℕ) : ℝ) / N := by
  rw [uniformNatMean_eq_sum_div]
  simp only [divisorIndicator, ← sum_filter]
  simp [card_multiples_Ioc]

/-- Replacing the quotient floor by the unrounded quotient changes a frequency by at most `1/N`.
Math Workspace anchor: h-33fd77e7fc33ace2 -/
theorem uniformNatMean_divisorIndicator_rounding {N d : ℕ} (hN : 0 < N) (hd : 0 < d) :
    0 ≤ 1 / (d : ℝ) - uniformNatMean N (divisorIndicator d) ∧
      1 / (d : ℝ) - uniformNatMean N (divisorIndicator d) ≤ 1 / (N : ℝ) := by
  have hN0 : 0 < (N : ℝ) := by exact_mod_cast hN
  have hf : N / d = ⌊(N : ℝ) / (d : ℝ)⌋₊ := by simp [Nat.floor_div_natCast]
  rw [uniformNatMean_divisorIndicator, hf]
  have he : 1 / (d : ℝ) - (⌊(N : ℝ) / (d : ℝ)⌋₊ : ℝ) / N =
      (((N : ℝ) / d) - (⌊(N : ℝ) / (d : ℝ)⌋₊ : ℝ)) / N := by
    rw [sub_div, div_right_comm, div_self hN0.ne']
  rw [he]
  exact ⟨div_nonneg (sub_nonneg.mpr (Nat.floor_le (by positivity))) hN0.le,
    div_le_div_of_nonneg_right (by linarith [Nat.lt_floor_add_one ((N : ℝ) / d)]) hN0.le⟩

/-- The difference from the reciprocal is bounded in absolute value.
Math Workspace anchor: h-33fd77e7fc33ace2 -/
theorem uniformNatMean_divisorIndicator_abs_error {N d : ℕ} (hN : 0 < N) (hd : 0 < d) :
    |uniformNatMean N (divisorIndicator d) - 1 / (d : ℝ)| ≤ 1 / (N : ℝ) := by
  rw [abs_sub_comm, abs_of_nonneg (uniformNatMean_divisorIndicator_rounding hN hd).1]
  exact (uniformNatMean_divisorIndicator_rounding hN hd).2

/-- For every fixed positive divisor the sampled frequency tends to its reciprocal.
Math Workspace anchor: h-bc6642c587a72fa1 -/
theorem uniformNatMean_divisorIndicator_tendsto {d : ℕ} (hd : 0 < d) :
    Tendsto (fun N : ℕ => uniformNatMean N (divisorIndicator d)) atTop (𝓝 (1 / (d : ℝ))) := by
  have h0 : Tendsto (fun N : ℕ => 1 / (N : ℝ)) atTop (𝓝 0) := tendsto_const_div_atTop_nhds_zero_nat 1
  have hc : Tendsto (fun N : ℕ => uniformNatMean N (divisorIndicator d) - 1 / (d : ℝ)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    refine tendsto_const_nhds.squeeze' h0 (Eventually.of_forall fun _ => abs_nonneg _) ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    exact uniformNatMean_divisorIndicator_abs_error hN hd
  simpa only [sub_add_cancel, zero_add] using hc.add_const (1 / (d : ℝ))

/-- A prime reciprocal is at most one half.
Math Workspace anchor: h-9c7d375af1fb60ae -/
theorem reciprocal_prime_le_half {p : ℕ} (hp : p.Prime) : 1 / (p : ℝ) ≤ 1 / 2 :=
  one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hp.two_le)

private theorem uniformNatMean_centered_product {N p q : ℕ} (hN : 0 < N) (r s : ℝ) :
    uniformNatMean N (fun n => (divisorIndicator p n - r) * (divisorIndicator q n - s)) =
      uniformNatMean N (fun n => divisorIndicator p n * divisorIndicator q n) -
        s * uniformNatMean N (divisorIndicator p) - r * uniformNatMean N (divisorIndicator q) + r * s := by
  have he (n : ℕ) : (divisorIndicator p n - r) * (divisorIndicator q n - s) =
      divisorIndicator p n * divisorIndicator q n - s * divisorIndicator p n - r * divisorIndicator q n + r * s := by ring
  simp_rw [he]
  rw [UniformNatMean.add, UniformNatMean.sub, UniformNatMean.sub, UniformNatMean.const_mul,
    UniformNatMean.const_mul, UniformNatMean.const hN]

/-- A single centered prime indicator has the Bernoulli second moment with a rounding remainder.
Math Workspace anchor: h-9c7d375af1fb60ae -/
theorem primeIndicator_diagonal_error {N p : ℕ} (hN : 0 < N) (hp : p.Prime) :
    |uniformNatMean N (fun n => (divisorIndicator p n - 1 / (p : ℝ)) ^ 2) -
      (1 / (p : ℝ)) * (1 - 1 / (p : ℝ))| ≤ 1 / (N : ℝ) := by
  let r := 1 / (p : ℝ)
  let A := uniformNatMean N (divisorIndicator p)
  have he : uniformNatMean N (fun n => (divisorIndicator p n - r) ^ 2) =
      A - r * A - r * A + r * r := by
    simp only [pow_two, uniformNatMean_centered_product hN]
    have ht : uniformNatMean N (fun n => divisorIndicator p n * divisorIndicator p n) = A := by
      exact UniformNatMean.congr fun n _ => by rw [← pow_two, divisorIndicator_sq]
    rw [ht]
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hr₂ : r ≤ 1 / 2 := reciprocal_prime_le_half hp
  change |uniformNatMean N (fun n => (divisorIndicator p n - r) ^ 2) - r * (1 - r)| ≤ _
  rw [he, show A - r * A - r * A + r * r - r * (1 - r) = (1 - 2 * r) * (A - r) by ring,
    abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 - 2 * r)]
  exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith)).trans
    (uniformNatMean_divisorIndicator_abs_error hN hp.pos)

/-- The joint centered moment for two different prime divisors is bounded by `2/N`.
Math Workspace anchor: h-9c7d375af1fb60ae -/
theorem primeIndicator_offDiagonal_error {N p q : ℕ} (hN : 0 < N) (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    |uniformNatMean N (fun n => (divisorIndicator p n - 1 / (p : ℝ)) *
      (divisorIndicator q n - 1 / (q : ℝ)))| ≤ 2 / (N : ℝ) := by
  let r := 1 / (p : ℝ)
  let s := 1 / (q : ℝ)
  let A := uniformNatMean N (divisorIndicator p)
  let B := uniformNatMean N (divisorIndicator q)
  let J := uniformNatMean N (divisorIndicator (p * q))
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hs : 0 ≤ s := by dsimp [s]; positivity
  have hrs : r + s ≤ 1 := by linarith [reciprocal_prime_le_half hp, reciprocal_prime_le_half hq]
  have hJ : |J - r * s| ≤ 1 / (N : ℝ) := by
    have he : r * s = 1 / ((p * q : ℕ) : ℝ) := by simp only [r, s, Nat.cast_mul, one_div_mul_one_div]
    rw [he]
    exact uniformNatMean_divisorIndicator_abs_error hN (Nat.mul_pos hp.pos hq.pos)
  have hA : |A - r| ≤ 1 / (N : ℝ) := uniformNatMean_divisorIndicator_abs_error hN hp.pos
  have hB : |B - s| ≤ 1 / (N : ℝ) := uniformNatMean_divisorIndicator_abs_error hN hq.pos
  change |uniformNatMean N (fun n => (divisorIndicator p n - r) * (divisorIndicator q n - s))| ≤ _
  rw [uniformNatMean_centered_product hN,
    show uniformNatMean N (fun n => divisorIndicator p n * divisorIndicator q n) = J from
      UniformNatMean.congr fun n _ => divisorIndicator_mul_of_coprime ((Nat.coprime_primes hp hq).mpr hpq) n]
  have he : J - s * A - r * B + r * s = (J - r * s) + (-(s * (A - r)) + -(r * (B - s))) := by ring
  change |J - s * A - r * B + r * s| ≤ _
  rw [he]
  refine (abs_add_le _ _).trans ?_
  refine (add_le_add hJ (abs_add_le _ _)).trans ?_
  simp only [abs_neg, abs_mul, abs_of_nonneg hs, abs_of_nonneg hr]
  refine (add_le_add_right (add_le_add (mul_le_mul_of_nonneg_left hA hs) (mul_le_mul_of_nonneg_left hB hr)) _).trans ?_
  rw [← add_mul]
  have hN0 : 0 ≤ (1 : ℝ) / N := by positivity
  exact (add_le_add_right (mul_le_of_le_one_left hN0 (show s + r ≤ 1 by linarith)) _).trans_eq (by ring)

/-- Covariance of two divisor indicators under uniform sampling.
Math Workspace anchor: h-41c76047148024a1 -/
noncomputable def divisorIndicatorCovariance (N p q : ℕ) : ℝ :=
  uniformNatMean N (fun n => divisorIndicator p n * divisorIndicator q n) -
    uniformNatMean N (divisorIndicator p) * uniformNatMean N (divisorIndicator q)

/-- At cutoff ten the separate and joint frequencies are obtained from the multiples of two, three and six.
Math Workspace anchor: h-41c76047148024a1 -/
theorem divisorIndicator_frequencies_ten :
    uniformNatMean 10 (divisorIndicator 2) = (5 / 10 : ℝ) ∧
    uniformNatMean 10 (divisorIndicator 3) = (3 / 10 : ℝ) ∧
    uniformNatMean 10 (fun n => divisorIndicator 2 n * divisorIndicator 3 n) = (1 / 10 : ℝ) := by
  have hj : uniformNatMean 10 (fun n => divisorIndicator 2 n * divisorIndicator 3 n) = uniformNatMean 10 (divisorIndicator 6) :=
    UniformNatMean.congr fun n _ => divisorIndicator_mul_of_coprime (by decide : Nat.Coprime 2 3) n
  rw [hj]
  norm_num [uniformNatMean_divisorIndicator]

/-- The covariance is `-1/20` for the factors two and three at cutoff ten.
Math Workspace anchor: h-41c76047148024a1 -/
theorem divisorIndicatorCovariance_ten : divisorIndicatorCovariance 10 2 3 = -(1 / 20 : ℝ) := by
  obtain ⟨h₂, h₃, hj⟩ := divisorIndicator_frequencies_ten
  rw [divisorIndicatorCovariance, h₂, h₃, hj]
  norm_num

/-- The covariance remainder is bounded uniformly over distinct primes.
Math Workspace anchor: h-41c76047148024a1 -/
theorem divisorIndicatorCovariance_abs_le {N p q : ℕ} (hN : 0 < N) (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    |divisorIndicatorCovariance N p q| ≤ 3 / (N : ℝ) := by
  let r := 1 / (p : ℝ)
  let s := 1 / (q : ℝ)
  let A := uniformNatMean N (divisorIndicator p)
  let B := uniformNatMean N (divisorIndicator q)
  let J := uniformNatMean N (fun n => divisorIndicator p n * divisorIndicator q n)
  have he : divisorIndicatorCovariance N p q =
      uniformNatMean N (fun n => (divisorIndicator p n - r) * (divisorIndicator q n - s)) - (A - r) * (B - s) := by
    rw [uniformNatMean_centered_product hN, divisorIndicatorCovariance]
    change J - A * B = J - s * A - r * B + r * s - (A - r) * (B - s)
    ring
  have hN1 : 1 ≤ (N : ℝ) := by exact_mod_cast hN
  have hN0 : 0 < (N : ℝ) := by linarith
  have hA : |A - r| ≤ 1 / (N : ℝ) := uniformNatMean_divisorIndicator_abs_error hN hp.pos
  have hB : |B - s| ≤ 1 / (N : ℝ) := uniformNatMean_divisorIndicator_abs_error hN hq.pos
  have hB1 : |B - s| ≤ 1 := hB.trans ((div_le_iff₀ hN0).mpr (by simpa only [one_mul] using hN1))
  have hProd : |(A - r) * (B - s)| ≤ 1 / (N : ℝ) := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) hB1).trans hA
  rw [he, sub_eq_add_neg]
  exact (abs_add_le _ _).trans ((add_le_add (primeIndicator_offDiagonal_error hN hp hq hpq)
    (by simpa only [abs_neg] using hProd)).trans_eq (by ring))

/-! ## Counting distinct prime divisors -/

/-- The standard distinct-factor counting function is the cardinality of the prime-factor finset.
Math Workspace anchor: h-36723db59753b7fb -/
theorem cardDistinctFactors_eq_card_primeFactors (n : ℕ) : ω n = n.primeFactors.card := by
  rw [cardDistinctFactors_apply, Nat.primeFactors, List.card_toFinset]

/-- The illustrative factor counts at seventy-two.
Math Workspace anchor: h-36723db59753b7fb -/
theorem primeDivisor_counts_seventytwo : (2 : ℕ) ^ 3 * 3 ^ 2 = 72 ∧ ω 72 = 2 ∧ Ω 72 = 5 := by
  decide +kernel

/-- The number of distinct factors above a real cutoff.
Math Workspace anchor: h-9c7d375af1fb60ae -/
noncomputable def largePrimeDivisorCount (n : ℕ) (x : ℝ) : ℕ := by
  classical
  exact (n.primeFactors.filter (fun p : ℕ => x < (p : ℝ))).card

/-- The cutoff splits `ω` into the sum of the small indicators and the number of large factors.
Math Workspace anchor: h-9c7d375af1fb60ae -/
theorem cardDistinctFactors_split {n : ℕ} (hn : 0 < n) (x : ℝ) :
    (ω n : ℝ) = (∑ p ∈ primesUpToReal x, divisorIndicator p n) + (largePrimeDivisorCount n x : ℝ) := by
  classical
  have hsmall : n.primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ x) = (primesUpToReal x).filter (fun p => p ∣ n) := by
    ext p
    simp only [mem_filter, Nat.mem_primeFactors_of_ne_zero hn.ne', mem_primesUpToReal]
    tauto
  have h := card_filter_add_card_filter_not (s := n.primeFactors) (fun p : ℕ => (p : ℝ) ≤ x)
  simp only [hsmall, not_le] at h
  have hR : (((primesUpToReal x).filter (fun p => p ∣ n)).card : ℝ) + (largePrimeDivisorCount n x : ℝ) =
      (n.primeFactors.card : ℝ) := by exact_mod_cast h
  rw [cardDistinctFactors_eq_card_primeFactors, ← hR]
  simp only [divisorIndicator, ← sum_filter]
  simp

/-- Each prime contributes once for each of its multiples up to the sample size.
Math Workspace anchor: h-33fd77e7fc33ace2 -/
theorem cardDistinctFactors_mean_formula (N : ℕ) :
    uniformNatMean N (fun n => (ω n : ℝ)) = ∑ p ∈ primesUpToReal N, ((N / p : ℕ) : ℝ) / N := by
  have he : uniformNatMean N (fun n => (ω n : ℝ)) = uniformNatMean N (fun n => ∑ p ∈ primesUpToReal N, divisorIndicator p n) := by
    refine UniformNatMean.congr fun n hn => ?_
    have hl : largePrimeDivisorCount n N = 0 := by
      classical
      rw [largePrimeDivisorCount, card_eq_zero, filter_eq_empty_iff]
      exact fun p hp hl => (not_lt_of_ge (by exact_mod_cast (Nat.le_of_mem_primeFactors hp).trans (mem_Ioc.mp hn).2)) hl
    rw [cardDistinctFactors_split (mem_Ioc.mp hn).1, hl, Nat.cast_zero, add_zero]
  rw [he, UniformNatMean.sum]
  exact sum_congr rfl fun d _ => uniformNatMean_divisorIndicator _ _

/-- The proportion of primes gives an upper bound for the total prime-indicator rounding error.
Math Workspace anchor: h-33fd77e7fc33ace2 -/
theorem primeCounting_normalized_upper {N : ℕ} (hN : 2 ≤ N) :
    ((primesUpToReal N).card : ℝ) / N ≤ (1 + 8 * Real.log 2) / Real.log (N : ℝ) := by
  have hN0 : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have h := chebyshev_primeCounting_upper (by exact_mod_cast hN : 2 ≤ (N : ℝ))
  rw [primesUpToReal_card, Nat.floor_natCast]
  have hl : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have he : (1 + 8 * Real.log 2) * (N : ℝ) / Real.log (N : ℝ) =
      (1 + 8 * Real.log 2) / Real.log (N : ℝ) * N := by ring
  rw [Nat.floor_natCast, he] at h
  exact (div_le_iff₀ hN0).mpr h

/-- The combined rounding error for any selected set of primes in the cutoff.
Math Workspace anchor: h-33fd77e7fc33ace2 -/
theorem primeIndicator_sum_rounding {N : ℕ} (hN : 0 < N) {P : Finset ℕ} (hP : P ⊆ primesUpToReal N) :
    |(∑ p ∈ P, ((N / p : ℕ) : ℝ) / N) - (∑ p ∈ P, 1 / (p : ℝ))| ≤ ((primesUpToReal N).card : ℝ) / N := by
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hb : (∑ p ∈ P, |((N / p : ℕ) : ℝ) / N - 1 / (p : ℝ)|) ≤ ∑ _ ∈ P, 1 / (N : ℝ) := by
    refine sum_le_sum fun p hp => ?_
    rw [← uniformNatMean_divisorIndicator]
    exact uniformNatMean_divisorIndicator_abs_error hN (mem_primesUpToReal.mp (hP hp)).1.pos
  refine hb.trans ?_
  rw [sum_const, nsmul_eq_mul, mul_one_div]
  exact div_le_div_of_nonneg_right (by exact_mod_cast card_le_card hP) (Nat.cast_nonneg N)

/-- The mean in (9.1) with the chapter's Mertens constant and the logarithmic remainder.
Math Workspace anchor: h-33fd77e7fc33ace2 -/
theorem cardDistinctFactors_mean_isBigO :
    Asymptotics.IsBigO atTop
      (fun N : ℕ => uniformNatMean N (fun n => (ω n : ℝ)) - Real.log (Real.log (N : ℝ)) - primeMertensConstant)
      (fun N => 1 / Real.log (N : ℝ)) := by
  obtain ⟨C, _, hC⟩ := primeMertens_error_bound
  refine Asymptotics.IsBigO.of_bound (1 + 8 * Real.log 2 + C) ?_
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with N hN
  have hN0 : 0 < N := by omega
  have hN2 : 2 ≤ (N : ℝ) := by exact_mod_cast hN
  have hlog : 0 < Real.log (N : ℝ) := Real.log_pos (by linarith)
  let A := uniformNatMean N (fun n => (ω n : ℝ))
  let B := primeReciprocalPrefix N
  let L := Real.log (Real.log (N : ℝ))
  have hAB : |A - B| ≤ (1 + 8 * Real.log 2) / Real.log (N : ℝ) := by
    dsimp [A, B, primeReciprocalPrefix]
    rw [cardDistinctFactors_mean_formula]
    exact (primeIndicator_sum_rounding hN0 Subset.rfl).trans (primeCounting_normalized_upper hN)
  have hBC : |B - L - primeMertensConstant| ≤ C / Real.log (N : ℝ) := hC _ hN2
  simp only [Real.norm_eq_abs, abs_of_nonneg (one_div_nonneg.mpr hlog.le), mul_one_div]
  change |A - L - primeMertensConstant| ≤ _
  rw [show A - L - primeMertensConstant = (A - B) + (B - L - primeMertensConstant) by ring]
  exact (abs_add_le _ _).trans ((add_le_add hAB hBC).trans_eq (by ring))

end MathLibrary.ClassicalNumberTheory
