import MathLibrary.ClassicalNumberTheory.CoprimeLattice
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.NumberTheory.Chebyshev

/-! # Elementary estimates for the Chebyshev functions -/

namespace MathLibrary.ClassicalNumberTheory

open ArithmeticFunction Chebyshev Filter Finset Real
open scoped BigOperators Topology

/-! ## Prime powers -/

/-- The finite set of primes up to a real cutoff.
Math Workspace anchor: h-35ca92090fb90664 -/
noncomputable def primesUpToReal (x : ℝ) : Finset ℕ := (Ioc 0 ⌊x⌋₊).filter Nat.Prime

/-- Real cutoff membership is the integer primality condition and the real upper bound.
Math Workspace anchor: h-35ca92090fb90664 -/
theorem mem_primesUpToReal {p : ℕ} {x : ℝ} :
    p ∈ primesUpToReal x ↔ p.Prime ∧ (p : ℝ) ≤ x := by
  simp only [primesUpToReal, mem_filter, mem_Ioc]
  constructor
  · exact fun h => ⟨h.2, (Nat.le_floor_iff' h.1.1.ne').mp h.1.2⟩
  · exact fun h => ⟨⟨h.1.pos, (Nat.le_floor_iff' h.1.ne_zero).mpr h.2⟩, h.1⟩

/-- Cardinality agrees with Mathlib's prime counting function at the natural floor.
Math Workspace anchor: h-35ca92090fb90664 -/
theorem primesUpToReal_card (x : ℝ) : (primesUpToReal x).card = Nat.primeCounting ⌊x⌋₊ := by
  rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
  congr 1
  ext p
  simp only [primesUpToReal, mem_filter, mem_Ioc, mem_range_succ_iff]
  exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨h.2.pos, h.1⟩, h.2⟩⟩

private theorem primesUpToReal_card_le (x : ℝ) (hx : 0 ≤ x) : ((primesUpToReal x).card : ℝ) ≤ x := by
  have h := card_filter_le (s := Ioc (0 : ℕ) ⌊x⌋₊) Nat.Prime
  rw [Nat.card_Ioc, Nat.sub_zero] at h
  exact (by exact_mod_cast h : ((primesUpToReal x).card : ℝ) ≤ ⌊x⌋₊).trans (Nat.floor_le hx)

private theorem root_order {x : ℝ} (hx : 1 ≤ x) {j k : ℕ} (hj : 0 < j) (hjk : j ≤ k) :
    x ^ (1 / (k : ℝ)) ≤ x ^ (1 / (j : ℝ)) :=
  Real.rpow_le_rpow_of_exponent_le hx (one_div_le_one_div_of_le (by exact_mod_cast hj) (by exact_mod_cast hjk))

/-- For each prime at most `log x` is contributed by powers with exponent at least two.
Math Workspace anchor: h-406f611077f27003 -/
theorem chebyshev_prime_power_error {x : ℝ} (hx : 2 ≤ x) :
    0 ≤ ψ x - θ x ∧ ψ x - θ x ≤ √x * Real.log x := by
  classical
  let P := primesUpToReal (√x)
  let T := Icc 2 ⌊Real.log x / Real.log 2⌋₊
  let K (p : ℕ) := T.filter (fun k : ℕ => (p : ℝ) ≤ x ^ (1 / (k : ℝ)))
  have hx0 : 0 < x := by linarith
  have hl0 : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  refine ⟨sub_nonneg.mpr (Chebyshev.theta_le_psi x), ?_⟩
  have hs : ψ x - θ x = ∑ k ∈ T, θ (x ^ (1 / (k : ℝ))) := by
    rw [Chebyshev.psi_eq_theta_add_sum_theta hx, add_sub_cancel_left]
  have hθ (k : ℕ) (hk : k ∈ T) :
      θ (x ^ (1 / (k : ℝ))) = ∑ p ∈ P.filter (fun p : ℕ => (p : ℝ) ≤ x ^ (1 / (k : ℝ))), Real.log p := by
    change (∑ p ∈ primesUpToReal _, Real.log p) = _
    congr 1
    have hroot : x ^ (1 / (k : ℝ)) ≤ √x := by
      rw [Real.sqrt_eq_rpow]
      exact root_order (by linarith) (by decide : 0 < 2) (mem_Icc.mp hk).1
    ext p
    simp only [mem_filter, P, mem_primesUpToReal]
    exact ⟨fun h => ⟨⟨h.1, h.2.trans hroot⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩
  have hswap : (∑ k ∈ T, θ (x ^ (1 / (k : ℝ)))) = ∑ p ∈ P, ∑ k ∈ K p, Real.log p := by
    rw [sum_congr rfl hθ]
    simp_rw [K, sum_filter]
    exact sum_comm
  have hrow (p : ℕ) (hp : p ∈ P) : (∑ _ ∈ K p, Real.log p) ≤ Real.log x := by
    have hprime := (mem_primesUpToReal.mp hp).1
    have hp0 : 0 < (p : ℝ) := by exact_mod_cast hprime.pos
    have hpLog : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hprime.one_lt)
    have hsub : K p ⊆ Ioc 0 ⌊Real.log x / Real.log (p : ℝ)⌋₊ := by
      intro k hk
      obtain ⟨hk, hpk⟩ := mem_filter.mp hk
      have hk0 : 0 < k := by have := (mem_Icc.mp hk).1; omega
      have hkR : 0 < (k : ℝ) := by exact_mod_cast hk0
      have hpow : (p : ℝ) ^ (k : ℝ) ≤ x := by
        exact (Real.le_rpow_inv_iff_of_pos hp0.le hx0.le hkR).mp (by simpa [one_div] using hpk)
      have hlog := Real.log_le_log (by positivity : 0 < (p : ℝ) ^ (k : ℝ)) hpow
      rw [Real.log_rpow (by positivity : 0 < (p : ℝ))] at hlog
      exact mem_Ioc.mpr ⟨hk0, (Nat.le_floor_iff (div_nonneg hl0 hpLog.le)).mpr
        ((le_div_iff₀ hpLog).mpr hlog)⟩
    have hCard := card_le_card hsub
    rw [Nat.card_Ioc, Nat.sub_zero] at hCard
    have hCardR : ((K p).card : ℝ) ≤ Real.log x / Real.log (p : ℝ) :=
      (by exact_mod_cast hCard : ((K p).card : ℝ) ≤ ⌊Real.log x / Real.log (p : ℝ)⌋₊).trans
        (Nat.floor_le (div_nonneg hl0 hpLog.le))
    rw [sum_const, nsmul_eq_mul]
    exact (le_div_iff₀ hpLog).mp hCardR
  rw [hs, hswap]
  calc
    _ ≤ ∑ _ ∈ P, Real.log x := sum_le_sum hrow
    _ = (P.card : ℝ) * Real.log x := by rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (primesUpToReal_card_le _ (Real.sqrt_nonneg x)) hl0

/-! ## Central binomial coefficients -/

/-- The natural quotient difference for a divisor in a central binomial coefficient.
Math Workspace anchor: h-44fd882693fe0e33 -/
def centralBinomialFloorDiff (n d : ℕ) : ℕ := (2 * n) / d - 2 * (n / d)

private theorem centralBinomialFloorDiff_eq (n : ℕ) {d : ℕ} (hd : 0 < d) :
    centralBinomialFloorDiff n d = if d ≤ n % d + n % d then 1 else 0 := by
  simp only [centralBinomialFloorDiff, two_mul, Nat.add_div hd, Nat.add_sub_cancel_left]

private theorem centralBinomialFloorDiff_add (n : ℕ) {d : ℕ} (hd : 0 < d) :
    2 * (n / d) + centralBinomialFloorDiff n d = (2 * n) / d := by
  simp only [two_mul, centralBinomialFloorDiff_eq n hd, Nat.add_div hd]

private theorem centralBinomialFloorDiff_le_one (n : ℕ) {d : ℕ} (hd : 0 < d) :
    centralBinomialFloorDiff n d ≤ 1 := by rw [centralBinomialFloorDiff_eq n hd]; split <;> decide

private theorem centralBinomialFloorDiff_of_interval {n d : ℕ} (hnd : n < d) (hdn : d ≤ 2 * n) :
    centralBinomialFloorDiff n d = 1 := by
  have hd : 0 < d := Nat.zero_lt_of_lt hnd
  rw [centralBinomialFloorDiff_eq n hd, Nat.mod_eq_of_lt hnd, ← two_mul]
  exact if_pos hdn

/-- Terms above the upper endpoint of the binomial interval vanish.
Math Workspace anchor: h-44fd882693fe0e33 -/
theorem centralBinomialFloorDiff_of_gt {n d : ℕ} (hd : 2 * n < d) :
    centralBinomialFloorDiff n d = 0 := by
  rw [centralBinomialFloorDiff, Nat.div_eq_of_lt hd, Nat.div_eq_of_lt (by omega : n < d)]

/-- Legendre's formula for the central binomial coefficient as the sum of its quotient differences.
Math Workspace anchor: h-44fd882693fe0e33 -/
theorem centralBinomial_factorization_floor {p n b : ℕ} (hp : p.Prime) (hb : Nat.log p (2 * n) < b) :
    (Nat.centralBinom n).factorization p = ∑ k ∈ Ico 1 b, centralBinomialFloorDiff n (p ^ k) := by
  rw [Nat.centralBinom_eq_two_mul_choose, two_mul] at *
  rw [Nat.factorization_choose' hp hb, card_eq_sum_ones, sum_filter]
  exact sum_congr rfl fun k _ => by rw [centralBinomialFloorDiff_eq n (pow_pos hp.pos _)]

private theorem log_factorial_eq_sum_log (m : ℕ) :
    Real.log (m.factorial : ℝ) = ∑ k ∈ Ioc 0 m, Real.log (k : ℝ) := by
  have he : Ico 1 (m + 1) = Ioc (0 : ℕ) m := by
    ext k
    simp only [mem_Ico, mem_Ioc]
    omega
  rw [← Finset.prod_Ico_id_eq_factorial m, he, Nat.cast_prod, Real.log_prod]
  exact fun k hk => by exact_mod_cast (mem_Ioc.mp hk).1.ne'

/-- Counting multiples in the divisor expansion of each logarithm gives the factorial identity.
Math Workspace anchor: h-b79f2c7c0699c0f4 -/
theorem log_factorial_mangoldt_floor (m : ℕ) :
    Real.log (m.factorial : ℝ) = ∑ d ∈ Ioc 0 m, Λ d * ((m / d : ℕ) : ℝ) := by
  have hdiv (k : ℕ) (hk : k ∈ Ioc 0 m) :
      Real.log (k : ℝ) = ∑ d ∈ Ioc 0 m, if d ∣ k then Λ d else 0 := by
    rw [← vonMangoldt_sum, ← sum_filter]
    congr 1
    ext d
    simp only [Nat.mem_divisors, mem_filter, mem_Ioc]
    have h := mem_Ioc.mp hk
    exact ⟨fun hd => ⟨⟨Nat.pos_of_dvd_of_pos hd.1 h.1, (Nat.le_of_dvd h.1 hd.1).trans h.2⟩, hd.1⟩,
      fun hd => ⟨hd.2, h.1.ne'⟩⟩
  rw [log_factorial_eq_sum_log, sum_congr rfl hdiv, sum_comm]
  refine sum_congr rfl fun d _ => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul, card_multiples_Ioc, mul_comm]

private theorem log_centralBinomial_eq (n : ℕ) :
    Real.log (Nat.centralBinom n : ℝ) + 2 * Real.log (n.factorial : ℝ) = Real.log ((2 * n).factorial : ℝ) := by
  have h := Nat.choose_mul_factorial_mul_factorial (show n ≤ 2 * n by omega)
  rw [show 2 * n - n = n by omega, ← Nat.centralBinom_eq_two_mul_choose] at h
  have hR := congrArg (fun z : ℕ => Real.log (z : ℝ)) h
  simp only [Nat.cast_mul] at hR
  have hn : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  have hc : (Nat.centralBinom n : ℝ) ≠ 0 := by exact_mod_cast Nat.centralBinom_ne_zero n
  rw [Real.log_mul (mul_ne_zero hc hn) hn, Real.log_mul hc hn] at hR
  linarith

/-- Summing the quotient differences with Mangoldt weights gives the logarithm of `Bₙ`.
Math Workspace anchor: h-44fd882693fe0e33 -/
theorem log_centralBinomial_mangoldt_floor (n : ℕ) :
    Real.log (Nat.centralBinom n : ℝ) = ∑ d ∈ Ioc 0 (2 * n), Λ d * (centralBinomialFloorDiff n d : ℝ) := by
  let S := Ioc 0 (2 * n)
  have hsmall : Real.log (n.factorial : ℝ) = ∑ d ∈ S, Λ d * ((n / d : ℕ) : ℝ) := by
    rw [log_factorial_mangoldt_floor]
    refine sum_subset (Ioc_subset_Ioc_right (by omega : n ≤ 2 * n)) ?_
    intro d hd hdnot
    have hdn : n < d := by
      have hp : 0 < d := (mem_Ioc.mp hd).1
      have hc : ¬ d ≤ n := fun h => hdnot (mem_Ioc.mpr ⟨hp, h⟩)
      omega
    simp [Nat.div_eq_of_lt hdn]
  have hsum : (∑ d ∈ S, Λ d * (centralBinomialFloorDiff n d : ℝ)) + 2 * Real.log (n.factorial : ℝ) =
      Real.log ((2 * n).factorial : ℝ) := by
    rw [hsmall, mul_sum, ← sum_add_distrib, log_factorial_mangoldt_floor]
    refine sum_congr rfl fun d hd => ?_
    have h : 2 * ((n / d : ℕ) : ℝ) + (centralBinomialFloorDiff n d : ℝ) = ((2 * n) / d : ℕ) := by
      exact_mod_cast centralBinomialFloorDiff_add n (mem_Ioc.mp hd).1
    rw [← h]
    ring
  exact add_right_cancel ((log_centralBinomial_eq n).trans hsum.symm)

private theorem psi_nat_interval {n m : ℕ} (h : n ≤ m) :
    ψ m - ψ n = ∑ d ∈ Ioc n m, Λ d := by
  have hsub := (Ioc_subset_Ioc_right (a := (0 : ℕ)) h)
  have he : Ioc 0 m \ Ioc 0 n = Ioc n m := by
    ext d
    simp only [Finset.mem_sdiff, mem_Ioc]
    omega
  have hs := sum_sdiff (f := fun d => Λ d) hsub
  rw [he] at hs
  simp only [Chebyshev.psi, Nat.floor_natCast]
  linarith

/-- The two Chebyshev bounds on the logarithm of the central binomial coefficient.
Math Workspace anchor: h-44fd882693fe0e33 -/
theorem centralBinomial_psi_bounds (n : ℕ) :
    ψ ((2 * n : ℕ) : ℝ) - ψ n ≤ Real.log (Nat.centralBinom n : ℝ) ∧
      Real.log (Nat.centralBinom n : ℝ) ≤ ψ ((2 * n : ℕ) : ℝ) := by
  rw [log_centralBinomial_mangoldt_floor, psi_nat_interval (by omega : n ≤ 2 * n)]
  constructor
  · have he : (∑ d ∈ Ioc n (2 * n), Λ d) =
        ∑ d ∈ Ioc n (2 * n), Λ d * (centralBinomialFloorDiff n d : ℝ) := by
      refine sum_congr rfl fun d hd => ?_
      obtain ⟨hl, hr⟩ := mem_Ioc.mp hd
      simp [centralBinomialFloorDiff_of_interval hl hr]
    rw [he]
    exact sum_le_sum_of_subset_of_nonneg (Ioc_subset_Ioc_left (Nat.zero_le n)) fun _ _ _ =>
      mul_nonneg vonMangoldt_nonneg (by positivity)
  · simp only [Chebyshev.psi, Nat.floor_natCast]
    refine sum_le_sum fun d hd => ?_
    exact mul_le_of_le_one_right vonMangoldt_nonneg (by exact_mod_cast centralBinomialFloorDiff_le_one n (mem_Ioc.mp hd).1)

/-- The log of the central coefficient is between the log of the binomial average and of the sum.
Math Workspace anchor: h-44fd882693fe0e33 -/
theorem centralBinomial_log_bounds (n : ℕ) :
    2 * (n : ℝ) * Real.log 2 - Real.log (2 * (n : ℝ) + 1) ≤ Real.log (Nat.centralBinom n : ℝ) ∧
      Real.log (Nat.centralBinom n : ℝ) ≤ 2 * (n : ℝ) * Real.log 2 := by
  have hs : (4 : ℕ) ^ n ≤ (2 * n + 1) * Nat.centralBinom n := by
    calc
      _ = (2 : ℕ) ^ (2 * n) := by rw [pow_mul]; rfl
      _ = ∑ k ∈ range (2 * n + 1), (2 * n).choose k := (Nat.sum_range_choose (2 * n)).symm
      _ ≤ ∑ _ ∈ range (2 * n + 1), Nat.centralBinom n := sum_le_sum fun k _ => Nat.choose_le_centralBinom k n
      _ = _ := by simp
  have he : Real.log ((4 : ℝ) ^ n) = 2 * (n : ℝ) * Real.log 2 := by
    rw [Real.log_pow, show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
    push_cast
    ring
  have hl := Real.log_le_log (by positivity : 0 < (4 : ℝ) ^ n)
    (by exact_mod_cast hs : (4 : ℝ) ^ n ≤ (2 * (n : ℝ) + 1) * (Nat.centralBinom n : ℝ))
  rw [he, Real.log_mul (by positivity) (by exact_mod_cast Nat.centralBinom_ne_zero n)] at hl
  have hu := Real.log_le_log (by exact_mod_cast Nat.centralBinom_pos n : 0 < (Nat.centralBinom n : ℝ))
    (by exact_mod_cast Nat.centralBinom_le_four_pow n : (Nat.centralBinom n : ℝ) ≤ (4 : ℝ) ^ n)
  exact ⟨by linarith, hu.trans_eq he⟩

/-! ## From doubling intervals to real cutoffs -/

private theorem chebyshev_psi_doubling (n : ℕ) :
    ψ (2 * (n : ℝ)) - ψ n ≤ 2 * (n : ℝ) * Real.log 2 := by
  simpa only [Nat.cast_mul, Nat.cast_ofNat] using
    (centralBinomial_psi_bounds n).1.trans (centralBinomial_log_bounds n).2

/-- The iterated doubling estimate at powers of two.
Math Workspace anchor: h-45f3734ddb6bfc18 -/
theorem chebyshev_psi_dyadic (m : ℕ) : ψ ((2 : ℝ) ^ m) ≤ ((2 : ℝ) ^ (m + 1) - 2) * Real.log 2 := by
  induction m with
  | zero => simp [Chebyshev.psi_eq_zero_of_lt_two (by norm_num : (1 : ℝ) < 2)]
  | succ m ih =>
    have h := chebyshev_psi_doubling (2 ^ m)
    simp only [Nat.cast_pow, Nat.cast_ofNat, ← pow_succ' (2 : ℝ)] at h
    rw [pow_succ' (2 : ℝ) (m + 1)]
    linarith

private theorem dyadic_cover {x : ℝ} (hx : 2 ≤ x) : ∃ m : ℕ, x ≤ (2 : ℝ) ^ m ∧ (2 : ℝ) ^ m < 2 * x := by
  have hex : ∃ m : ℕ, x ≤ (2 : ℝ) ^ m :=
    ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).eventually_ge_atTop x).exists
  let m := Nat.find hex
  have hm : x ≤ (2 : ℝ) ^ m := Nat.find_spec hex
  have hm0 : 0 < m := by
    by_contra! h
    have hz : m = 0 := by omega
    rw [hz, pow_zero] at hm
    linarith
  have hpred : (2 : ℝ) ^ (m - 1) < x := lt_of_not_ge (Nat.find_min hex (by omega : m - 1 < m))
  refine ⟨m, hm, ?_⟩
  calc
    (2 : ℝ) ^ m = 2 * 2 ^ (m - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hm0, pow_succ']
    _ < _ := by linarith

/-- The dyadic upper bound extends to all real cutoffs at least two.
Math Workspace anchor: h-45f3734ddb6bfc18 -/
theorem chebyshev_psi_upper {x : ℝ} (hx : 2 ≤ x) : ψ x ≤ 4 * x * Real.log 2 := by
  obtain ⟨m, hmx, hm2⟩ := dyadic_cover hx
  calc
    _ ≤ ψ ((2 : ℝ) ^ m) := Chebyshev.psi_mono hmx
    _ ≤ ((2 : ℝ) ^ (m + 1) - 2) * Real.log 2 := chebyshev_psi_dyadic m
    _ ≤ _ := mul_le_mul_of_nonneg_right (by rw [pow_succ']; linarith) (Real.log_nonneg (by norm_num))

/-- The floor of `x/2` gives the explicit lower bound on the weighted prime-power count.
Math Workspace anchor: h-45f3734ddb6bfc18 -/
theorem chebyshev_psi_lower {x : ℝ} (hx : 2 ≤ x) :
    (x - 2) * Real.log 2 - Real.log (x + 1) ≤ ψ x := by
  let n := ⌊x / 2⌋₊
  have hn₁ : (n : ℝ) ≤ x / 2 := Nat.floor_le (by positivity)
  have hn₂ : x / 2 < (n : ℝ) + 1 := Nat.lt_floor_add_one _
  calc
    _ ≤ 2 * (n : ℝ) * Real.log 2 - Real.log (2 * (n : ℝ) + 1) := by
      apply sub_le_sub
      · exact mul_le_mul_of_nonneg_right (by linarith) (Real.log_nonneg (by norm_num))
      · exact Real.log_le_log (by positivity) (by linarith)
    _ ≤ Real.log (Nat.centralBinom n : ℝ) := (centralBinomial_log_bounds n).1
    _ ≤ ψ ((2 * n : ℕ) : ℝ) := (centralBinomial_psi_bounds n).2
    _ ≤ ψ x := Chebyshev.psi_mono (by push_cast; linarith)

/-- Removing the higher prime powers leaves an explicit lower bound for `θ`.
Math Workspace anchor: h-45f3734ddb6bfc18 -/
theorem chebyshev_theta_lower {x : ℝ} (hx : 2 ≤ x) :
    (x - 2) * Real.log 2 - Real.log (x + 1) - √x * Real.log x ≤ θ x := by
  linarith [chebyshev_psi_lower hx, (chebyshev_prime_power_error hx).2]

private theorem log_div_sqrt_atTop_zero : Tendsto (fun x : ℝ => Real.log x / √x) atTop (𝓝 0) := by
  simpa only [Real.sqrt_eq_rpow] using
    (isLittleO_log_rpow_atTop (by norm_num : 0 < (1 / 2 : ℝ))).tendsto_div_nhds_zero

private theorem theta_le_primeCounting_log (x : ℝ) :
    θ x ≤ (Nat.primeCounting ⌊x⌋₊ : ℝ) * Real.log x := by
  change (∑ p ∈ primesUpToReal x, Real.log (p : ℝ)) ≤ _
  rw [← primesUpToReal_card, ← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun p hp => ?_
  obtain ⟨hprime, hpX⟩ := mem_primesUpToReal.mp hp
  exact Real.log_le_log (by exact_mod_cast hprime.pos) hpX

private theorem primeInterval_log_weight_lower {a b w : ℝ} (hab : a ≤ b)
    (hw : ∀ p : ℕ, p.Prime → a < (p : ℝ) → (p : ℝ) ≤ b → w ≤ Real.log (p : ℝ)) :
    ((Nat.primeCounting ⌊b⌋₊ : ℝ) - Nat.primeCounting ⌊a⌋₊) * w ≤ θ b - θ a := by
  let S := primesUpToReal a
  let T := primesUpToReal b
  have hsub : S ⊆ T := fun _ hp =>
    mem_primesUpToReal.mpr ⟨(mem_primesUpToReal.mp hp).1, (mem_primesUpToReal.mp hp).2.trans hab⟩
  have hcard : ((T \ S).card : ℝ) = (Nat.primeCounting ⌊b⌋₊ : ℝ) - Nat.primeCounting ⌊a⌋₊ := by
    have h : ((T \ S).card : ℝ) + (S.card : ℝ) = T.card := by exact_mod_cast card_sdiff_add_card_eq_card hsub
    rw [show S.card = Nat.primeCounting ⌊a⌋₊ from primesUpToReal_card a,
      show T.card = Nat.primeCounting ⌊b⌋₊ from primesUpToReal_card b] at h
    exact eq_sub_of_add_eq h
  have hsum : (∑ p ∈ T \ S, Real.log (p : ℝ)) = θ b - θ a := by
    have h := sum_sdiff (f := fun p : ℕ => Real.log (p : ℝ)) hsub
    exact eq_sub_of_add_eq h
  rw [← hcard, ← hsum, ← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun p hp => ?_
  obtain ⟨hpT, hpS⟩ := Finset.mem_sdiff.mp hp
  obtain ⟨hprime, hpb⟩ := mem_primesUpToReal.mp hpT
  exact hw p hprime (lt_of_not_ge fun h => hpS (mem_primesUpToReal.mpr ⟨hprime, h⟩)) hpb

/-- The bound `2/e` on the ratio of the logarithm to the square root.
Math Workspace anchor: h-45f3734ddb6bfc18 -/
theorem log_div_sqrt_le_two_div_exp_one {x : ℝ} (hx : 1 < x) : Real.log x / √x ≤ 2 / Real.exp 1 := by
  have hx0 : 0 < x := by linarith
  have hs := Real.log_le_sub_one_of_pos (div_pos (Real.sqrt_pos.2 hx0) (Real.exp_pos 1))
  rw [Real.log_div (Real.sqrt_pos.2 hx0).ne' (Real.exp_pos 1).ne', Real.log_exp, Real.log_sqrt hx0.le] at hs
  apply (div_le_iff₀ (Real.sqrt_pos.2 hx0)).mpr
  calc
    _ ≤ 2 * (√x / Real.exp 1) := by linarith
    _ = _ := by ring

/-- The logarithmic ratio attains the stated upper bound at `exp 2`.
Math Workspace anchor: h-45f3734ddb6bfc18 -/
theorem log_div_sqrt_at_exp_two : Real.log (Real.exp 2) / √(Real.exp 2) = 2 / Real.exp 1 := by
  have h : Real.exp 2 = (Real.exp 1) ^ 2 := by rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add, pow_two]
  rw [Real.log_exp, h, Real.sqrt_sq (Real.exp_pos 1).le]

/-- An upper bound on the logarithm used in the count over small primes.
Math Workspace anchor: h-45f3734ddb6bfc18 -/
theorem log_le_sqrt_of_one_lt {x : ℝ} (hx : 1 < x) : Real.log x ≤ √x := by
  have h2 : (2 : ℝ) / Real.exp 1 ≤ 1 := by
    apply (div_le_iff₀ (Real.exp_pos 1)).mpr
    have h := Real.add_one_lt_exp (show (1 : ℝ) ≠ 0 by norm_num)
    linarith
  have h0 : 0 < √x := Real.sqrt_pos.2 (by linarith)
  simpa using (div_le_iff₀ h0).mp ((log_div_sqrt_le_two_div_exp_one hx).trans h2)

/-- The explicit upper bound on the ordinary prime count for every real cutoff at least two.
Math Workspace anchor: h-45f3734ddb6bfc18 -/
theorem chebyshev_primeCounting_upper {x : ℝ} (hx : 2 ≤ x) :
    (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤ (1 + 8 * Real.log 2) * x / Real.log x := by
  have hx0 : 0 < x := by linarith
  have hlog : 0 < Real.log x := Real.log_pos (by linarith)
  have hroot : √x ≤ x := Real.sqrt_le_iff.mpr ⟨hx0.le, by nlinarith [mul_nonneg hx0.le (show 0 ≤ x - 1 by linarith)]⟩
  have hsplit := primeInterval_log_weight_lower hroot (w := Real.log x / 2) (fun p _ hp _ => by
    rw [← Real.log_sqrt hx0.le]
    exact Real.log_le_log (Real.sqrt_pos.2 hx0) hp.le)
  have hsqrt : (Nat.primeCounting ⌊√x⌋₊ : ℝ) ≤ √x := by
    rw [← primesUpToReal_card]
    exact primesUpToReal_card_le _ (Real.sqrt_nonneg x)
  have hbig : (Nat.primeCounting ⌊x⌋₊ : ℝ) - Nat.primeCounting ⌊√x⌋₊ ≤ 2 * θ x / Real.log x := by
    apply (le_div_iff₀ hlog).mpr
    linarith [Chebyshev.theta_nonneg (√x)]
  have hroot' : √x ≤ x / Real.log x := by
    apply (le_div_iff₀ hlog).mpr
    have hm := mul_le_mul_of_nonneg_left (log_le_sqrt_of_one_lt (by linarith : 1 < x)) (Real.sqrt_nonneg x)
    simpa only [← pow_two, Real.sq_sqrt hx0.le] using hm
  have hweighted : 2 * θ x / Real.log x ≤ 8 * Real.log 2 * x / Real.log x :=
    div_le_div_of_nonneg_right (by linarith [Chebyshev.theta_le_psi x, chebyshev_psi_upper hx]) hlog.le
  calc
    _ ≤ (Nat.primeCounting ⌊√x⌋₊ : ℝ) + 2 * θ x / Real.log x := by linarith
    _ ≤ x / Real.log x + 8 * Real.log 2 * x / Real.log x := add_le_add (hsqrt.trans hroot') hweighted
    _ = _ := by ring

/-- The lower bound for the prime logarithm weights holds eventually with constant `log 2 / 2`.
Math Workspace anchor: h-45f3734ddb6bfc18 -/
theorem chebyshev_eventually_theta_lower : ∀ᶠ x : ℝ in atTop, (Real.log 2 / 2) * x ≤ θ x := by
  have h0 : Tendsto (fun x : ℝ => (3 * Real.log 2) / x) atTop (𝓝 0) := by
    have h : Tendsto (fun x : ℝ => x⁻¹) atTop (𝓝 0) := (tendsto_id (α := ℝ) (x := atTop)).inv_tendsto_atTop
    simpa only [div_eq_mul_inv, mul_zero] using h.const_mul (3 * Real.log 2)
  have h1 : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have hlim := (h0.add h1).add log_div_sqrt_atTop_zero
  simp only [add_zero] at hlim
  have hL₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  filter_upwards [eventually_ge_atTop (2 : ℝ), hlim.eventually (Iio_mem_nhds (half_pos hL₂))] with x hx he
  have hx0 : 0 < x := by linarith
  have hs0 : 0 < √x := Real.sqrt_pos.2 hx0
  have hlog : Real.log (x + 1) ≤ Real.log 2 + Real.log x := by
    rw [← Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hx0.ne']
    exact Real.log_le_log (by positivity) (by linarith)
  have hl : Real.log x / √x * x = √x * Real.log x := by
    calc
      _ = Real.log x / √x * (√x) ^ 2 := by rw [Real.sq_sqrt hx0.le]
      _ = _ := by field_simp
  have hb := mul_le_mul_of_nonneg_right (le_of_lt he) hx0.le
  change (((3 * Real.log 2) / x + Real.log x / x) + Real.log x / √x) * x ≤ _ at hb
  rw [add_mul, add_mul, div_mul_cancel₀ _ hx0.ne', div_mul_cancel₀ _ hx0.ne', hl] at hb
  linarith [chebyshev_theta_lower hx]

/-- The explicit positive lower constant holds eventually for the ordinary prime count.
Math Workspace anchor: h-45f3734ddb6bfc18 -/
theorem chebyshev_primeCounting_eventually_lower :
    ∀ᶠ x : ℝ in atTop, (Real.log 2 / 2) * x / Real.log x ≤ (Nat.primeCounting ⌊x⌋₊ : ℝ) := by
  filter_upwards [eventually_ge_atTop (2 : ℝ), chebyshev_eventually_theta_lower] with x hx ht
  exact (div_le_iff₀ (Real.log_pos (by linarith : 1 < x))).mpr (ht.trans (theta_le_primeCounting_log x))

/-! ## Equivalence of the three normalized limits -/

private theorem normalized_pi_sub_theta_zero :
    Tendsto (fun x : ℝ => (Nat.primeCounting ⌊x⌋₊ : ℝ) * Real.log x / x - θ x / x) atTop (𝓝 0) := by
  refine Chebyshev.integral_theta_div_log_sq_isLittleO.tendsto_div_nhds_zero.congr' ?_
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
  have hx0 : 0 < x := by linarith
  have hl : 0 < Real.log x := Real.log_pos (by linarith)
  rw [Chebyshev.primeCounting_eq_theta_div_log_add_integral hx]
  field_simp
  ring

private theorem normalized_psi_sub_theta_zero :
    Tendsto (fun x : ℝ => ψ x / x - θ x / x) atTop (𝓝 0) := by
  refine tendsto_const_nhds.squeeze' log_div_sqrt_atTop_zero ?_ ?_
  · filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
    rw [← sub_div]
    exact div_nonneg (chebyshev_prime_power_error hx).1 (by linarith)
  · filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
    have hx0 : 0 < x := by linarith
    have hs0 : 0 < √x := Real.sqrt_pos.2 hx0
    rw [← sub_div]
    refine (div_le_div_of_nonneg_right (chebyshev_prime_power_error hx).2 hx0.le).trans_eq ?_
    calc
      _ = √x * Real.log x / (√x) ^ 2 := by rw [Real.sq_sqrt hx0.le]
      _ = _ := by field_simp

private theorem tendsto_one_iff_of_sub_tendsto_zero {F G : ℝ → ℝ}
    (h : Tendsto (fun x => F x - G x) atTop (𝓝 0)) :
    Tendsto F atTop (𝓝 1) ↔ Tendsto G atTop (𝓝 1) := by
  refine ⟨fun hF => ?_, fun hG => ?_⟩
  · simpa only [sub_zero, sub_sub_cancel] using hF.sub h
  · simpa only [zero_add, sub_add_cancel] using h.add hG

/-- The ordinary count and the two logarithmically weighted counts have equivalent normalized limits.
Math Workspace anchor: h-cfe4f6aa1f3c8b48 -/
theorem chebyshev_prime_limit_equivalences :
    (Tendsto (fun x : ℝ => (Nat.primeCounting ⌊x⌋₊ : ℝ) * Real.log x / x) atTop (𝓝 1) ↔
      Tendsto (fun x : ℝ => θ x / x) atTop (𝓝 1)) ∧
    (Tendsto (fun x : ℝ => θ x / x) atTop (𝓝 1) ↔ Tendsto (fun x : ℝ => ψ x / x) atTop (𝓝 1)) :=
  ⟨tendsto_one_iff_of_sub_tendsto_zero normalized_pi_sub_theta_zero,
    (tendsto_one_iff_of_sub_tendsto_zero normalized_psi_sub_theta_zero).symm⟩

/-! ## Example 8.3 and Exercises 8.1–8.3 -/

private theorem exp_psi_nat (N : ℕ) :
    Real.exp (ψ N) = ((∏ k ∈ Ioc 0 N, if IsPrimePow k then k.minFac else 1 : ℕ) : ℝ) := by
  rw [Chebyshev.psi, Nat.floor_natCast, Real.exp_sum, Nat.cast_prod]
  refine prod_congr rfl fun k _ => ?_
  by_cases hk : IsPrimePow k
  · have hk0 : 0 < (k.minFac : ℝ) := by exact_mod_cast Nat.minFac_pos k
    simp [vonMangoldt_apply, hk, Real.exp_log hk0]
  · simp [vonMangoldt_apply, hk]

/-- The specified small cutoffs have exactly the prime powers listed in the example and solution.
Math Workspace anchor: h-744afd775b32e64b -/
theorem chebyshev_small_prime_power_sets :
    ((Ioc (0 : ℕ) 5).filter IsPrimePow) = {2, 3, 4, 5} ∧
      ((Ioc (5 : ℕ) 10).filter IsPrimePow) = {7, 8, 9} := by
  decide +kernel

/-- Integer evaluations of the exponentiated weighted counts and the interval comparison.
Math Workspace anchor: h-744afd775b32e64b -/
theorem chebyshev_psi_five_ten_exp :
    Real.exp (ψ 5) = 60 ∧ Real.exp (ψ 10) = 2520 ∧ Real.exp (ψ 10 - ψ 5) = 42 ∧
      (42 : ℕ) ≤ Nat.centralBinom 5 ∧ Nat.centralBinom 5 ≤ 2520 := by
  have h5 : Real.exp (ψ 5) = 60 := by
    rw [show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, exp_psi_nat]
    have h : (∏ k ∈ Ioc (0 : ℕ) 5, if IsPrimePow k then k.minFac else 1) = 60 := by decide +kernel
    exact_mod_cast h
  have h10 : Real.exp (ψ 10) = 2520 := by
    rw [show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num, exp_psi_nat]
    have h : (∏ k ∈ Ioc (0 : ℕ) 10, if IsPrimePow k then k.minFac else 1) = 2520 := by decide +kernel
    exact_mod_cast h
  exact ⟨h5, h10, by rw [Real.exp_sub, h10, h5]; norm_num, by decide, by decide⟩

/-- The integer comparison gives both inequalities on the logarithmic scale.
Math Workspace anchor: h-744afd775b32e64b -/
theorem chebyshev_psi_five_ten_bounds_from_exp :
    ψ 10 - ψ 5 ≤ Real.log (Nat.centralBinom 5 : ℝ) ∧
      Real.log (Nat.centralBinom 5 : ℝ) ≤ ψ 10 := by
  obtain ⟨_, h10, hRatio, hlow, hhigh⟩ := chebyshev_psi_five_ten_exp
  have h := Real.exp_log (by exact_mod_cast Nat.centralBinom_pos 5 : 0 < (Nat.centralBinom 5 : ℝ))
  constructor <;> apply Real.exp_le_exp.mp
  · rw [hRatio, h]
    exact_mod_cast hlow
  · rw [h, h10]
    exact_mod_cast hhigh

/-- Evaluate the four exponents by applying the floor difference to each relevant prime power.
Math Workspace anchor: h-744afd775b32e64b -/
theorem centralBinomial_five_factorization_floor :
    [centralBinomialFloorDiff 5 2, centralBinomialFloorDiff 5 4, centralBinomialFloorDiff 5 8] = [1, 0, 1] ∧
    [centralBinomialFloorDiff 5 3, centralBinomialFloorDiff 5 9] = [1, 1] ∧
    centralBinomialFloorDiff 5 5 = 0 ∧ centralBinomialFloorDiff 5 7 = 1 ∧
    [(Nat.centralBinom 5).factorization 2, (Nat.centralBinom 5).factorization 3,
      (Nat.centralBinom 5).factorization 5, (Nat.centralBinom 5).factorization 7] = [2, 2, 0, 1] := by
  have h2 := centralBinomial_factorization_floor (n := 5) (b := 4) Nat.prime_two (by decide)
  have h3 := centralBinomial_factorization_floor (n := 5) (b := 4) Nat.prime_three (by decide)
  have h5 := centralBinomial_factorization_floor (n := 5) (b := 4) (show Nat.Prime 5 by decide) (by decide)
  have h7 := centralBinomial_factorization_floor (n := 5) (b := 4) (show Nat.Prime 7 by decide) (by decide)
  refine ⟨by decide, by decide, by decide, by decide, ?_⟩
  rw [h2, h3, h5, h7]
  decide

/-- The extra contributions in the logarithm of `B₅` beyond the interval contribution.
Math Workspace anchor: h-3fe672e511511cb2 -/
theorem centralBinomial_five_log_contributions :
    Nat.centralBinom 5 = 252 ∧
    Real.log (Nat.centralBinom 5 : ℝ) = 2 * Real.log 2 + 2 * Real.log 3 + Real.log 7 ∧
    ψ 10 - ψ 5 = Real.log 42 ∧ ψ 10 - ψ 5 = Real.log 7 + Real.log 2 + Real.log 3 ∧
    Real.log (Nat.centralBinom 5 : ℝ) - (ψ 10 - ψ 5) = Real.log 2 + Real.log 3 := by
  have hB : Nat.centralBinom 5 = 252 := by decide
  have hlogB : Real.log (Nat.centralBinom 5 : ℝ) = 2 * Real.log 2 + 2 * Real.log 3 + Real.log 7 := by
    rw [hB, Nat.cast_ofNat, show (252 : ℝ) = 2 ^ (2 : ℕ) * 3 ^ (2 : ℕ) * 7 by norm_num,
      Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow]
    norm_num
  have h42 : ψ 10 - ψ 5 = Real.log 42 := by
    apply Real.exp_injective
    rw [chebyshev_psi_five_ten_exp.2.2.1, Real.exp_log (by norm_num : (0 : ℝ) < 42)]
  have hsum : ψ 10 - ψ 5 = Real.log 7 + Real.log 2 + Real.log 3 := by
    rw [h42, show (42 : ℝ) = 7 * 2 * 3 by norm_num,
      Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num)]
  exact ⟨hB, hlogB, h42, hsum, by linarith⟩

private theorem psi_sub_theta_mono : Monotone (fun x : ℝ => ψ x - θ x) := by
  intro a b h
  simp only [Chebyshev.psi_sub_theta_eq_sum_not_prime]
  exact sum_le_sum_of_subset_of_nonneg
    (filter_subset_filter _ (Ioc_subset_Ioc_right (Nat.floor_mono h))) (fun _ _ _ => vonMangoldt_nonneg)

/-- The upper bound for the number of primes in the doubling interval also permits count zero.
Math Workspace anchor: h-c0baee6dca9757b6 -/
theorem primeCounting_doubling_interval {n : ℕ} (hn : 0 < n) :
    ((Nat.primeCounting (2 * n) : ℝ) - Nat.primeCounting n) ≤ 2 * (n : ℝ) * Real.log 2 / Real.log (n + 1) ∧
      0 ≤ 2 * (n : ℝ) * Real.log 2 / Real.log (n + 1) := by
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast hn
  have hlog : 0 < Real.log ((n : ℝ) + 1) := Real.log_pos (by linarith)
  have hw := primeInterval_log_weight_lower (a := (n : ℝ)) (b := ((2 * n : ℕ) : ℝ))
    (by exact_mod_cast (show n ≤ 2 * n by omega)) (w := Real.log ((n : ℝ) + 1)) (fun p _ hp _ => by
      have hnp : n < p := by exact_mod_cast hp
      have hnpR : (n : ℝ) + 1 ≤ p := by exact_mod_cast hnp
      exact Real.log_le_log (by positivity) hnpR)
  simp only [Nat.floor_natCast] at hw
  have hm := psi_sub_theta_mono (show (n : ℝ) ≤ ((2 * n : ℕ) : ℝ) by exact_mod_cast (show n ≤ 2 * n by omega))
  have hd : θ ((2 * n : ℕ) : ℝ) - θ n ≤ ψ ((2 * n : ℕ) : ℝ) - ψ n := by linarith
  exact ⟨(le_div_iff₀ hlog).mpr (hw.trans (hd.trans ((centralBinomial_psi_bounds n).1.trans
    (centralBinomial_log_bounds n).2))), div_nonneg (by positivity) hlog.le⟩

/-- After removing exponent one, the remaining groups are exactly the indicated roots.
Math Workspace anchor: h-2a6a121c9da54d9a -/
theorem chebyshev_prime_power_grouping {x : ℝ} (hx : 2 ≤ x) :
    ψ x - θ x = ∑ k ∈ Icc 2 ⌊Real.log x / Real.log 2⌋₊, θ (x ^ (1 / (k : ℝ))) := by
  rw [Chebyshev.psi_eq_theta_add_sum_theta hx, add_sub_cancel_left]

private theorem log_four_eq : Real.log 4 = 2 * Real.log 2 := by
  rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow, Nat.cast_ofNat]

/-- Once the square group is removed, the remaining powers begin at exponent three.
Math Workspace anchor: h-2a6a121c9da54d9a -/
theorem chebyshev_prime_power_cube_error {x : ℝ} (hx : 4 ≤ x) :
    0 ≤ ψ x - θ x - θ (√x) ∧ ψ x - θ x - θ (√x) ≤ 2 * x ^ (1 / 3 : ℝ) * Real.log x := by
  let L := ⌊Real.log x / Real.log 2⌋₊
  have hx0 : 0 ≤ x := by linarith
  have hl₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  have hll : 2 * Real.log 2 ≤ Real.log x := by rw [← log_four_eq]; exact Real.log_le_log (by norm_num) hx
  have hL : 2 ≤ L := by
    exact (Nat.le_floor_iff (div_nonneg hlog hl₂.le)).mpr ((le_div_iff₀ hl₂).mpr (by exact_mod_cast hll))
  have he : Icc 2 L = insert 2 (Icc 3 L) := by
    ext k
    simp only [mem_Icc, mem_insert]
    omega
  have hn : (2 : ℕ) ∉ Icc 3 L := by simp
  rw [chebyshev_prime_power_grouping (by linarith : 2 ≤ x), ← show L = ⌊Real.log x / Real.log 2⌋₊ from rfl,
    he, sum_insert hn, Real.sqrt_eq_rpow, Nat.cast_ofNat, add_sub_cancel_left]
  refine ⟨sum_nonneg fun _ _ => Chebyshev.theta_nonneg _, ?_⟩
  have hCard : ((Icc 3 L).card : ℝ) ≤ Real.log x / Real.log 2 := by
    have hs : Icc 3 L ⊆ Ioc 0 L := fun k hk => mem_Ioc.mpr
      ⟨by have := (mem_Icc.mp hk).1; omega, (mem_Icc.mp hk).2⟩
    have hc := card_le_card hs
    rw [Nat.card_Ioc, Nat.sub_zero] at hc
    exact (by exact_mod_cast hc : ((Icc 3 L).card : ℝ) ≤ L).trans (Nat.floor_le (div_nonneg hlog hl₂.le))
  have hpow : 0 ≤ x ^ (1 / 3 : ℝ) := Real.rpow_nonneg hx0 _
  calc
    _ ≤ ∑ _ ∈ Icc 3 L, Real.log 4 * x ^ (1 / 3 : ℝ) := by
      refine sum_le_sum fun k hk => ?_
      exact (Chebyshev.theta_le_log4_mul_x (Real.rpow_nonneg hx0 _)).trans
        (mul_le_mul_of_nonneg_left (root_order (by linarith) (by decide : 0 < 3) (mem_Icc.mp hk).1)
          (Real.log_nonneg (by norm_num)))
    _ = ((Icc 3 L).card : ℝ) * (Real.log 4 * x ^ (1 / 3 : ℝ)) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ (Real.log x / Real.log 2) * (Real.log 4 * x ^ (1 / 3 : ℝ)) :=
      mul_le_mul_of_nonneg_right hCard (mul_nonneg (Real.log_nonneg (by norm_num)) hpow)
    _ = _ := by rw [log_four_eq]; field_simp

/-- Below four there is no contribution from exponents at least two.
Math Workspace anchor: h-2a6a121c9da54d9a -/
theorem chebyshev_prime_power_below_four {x : ℝ} (hx : 2 ≤ x) (hx4 : x < 4) :
    ψ x - θ x = 0 ∧ θ (√x) = 0 := by
  have hx0 : 0 ≤ x := by linarith
  have hlog : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  have hl₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl4 := Real.log_lt_log (by linarith : 0 < x) hx4
  rw [log_four_eq] at hl4
  have hL : ⌊Real.log x / Real.log 2⌋₊ < 2 := by
    exact (Nat.floor_lt (div_nonneg hlog hl₂.le)).mpr ((div_lt_iff₀ hl₂).mpr (by exact_mod_cast hl4))
  have hsqrt : √x < 2 := by
    have h := Real.sqrt_lt_sqrt hx0 hx4
    rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at h
    exact h
  refine ⟨?_, Chebyshev.theta_eq_zero_of_lt_two hsqrt⟩
  rw [chebyshev_prime_power_grouping hx, Icc_eq_empty_of_lt hL, sum_empty]

/-- The cube-root remainder in the prime-power decomposition.
Math Workspace anchor: h-2a6a121c9da54d9a -/
theorem chebyshev_prime_power_cube_isBigO :
    Asymptotics.IsBigO atTop (fun x : ℝ => ψ x - θ x - θ (√x))
      (fun x => x ^ (1 / 3 : ℝ) * Real.log (2 * x)) := by
  refine Asymptotics.IsBigO.of_bound 2 ?_
  filter_upwards [eventually_ge_atTop (4 : ℝ)] with x hx
  have hx0 : 0 ≤ x := by linarith
  have h := chebyshev_prime_power_cube_error hx
  have hl : 0 ≤ Real.log (2 * x) := Real.log_nonneg (by linarith)
  simp only [Real.norm_eq_abs, abs_of_nonneg h.1, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hx0 _) hl)]
  rw [← mul_assoc]
  exact h.2.trans (mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith) (by linarith)) (by positivity))

/-- With the cube-root estimate the full excess over the prime count is of order `√x`.
Math Workspace anchor: h-2a6a121c9da54d9a -/
theorem chebyshev_prime_power_isBigO_sqrt : Asymptotics.IsBigO atTop (fun x : ℝ => ψ x - θ x) Real.sqrt := by
  refine Asymptotics.IsBigO.of_bound (Real.log 4 + 12) ?_
  filter_upwards [eventually_ge_atTop (4 : ℝ)] with x hx
  have hx0 : 0 ≤ x := by linarith
  have hpow : x ^ (1 / 3 : ℝ) * x ^ (1 / 6 : ℝ) = √x := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add (by linarith : 0 < x)]
    norm_num
  have hlog := Real.log_le_rpow_div hx0 (by norm_num : 0 < (1 / 6 : ℝ))
  have herr : 2 * x ^ (1 / 3 : ℝ) * Real.log x ≤ 12 * √x := by
    calc
      _ ≤ 2 * x ^ (1 / 3 : ℝ) * (x ^ (1 / 6 : ℝ) / (1 / 6 : ℝ)) := mul_le_mul_of_nonneg_left hlog (by positivity)
      _ = _ := by rw [← hpow]; ring
  simp only [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (Chebyshev.theta_le_psi x)),
    abs_of_nonneg (Real.sqrt_nonneg x)]
  linarith [(chebyshev_prime_power_cube_error hx).2.trans herr, Chebyshev.theta_le_log4_mul_x (Real.sqrt_nonneg x)]

end MathLibrary.ClassicalNumberTheory
