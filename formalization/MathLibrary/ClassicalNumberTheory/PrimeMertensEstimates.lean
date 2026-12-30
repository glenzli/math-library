import MathLibrary.ClassicalNumberTheory.ChebyshevPrimeBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.InvLog

/-! # Elementary Mertens estimates from the Chebyshev bound -/

namespace MathLibrary.ClassicalNumberTheory

open ArithmeticFunction Chebyshev Filter Finset MeasureTheory Real
open scoped BigOperators Topology

/-! ## The reciprocal Mangoldt and logarithmically weighted prime sums -/

/-- The finite reciprocal-weighted Mangoldt sum at a real cutoff.
Math Workspace anchor: h-b79f2c7c0699c0f4 -/
noncomputable def mangoldtReciprocalPrefix (x : ℝ) : ℝ := ∑ n ∈ Ioc 0 ⌊x⌋₊, Λ n / n

/-- Upper and lower rectangles for the integral of the logarithm.
Math Workspace anchor: h-b79f2c7c0699c0f4 -/
theorem log_factorial_integral_bounds {m : ℕ} (hm : 1 ≤ m) :
    (∫ t in (1 : ℝ)..(m : ℝ), Real.log t) ≤ Real.log (m.factorial : ℝ) ∧
    Real.log (m.factorial : ℝ) ≤ (∫ t in (1 : ℝ)..(m : ℝ), Real.log t) + Real.log (m : ℝ) := by
  induction m, hm using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    have hm0 : 0 < (m : ℝ) := by exact_mod_cast hm
    have hNext : (m : ℝ) ≤ (m : ℝ) + 1 := by linarith
    have hwidth : ((m : ℝ) + 1) - m = 1 := by ring
    have hlow : Real.log (m : ℝ) ≤ ∫ t in (m : ℝ)..(m : ℝ) + 1, Real.log t := by
      have h : (∫ _ in (m : ℝ)..(m : ℝ) + 1, Real.log (m : ℝ)) ≤
          ∫ t in (m : ℝ)..(m : ℝ) + 1, Real.log t :=
        intervalIntegral.integral_mono_on hNext intervalIntegrable_const intervalIntegral.intervalIntegrable_log'
          (fun _ ht => Real.log_le_log hm0 ht.1)
      simpa only [intervalIntegral.integral_const, hwidth, smul_eq_mul, one_mul] using h
    have hhigh : (∫ t in (m : ℝ)..(m : ℝ) + 1, Real.log t) ≤ Real.log ((m : ℝ) + 1) := by
      have h : (∫ t in (m : ℝ)..(m : ℝ) + 1, Real.log t) ≤
          ∫ _ in (m : ℝ)..(m : ℝ) + 1, Real.log ((m : ℝ) + 1) :=
        intervalIntegral.integral_mono_on hNext intervalIntegral.intervalIntegrable_log' intervalIntegrable_const
          (fun _ ht => Real.log_le_log (hm0.trans_le ht.1) ht.2)
      simpa only [intervalIntegral.integral_const, hwidth, smul_eq_mul, one_mul] using h
    have hfact : Real.log ((m + 1).factorial : ℝ) = Real.log ((m : ℝ) + 1) + Real.log (m.factorial : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
        Real.log_mul (by positivity) (by exact_mod_cast m.factorial_ne_zero)]
    rw [hfact, Nat.cast_add, Nat.cast_one,
      ← intervalIntegral.integral_add_adjacent_intervals (b := (m : ℝ))
        intervalIntegral.intervalIntegrable_log' intervalIntegral.intervalIntegrable_log']
    exact ⟨by linarith [ih.1, hhigh], by linarith [ih.2, hlow]⟩

/-- Replacing each quotient floor in the factorial formula costs at most the full Mangoldt sum.
Math Workspace anchor: h-b79f2c7c0699c0f4 -/
theorem mangoldtReciprocal_rounding (m : ℕ) :
    0 ≤ (m : ℝ) * mangoldtReciprocalPrefix m - Real.log (m.factorial : ℝ) ∧
      (m : ℝ) * mangoldtReciprocalPrefix m - Real.log (m.factorial : ℝ) ≤ ψ m := by
  have he (d : ℕ) : (m : ℝ) * (Λ d / (d : ℝ)) - Λ d * ((m / d : ℕ) : ℝ) =
      Λ d * ((m : ℝ) / d - ((m / d : ℕ) : ℝ)) := by ring
  have hfloor (d : ℕ) :
      0 ≤ (m : ℝ) / d - ((m / d : ℕ) : ℝ) ∧ (m : ℝ) / d - ((m / d : ℕ) : ℝ) ≤ 1 := by
    have h : m / d = ⌊(m : ℝ) / (d : ℝ)⌋₊ := by simp [Nat.floor_div_natCast]
    rw [h]
    exact ⟨sub_nonneg.mpr (Nat.floor_le (by positivity)), by linarith [Nat.lt_floor_add_one ((m : ℝ) / d)]⟩
  rw [mangoldtReciprocalPrefix, Nat.floor_natCast, log_factorial_mangoldt_floor, mul_sum, ← sum_sub_distrib]
  simp only [he, Chebyshev.psi, Nat.floor_natCast]
  exact ⟨sum_nonneg fun d _ => mul_nonneg vonMangoldt_nonneg (hfloor d).1,
    sum_le_sum fun d _ => mul_le_of_le_one_right vonMangoldt_nonneg (hfloor d).2⟩

private theorem mangoldtReciprocal_nat_error {m : ℕ} (hm : 2 ≤ m) :
    -1 ≤ mangoldtReciprocalPrefix m - Real.log (m : ℝ) ∧
      mangoldtReciprocalPrefix m - Real.log (m : ℝ) ≤ 4 * Real.log 2 := by
  have hm0 : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hm2 : 2 ≤ (m : ℝ) := by exact_mod_cast hm
  have hI := log_factorial_integral_bounds (by omega : 1 ≤ m)
  simp only [integral_log, Real.log_one, mul_zero, sub_zero] at hI
  have hlog := Real.log_le_sub_one_of_pos hm0
  have hlow : (m : ℝ) * Real.log (m : ℝ) - m ≤ Real.log (m.factorial : ℝ) := by linarith [hI.1]
  have hhigh : Real.log (m.factorial : ℝ) ≤ (m : ℝ) * Real.log (m : ℝ) := by linarith [hI.2]
  have hround := mangoldtReciprocal_rounding m
  constructor
  · apply (mul_le_mul_iff_of_pos_left hm0).mp
    linarith [hround.1]
  · apply (mul_le_mul_iff_of_pos_left hm0).mp
    linarith [hround.2, chebyshev_psi_upper hm2]

/-- The logarithmic main term of the Mangoldt sum, uniformly with a bounded error.
Math Workspace anchor: h-b79f2c7c0699c0f4 -/
theorem mangoldtReciprocal_error {x : ℝ} (hx : 2 ≤ x) :
    |mangoldtReciprocalPrefix x - Real.log x| ≤ 1 + 5 * Real.log 2 := by
  let m := ⌊x⌋₊
  have hm : 2 ≤ m := Nat.le_floor (by exact_mod_cast hx)
  have hm1 : 1 ≤ (m : ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
  have hmx : (m : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hxm : x ≤ 2 * (m : ℝ) := by linarith [Nat.lt_floor_add_one x]
  have hb := mangoldtReciprocal_nat_error hm
  have hSame : mangoldtReciprocalPrefix x = mangoldtReciprocalPrefix m := by
    dsimp only [mangoldtReciprocalPrefix]
    rw [Nat.floor_natCast]
  have hl : Real.log (m : ℝ) ≤ Real.log x := Real.log_le_log (by linarith) hmx
  have hu : Real.log x ≤ Real.log 2 + Real.log (m : ℝ) := by
    rw [← Real.log_mul (by norm_num) (by linarith : (m : ℝ) ≠ 0)]
    exact Real.log_le_log (by linarith) hxm
  rw [hSame, abs_le]
  constructor <;> linarith [hb.1, hb.2, Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)]

/-- The Mangoldt estimate in asymptotic notation.
Math Workspace anchor: h-b79f2c7c0699c0f4 -/
theorem mangoldtReciprocal_isBigO :
    Asymptotics.IsBigO atTop (fun x : ℝ => mangoldtReciprocalPrefix x - Real.log x) (fun _ => (1 : ℝ)) := by
  refine Asymptotics.IsBigO.of_bound (1 + 5 * Real.log 2) ?_
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
  simpa only [Real.norm_eq_abs, abs_one, mul_one] using mangoldtReciprocal_error hx

/-- The log-weighted reciprocal sum over primes alone.
Math Workspace anchor: h-b79f2c7c0699c0f4 -/
noncomputable def primeLogReciprocalPrefix (x : ℝ) : ℝ :=
  ∑ p ∈ primesUpToReal x, Real.log (p : ℝ) / p

private theorem mangoldtReciprocal_groups {x : ℝ} (hx : 2 ≤ x) :
    mangoldtReciprocalPrefix x - primeLogReciprocalPrefix x =
      ∑ k ∈ Icc 2 ⌊Real.log x / Real.log 2⌋₊,
        ∑ p ∈ primesUpToReal (x ^ (1 / (k : ℝ))), Real.log (p : ℝ) / (p : ℝ) ^ k := by
  let L := ⌊Real.log x / Real.log 2⌋₊
  have hx0 : 0 ≤ x := by linarith
  have hL : 1 ≤ L := by
    rw [show L = ⌊Real.log x / Real.log 2⌋₊ from rfl, Nat.one_le_floor_iff, one_le_div (Real.log_pos (by norm_num))]
    exact Real.log_le_log (by norm_num) hx
  have hs : mangoldtReciprocalPrefix x =
      ∑ n ∈ Ioc 0 ⌊x⌋₊ with IsPrimePow n, Λ n / (n : ℝ) := by
    rw [mangoldtReciprocalPrefix, sum_filter]
    refine sum_congr rfl fun n _ => ?_
    by_cases hn : IsPrimePow n
    · rw [if_pos hn]
    · rw [if_neg hn, vonMangoldt_eq_zero_iff.mpr hn, zero_div]
  have hf : mangoldtReciprocalPrefix x =
      ∑ k ∈ Icc 1 L, ∑ p ∈ primesUpToReal (x ^ (1 / (k : ℝ))), Real.log (p : ℝ) / (p : ℝ) ^ k := by
    rw [hs, Chebyshev.sum_PrimePow_eq_sum_sum (fun n : ℕ => Λ n / (n : ℝ)) hx0]
    refine sum_congr rfl fun k hk => sum_congr rfl fun p hp => ?_
    have hk0 : k ≠ 0 := by have := (mem_Icc.mp hk).1; omega
    rw [vonMangoldt_apply_pow hk0, vonMangoldt_apply_prime (mem_filter.mp hp).2, Nat.cast_pow]
  rw [hf, ← add_sum_Ioc_eq_sum_Icc hL]
  have hI : Ioc 1 L = Icc 2 L := by
    ext k
    simp only [mem_Ioc, mem_Icc]
    omega
  rw [hI]
  simp [L, primeLogReciprocalPrefix]

private noncomputable def primePowerTailMajorant (n : ℕ) : ℝ :=
  Real.log (n : ℝ) / ((n : ℝ) * ((n : ℝ) - 1))

private theorem primePowerTailMajorant_nonneg (n : ℕ) : 0 ≤ primePowerTailMajorant n := by
  by_cases hn : 2 ≤ n
  · have hnR : 2 ≤ (n : ℝ) := by exact_mod_cast hn
    exact div_nonneg (Real.log_nonneg (by linarith)) (mul_nonneg (by linarith) (by linarith))
  · interval_cases n <;> simp [primePowerTailMajorant]

private theorem primePowerTailMajorant_summable : Summable primePowerTailMajorant := by
  have hs := (Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 3 / 2)).mul_left (2 : ℝ)
  refine hs.of_nonneg_of_le primePowerTailMajorant_nonneg fun n => ?_
  by_cases hn : 2 ≤ n
  · have hnR : 2 ≤ (n : ℝ) := by exact_mod_cast hn
    have hn0 : 0 < (n : ℝ) := by linarith
    have hprev : (n : ℝ) / 2 ≤ (n : ℝ) - 1 := by linarith
    have hprod : (n : ℝ) * ((n : ℝ) / 2) ≤ (n : ℝ) * ((n : ℝ) - 1) :=
      mul_le_mul_of_nonneg_left hprev hn0.le
    calc
      _ ≤ Real.log (n : ℝ) / ((n : ℝ) * ((n : ℝ) / 2)) :=
        div_le_div_of_nonneg_left (Real.log_nonneg (by linarith)) (by positivity) hprod
      _ ≤ √(n : ℝ) / ((n : ℝ) * ((n : ℝ) / 2)) :=
        div_le_div_of_nonneg_right (log_le_sqrt_of_one_lt (by linarith)) (by positivity)
      _ = _ := by
        simp only [Real.sqrt_eq_rpow]
        have hpow : (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (3 / 2 : ℝ) = (n : ℝ) ^ (2 : ℕ) := by
          rw [← Real.rpow_add hn0, show (1 / 2 + 3 / 2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast]
        field_simp
        nlinarith [hpow]
  · interval_cases n <;> simp [primePowerTailMajorant]

private theorem primePower_weight_hasSum {p : ℕ} (hp : 2 ≤ p) :
    HasSum (fun k : ℕ => Real.log (p : ℝ) / (p : ℝ) ^ (k + 2)) (primePowerTailMajorant p) := by
  have hpR : 2 ≤ (p : ℝ) := by exact_mod_cast hp
  have hp0 : 0 < (p : ℝ) := by linarith
  have hinv : ‖(p : ℝ)⁻¹‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact (inv_lt_one₀ hp0).mpr (by linarith)
  have hs := (hasSum_geometric_of_norm_lt_one hinv).mul_left (Real.log (p : ℝ) / (p : ℝ) ^ 2)
  convert hs using 1
  · funext k
    rw [pow_add, inv_pow]
    ring
  · rw [primePowerTailMajorant]
    field_simp

/-- The sum over exponents at least two is geometric, and the sum of these tails over primes converges.
Math Workspace anchor: h-b79f2c7c0699c0f4 -/
theorem primePower_reciprocal_total :
    Summable (fun p : ℕ => if p.Prime then ∑' k : ℕ, Real.log (p : ℝ) / (p : ℝ) ^ (k + 2) else 0) ∧
      (∑' p : ℕ, if p.Prime then ∑' k : ℕ, Real.log (p : ℝ) / (p : ℝ) ^ (k + 2) else 0) =
        ∑' p : ℕ, if p.Prime then Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) else 0 := by
  have he : (fun p : ℕ => if p.Prime then ∑' k : ℕ, Real.log (p : ℝ) / (p : ℝ) ^ (k + 2) else 0) =
      fun p : ℕ => if p.Prime then primePowerTailMajorant p else 0 := by
    funext p
    by_cases hp : p.Prime
    · simp only [hp, if_true]
      exact (primePower_weight_hasSum hp.two_le).tsum_eq
    · simp [hp]
  rw [he]
  have hi : ({p : ℕ | p.Prime} : Set ℕ).indicator primePowerTailMajorant =
      fun p : ℕ => if p.Prime then primePowerTailMajorant p else 0 := by
    funext p
    simp only [Set.indicator_apply, Set.mem_setOf_eq]
  exact ⟨hi ▸ primePowerTailMajorant_summable.indicator _, rfl⟩

private theorem primePower_weight_partial_le {p L : ℕ} (hp : 2 ≤ p) :
    (∑ k ∈ Icc 2 L, Real.log (p : ℝ) / (p : ℝ) ^ k) ≤ primePowerTailMajorant p := by
  have hpR : 2 ≤ (p : ℝ) := by exact_mod_cast hp
  have he : (range (L - 1)).image (fun k => k + 2) = Icc 2 L := by
    ext k
    simp only [mem_image, mem_range, mem_Icc]
    constructor
    · rintro ⟨j, hj, rfl⟩
      omega
    · intro hk
      exact ⟨k - 2, by omega, by omega⟩
  rw [← he, sum_image (by intro a _ b _ h; change a + 2 = b + 2 at h; omega)]
  exact ((primePower_weight_hasSum hp).summable.sum_le_tsum _ (fun k _ =>
    div_nonneg (Real.log_nonneg (by linarith)) (by positivity))).trans_eq (primePower_weight_hasSum hp).tsum_eq

private theorem mangoldtReciprocal_higher_bounded {x : ℝ} (hx : 2 ≤ x) :
    0 ≤ mangoldtReciprocalPrefix x - primeLogReciprocalPrefix x ∧
      mangoldtReciprocalPrefix x - primeLogReciprocalPrefix x ≤ ∑' n : ℕ, primePowerTailMajorant n := by
  let L := ⌊Real.log x / Real.log 2⌋₊
  let f (k p : ℕ) := Real.log (p : ℝ) / (p : ℝ) ^ k
  rw [mangoldtReciprocal_groups hx]
  change 0 ≤ (∑ k ∈ Icc 2 L, ∑ p ∈ primesUpToReal (x ^ (1 / (k : ℝ))), f k p) ∧ _
  have hnonneg (k p : ℕ) (hp : p.Prime) : 0 ≤ f k p :=
    div_nonneg (Real.log_nonneg (by exact_mod_cast hp.one_le)) (by positivity)
  refine ⟨sum_nonneg fun k _ => sum_nonneg fun p hp => hnonneg k p (mem_primesUpToReal.mp hp).1, ?_⟩
  calc
    _ ≤ ∑ k ∈ Icc 2 L, ∑ p ∈ primesUpToReal x, f k p := by
      refine sum_le_sum fun k hk => sum_le_sum_of_subset_of_nonneg ?_ (fun p hp _ => hnonneg k p (mem_primesUpToReal.mp hp).1)
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k by have := (mem_Icc.mp hk).1; omega)
      have hroot : x ^ (1 / (k : ℝ)) ≤ x := Real.rpow_le_self_of_one_le (by linarith)
        (by simpa using one_div_le_one_div_of_le zero_lt_one hk1)
      exact fun p hp => mem_primesUpToReal.mpr ⟨(mem_primesUpToReal.mp hp).1, (mem_primesUpToReal.mp hp).2.trans hroot⟩
    _ = ∑ p ∈ primesUpToReal x, ∑ k ∈ Icc 2 L, f k p := sum_comm
    _ ≤ ∑ p ∈ primesUpToReal x, primePowerTailMajorant p :=
      sum_le_sum fun _ hp => primePower_weight_partial_le (mem_primesUpToReal.mp hp).1.two_le
    _ ≤ _ := primePowerTailMajorant_summable.sum_le_tsum _ (fun n _ => primePowerTailMajorant_nonneg n)

/-- Deleting all higher powers changes the weighted sum by at most one finite constant.
Math Workspace anchor: h-b79f2c7c0699c0f4 -/
theorem primeLogReciprocal_error_bounded :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 2 ≤ x → |primeLogReciprocalPrefix x - Real.log x| ≤ C := by
  let T := ∑' n : ℕ, primePowerTailMajorant n
  have hT : 0 ≤ T := tsum_nonneg primePowerTailMajorant_nonneg
  refine ⟨1 + 5 * Real.log 2 + T, by linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)], ?_⟩
  intro x hx
  have h := mangoldtReciprocal_higher_bounded hx
  have hm : |mangoldtReciprocalPrefix x - primeLogReciprocalPrefix x| ≤ T := by
    rw [abs_of_nonneg h.1]
    exact h.2
  calc
    _ = |(mangoldtReciprocalPrefix x - Real.log x) -
        (mangoldtReciprocalPrefix x - primeLogReciprocalPrefix x)| := by ring_nf
    _ ≤ |mangoldtReciprocalPrefix x - Real.log x| + |mangoldtReciprocalPrefix x - primeLogReciprocalPrefix x| := by
      simpa only [sub_zero, zero_sub, abs_neg] using
        abs_sub_le (mangoldtReciprocalPrefix x - Real.log x) 0 (mangoldtReciprocalPrefix x - primeLogReciprocalPrefix x)
    _ ≤ _ := add_le_add (mangoldtReciprocal_error hx) hm

/-- The logarithmically weighted sum over primes has a bounded remainder.
Math Workspace anchor: h-b79f2c7c0699c0f4 -/
theorem primeLogReciprocal_isBigO :
    Asymptotics.IsBigO atTop (fun x : ℝ => primeLogReciprocalPrefix x - Real.log x) (fun _ => (1 : ℝ)) := by
  obtain ⟨C, _, hC⟩ := primeLogReciprocal_error_bounded
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
  simpa only [Real.norm_eq_abs, abs_one, mul_one] using hC x hx

/-! ## The reciprocal prime sum and its limiting constant -/

/-- The finite sum of reciprocals of the primes at a real cutoff.
Math Workspace anchor: h-e27362cde4b5c657 -/
noncomputable def primeReciprocalPrefix (x : ℝ) : ℝ := ∑ p ∈ primesUpToReal x, (1 : ℝ) / p

/-- The bounded error in the logarithmically weighted reciprocal prime sum.
Math Workspace anchor: h-e27362cde4b5c657 -/
noncomputable def primeLogReciprocalError (x : ℝ) : ℝ := primeLogReciprocalPrefix x - Real.log x

/-- The kernel from differentiating the reciprocal of the logarithm.
Math Workspace anchor: h-e27362cde4b5c657 -/
noncomputable def reciprocalLogKernel (x : ℝ) : ℝ := 1 / (x * Real.log x ^ 2)

private theorem log_pos_of_two_le {t : ℝ} (ht : 2 ≤ t) : 0 < Real.log t := Real.log_pos (by linarith)

private theorem hasDerivAt_neg_inv_log {t : ℝ} (ht : 2 ≤ t) :
    HasDerivAt (fun u => -(Real.log u)⁻¹) (reciprocalLogKernel t) t := by
  have ht0 : t ≠ 0 := by linarith
  have hl := (log_pos_of_two_le ht).ne'
  convert ((Real.hasDerivAt_log ht0).inv hl).neg using 1
  simp only [reciprocalLogKernel, mul_inv_rev, div_eq_mul_inv]
  ring

private theorem reciprocalLogKernel_continuousOn {x : ℝ} :
    ContinuousOn reciprocalLogKernel (Set.Icc 2 x) := by
  intro t ht
  have ht0 : t ≠ 0 := by linarith [ht.1]
  have hl := (log_pos_of_two_le ht.1).ne'
  have hprod := mul_ne_zero ht0 (pow_ne_zero 2 hl)
  exact (show ContinuousAt reciprocalLogKernel t by
    unfold reciprocalLogKernel
    fun_prop (disch := assumption)).continuousWithinAt

private theorem reciprocalLogKernel_nonneg {t : ℝ} (ht : 2 ≤ t) : 0 ≤ reciprocalLogKernel t := by
  unfold reciprocalLogKernel
  exact div_nonneg zero_le_one (mul_nonneg (by linarith) (sq_nonneg _))

private theorem neg_inv_log_tendsto : Tendsto (fun t : ℝ => -(Real.log t)⁻¹) atTop (𝓝 0) := by
  simpa only [neg_zero] using Real.tendsto_log_atTop.inv_tendsto_atTop.neg

/-- The kernel is integrable on every tail starting at two or later, with integral `1 / log x`.
Math Workspace anchor: h-e27362cde4b5c657 -/
theorem reciprocalLogKernel_tail {x : ℝ} (hx : 2 ≤ x) :
    IntegrableOn reciprocalLogKernel (Set.Ioi x) ∧
      (∫ t in Set.Ioi x, reciprocalLogKernel t) = 1 / Real.log x := by
  have hd t (ht : t ∈ Set.Ici x) := hasDerivAt_neg_inv_log (hx.trans ht)
  have hp t (ht : t ∈ Set.Ioi x) := reciprocalLogKernel_nonneg (hx.trans (Set.mem_Ioi.mp ht).le)
  exact ⟨integrableOn_Ioi_deriv_of_nonneg' hd hp neg_inv_log_tendsto,
    by simpa only [sub_neg_eq_add, zero_add, one_div] using
      integral_Ioi_of_hasDerivAt_of_nonneg' hd hp neg_inv_log_tendsto⟩

/-- Abel summation expresses the reciprocal prime sum through the log-weighted one.
Math Workspace anchor: h-e27362cde4b5c657 -/
theorem primeReciprocal_abel {x : ℝ} (hx : 2 ≤ x) :
    primeReciprocalPrefix x = primeLogReciprocalPrefix x / Real.log x +
      ∫ t in 2..x, primeLogReciprocalPrefix t * reciprocalLogKernel t := by
  let c (n : ℕ) : ℝ := if n.Prime then Real.log (n : ℝ) / n else 0
  have hc (t : ℝ) : (∑ n ∈ Icc 0 ⌊t⌋₊, c n) = primeLogReciprocalPrefix t := by
    rw [← add_sum_Ioc_eq_sum_Icc (Nat.zero_le _)]
    simp [c, primeLogReciprocalPrefix, primesUpToReal, sum_filter]
  have hs : primeReciprocalPrefix x = ∑ n ∈ Icc 0 ⌊x⌋₊, (Real.log (n : ℝ))⁻¹ * c n := by
    rw [primeReciprocalPrefix, primesUpToReal, sum_filter, ← add_sum_Ioc_eq_sum_Icc (Nat.zero_le _)]
    simp only [c, Nat.not_prime_zero, if_false, mul_zero, zero_add]
    refine sum_congr rfl fun n _ => ?_
    by_cases hp : n.Prime
    · have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
      have hlog : Real.log (n : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast hp.one_lt)).ne'
      simp only [hp, if_true]
      field_simp
    · simp [hp]
  have hdiff (t : ℝ) (ht : t ∈ Set.Icc 2 x) : DifferentiableAt ℝ (fun u => (Real.log u)⁻¹) t := by
    exact ((Real.hasDerivAt_log (by linarith [ht.1] : t ≠ 0)).inv (log_pos_of_two_le ht.1).ne').differentiableAt
  have hderiv (t : ℝ) (ht : 2 ≤ t) : deriv (fun u => (Real.log u)⁻¹) t = -reciprocalLogKernel t := by
    rw [Real.deriv_inv_log, reciprocalLogKernel]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  have hInt : IntegrableOn (deriv (fun u => (Real.log u)⁻¹)) (Set.Icc 2 x) :=
    (reciprocalLogKernel_continuousOn.neg.congr (fun t ht => hderiv t ht.1)).integrableOn_Icc
  rw [hs, sum_mul_eq_sub_integral_mul₁ c (by simp [c]) (by simp [c]) x hdiff hInt, hc x,
    ← intervalIntegral.integral_of_le hx]
  have hconv : (∫ t in 2..x, deriv (fun u => (Real.log u)⁻¹) t * ∑ n ∈ Icc 0 ⌊t⌋₊, c n) =
      -(∫ t in 2..x, primeLogReciprocalPrefix t * reciprocalLogKernel t) := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le hx] at ht
    rw [hderiv t ht.1, hc t]
    ring
  rw [hconv, sub_neg_eq_add, div_eq_mul_inv, mul_comm ((Real.log x)⁻¹)]

private theorem primeLogReciprocal_mono : Monotone primeLogReciprocalPrefix := by
  intro a b hab
  refine sum_le_sum_of_subset_of_nonneg ?_ ?_
  · exact fun p hp => mem_primesUpToReal.mpr ⟨(mem_primesUpToReal.mp hp).1, (mem_primesUpToReal.mp hp).2.trans hab⟩
  · intro p hp _
    exact div_nonneg (Real.log_nonneg <| by exact_mod_cast (mem_primesUpToReal.mp hp).1.one_le) (by positivity)

private theorem primeLogReciprocalError_measurable : Measurable primeLogReciprocalError :=
  primeLogReciprocal_mono.measurable.sub Real.measurable_log

private theorem reciprocalLogKernel_measurable : Measurable reciprocalLogKernel := by
  unfold reciprocalLogKernel
  fun_prop

private theorem primeMertens_integrand_bound {x C : ℝ} (hx : 2 ≤ x)
    (hC : ∀ t : ℝ, 2 ≤ t → |primeLogReciprocalError t| ≤ C) :
    ∀ᵐ t ∂volume.restrict (Set.Ioi x), ‖primeLogReciprocalError t * reciprocalLogKernel t‖ ≤ C * reciprocalLogKernel t := by
  rw [ae_restrict_iff' measurableSet_Ioi]
  refine Eventually.of_forall fun t ht => ?_
  have ht₂ := hx.trans (Set.mem_Ioi.mp ht).le
  have hk := reciprocalLogKernel_nonneg ht₂
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hk]
  exact mul_le_mul_of_nonneg_right (hC t ht₂) hk

/-- The defining error integral for the reciprocal-prime constant converges absolutely.
Math Workspace anchor: h-e27362cde4b5c657 -/
theorem primeMertens_integrable :
    IntegrableOn (fun t => primeLogReciprocalError t * reciprocalLogKernel t) (Set.Ioi 2) := by
  obtain ⟨C, _, hC⟩ := primeLogReciprocal_error_bounded
  exact ((reciprocalLogKernel_tail le_rfl).1.const_mul C).mono'
    (primeLogReciprocalError_measurable.mul reciprocalLogKernel_measurable).aestronglyMeasurable
    (primeMertens_integrand_bound le_rfl hC)

/-- The Meissel–Mertens constant given by the convergent integral of the weighted counting error.
Math Workspace anchor: h-e27362cde4b5c657 -/
noncomputable def primeMertensConstant : ℝ :=
  1 - Real.log (Real.log 2) + ∫ t in Set.Ioi 2, primeLogReciprocalError t * reciprocalLogKernel t

private theorem integral_log_mul_reciprocalKernel {x : ℝ} (hx : 2 ≤ x) :
    (∫ t in 2..x, Real.log t * reciprocalLogKernel t) = Real.log (Real.log x) - Real.log (Real.log 2) := by
  have hcont : ContinuousOn (fun t => Real.log t * reciprocalLogKernel t) (Set.Icc 2 x) := by
    refine ContinuousOn.mul ?_ reciprocalLogKernel_continuousOn
    exact fun t ht => (Real.continuousAt_log (show t ≠ 0 by linarith [ht.1])).continuousWithinAt
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t : ℝ => Real.log (Real.log t)) ?_
    (hcont.intervalIntegrable_of_Icc hx)
  intro t ht
  rw [Set.uIcc_of_le hx] at ht
  have ht0 : t ≠ 0 := by linarith [ht.1]
  have hl := (log_pos_of_two_le ht.1).ne'
  convert (Real.hasDerivAt_log hl).comp t (Real.hasDerivAt_log ht0) using 1
  rw [reciprocalLogKernel]
  field_simp

/-- The normalized remainder is the boundary error minus the tail of the defining integral.
Math Workspace anchor: h-e27362cde4b5c657 -/
theorem primeMertens_remainder {x : ℝ} (hx : 2 ≤ x) :
    primeReciprocalPrefix x - Real.log (Real.log x) - primeMertensConstant =
      primeLogReciprocalError x / Real.log x -
        ∫ t in Set.Ioi x, primeLogReciprocalError t * reciprocalLogKernel t := by
  have hl := (log_pos_of_two_le hx).ne'
  have hlogCont : ContinuousOn (fun t => Real.log t * reciprocalLogKernel t) (Set.Icc 2 x) :=
    ContinuousOn.mul (fun t ht => (Real.continuousAt_log (show t ≠ 0 by linarith [ht.1])).continuousWithinAt)
      reciprocalLogKernel_continuousOn
  have hEInt : IntervalIntegrable (fun t => primeLogReciprocalError t * reciprocalLogKernel t) volume 2 x := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hx]
    exact primeMertens_integrable.mono_set Set.Ioc_subset_Ioi_self
  have hsplit : (∫ t in 2..x, primeLogReciprocalPrefix t * reciprocalLogKernel t) =
      (∫ t in 2..x, Real.log t * reciprocalLogKernel t) + ∫ t in 2..x, primeLogReciprocalError t * reciprocalLogKernel t := by
    rw [← intervalIntegral.integral_add (hlogCont.intervalIntegrable_of_Icc hx) hEInt]
    exact intervalIntegral.integral_congr fun _ _ => by dsimp [primeLogReciprocalError]; ring
  have hf : primeLogReciprocalPrefix x / Real.log x = 1 + primeLogReciprocalError x / Real.log x := by
    rw [primeLogReciprocalError, sub_div, div_self hl]
    ring
  rw [primeReciprocal_abel hx, hf, hsplit, integral_log_mul_reciprocalKernel hx,
    ← intervalIntegral.integral_Ioi_sub_Ioi primeMertens_integrable hx, primeMertensConstant]
  ring

/-- The boundary and the integral tail both contribute at most a constant divided by `log x`.
Math Workspace anchor: h-e27362cde4b5c657 -/
theorem primeMertens_error_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 2 ≤ x →
      |primeReciprocalPrefix x - Real.log (Real.log x) - primeMertensConstant| ≤ C / Real.log x := by
  obtain ⟨C, hC0, hC⟩ := primeLogReciprocal_error_bounded
  refine ⟨2 * C, by positivity, ?_⟩
  intro x hx
  have hkernel := reciprocalLogKernel_tail hx
  have hC' (t : ℝ) (ht : 2 ≤ t) : |primeLogReciprocalError t| ≤ C := hC t ht
  have htail : |∫ t in Set.Ioi x, primeLogReciprocalError t * reciprocalLogKernel t| ≤ C / Real.log x := by
    have hh := norm_integral_le_of_norm_le (hkernel.1.const_mul C) (primeMertens_integrand_bound hx hC')
    simpa only [Real.norm_eq_abs, integral_const_mul, hkernel.2, mul_one_div] using hh
  have hboundary : |primeLogReciprocalError x / Real.log x| ≤ C / Real.log x := by
    rw [abs_div, abs_of_pos (log_pos_of_two_le hx)]
    exact div_le_div_of_nonneg_right (hC' x hx) (log_pos_of_two_le hx).le
  rw [primeMertens_remainder hx]
  have htri := abs_sub_le (primeLogReciprocalError x / Real.log x) 0
    (∫ t in Set.Ioi x, primeLogReciprocalError t * reciprocalLogKernel t)
  simp only [sub_zero, zero_sub, abs_neg] at htri
  exact htri.trans ((add_le_add hboundary htail).trans_eq (by ring))

/-- The expansion of the reciprocal-prime sum with an explicit integral for the constant.
Math Workspace anchor: h-e27362cde4b5c657 -/
theorem primeMertens_isBigO :
    Asymptotics.IsBigO atTop
      (fun x : ℝ => primeReciprocalPrefix x - Real.log (Real.log x) - primeMertensConstant)
      (fun x => 1 / Real.log x) := by
  obtain ⟨C, _, hC⟩ := primeMertens_error_bound
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
  simpa only [Real.norm_eq_abs, abs_of_nonneg (one_div_nonneg.mpr (log_pos_of_two_le hx).le),
    mul_one_div] using hC x hx

end MathLibrary.ClassicalNumberTheory
