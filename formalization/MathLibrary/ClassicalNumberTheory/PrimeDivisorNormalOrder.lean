import MathLibrary.ClassicalNumberTheory.PrimeDivisorMultiplicity

/-! # Normal order of the distinct and repeated prime-factor counts -/

namespace MathLibrary.ClassicalNumberTheory

open ArithmeticFunction Filter Finset Real
open scoped ArithmeticFunction.omega ArithmeticFunction.Omega BigOperators Topology

/-- The common center `log log N` for a sample of length `N`.
Math Workspace anchor: h-9c7d375af1fb60ae -/
noncomputable def primeDivisorLogLog (N : ℕ) : ℝ := Real.log (Real.log (N : ℝ))

/-- The common logarithmic center tends to infinity.
Math Workspace anchor: h-9c7d375af1fb60ae -/
theorem primeDivisorLogLog_tendsto : Tendsto primeDivisorLogLog atTop atTop :=
  Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

private theorem log_log_rpow_div {x : ℝ} {h : ℕ} (hx : 1 < x) (hh : 0 < h) :
    Real.log (Real.log (x ^ (1 / (h : ℝ)))) = Real.log (Real.log x) - Real.log (h : ℝ) := by
  have hh0 : (h : ℝ) ≠ 0 := by exact_mod_cast hh.ne'
  rw [Real.log_rpow (by linarith : 0 < x), one_div_mul_eq_div, Real.log_div (Real.log_pos hx).ne' hh0]

/-! ## The large-factor cutoff -/

/-- At most `h-1` distinct factors can exceed the `h`-th root of the upper limit.
Math Workspace anchor: h-5454e2ad3ea9bafc -/
theorem largePrimeDivisorCount_le_pred {N n h : ℕ} (hn : 0 < n) (hnN : n ≤ N) (hh : 2 ≤ h) :
    largePrimeDivisorCount n ((N : ℝ) ^ (1 / (h : ℝ))) ≤ h - 1 := by
  classical
  let y := (N : ℝ) ^ (1 / (h : ℝ))
  let S := n.primeFactors.filter (fun p : ℕ => y < (p : ℝ))
  change S.card ≤ h - 1
  have hN0 : 0 < (N : ℝ) := by exact_mod_cast hn.trans_le hnN
  have hh0 : 0 < (h : ℝ) := by exact_mod_cast (show 0 < h by omega)
  have hy0 : 0 < y := Real.rpow_pos_of_pos hN0 _
  by_contra! hbad
  obtain ⟨T, hT, hcard⟩ := exists_subset_card_eq (s := S) (show h ≤ S.card by omega)
  have htne : T.Nonempty := card_pos.mp (by omega)
  have hlt := prod_lt_prod_of_nonempty (f := fun _ : ℕ => y) (g := fun p : ℕ => (p : ℝ))
    (fun _ _ => hy0) (fun p hp => (mem_filter.mp (hT hp)).2) htne
  rw [prod_const, hcard] at hlt
  have hy : y ^ h = (N : ℝ) := by
    dsimp only [y]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le, one_div_mul_cancel hh0.ne', Real.rpow_one]
  have hd : (∏ p ∈ T, p) ∣ n :=
    (prod_dvd_prod_of_subset T n.primeFactors (fun p : ℕ => p) (hT.trans (filter_subset _ _))).trans (Nat.prod_primeFactors_dvd n)
  have hle : (∏ p ∈ T, (p : ℝ)) ≤ N := by
    rw [← Nat.cast_prod]
    exact_mod_cast (Nat.le_of_dvd hn hd).trans hnN
  rw [hy] at hlt
  exact (not_lt_of_ge hle) hlt

/-- Above the square-root cutoff, the pointwise omission is at most one.
Math Workspace anchor: h-9c7d375af1fb60ae -/
theorem largePrimeDivisorCount_sqrt_le_one {N n : ℕ} (hn : 0 < n) (hnN : n ≤ N) :
    largePrimeDivisorCount n (√(N : ℝ)) ≤ 1 := by
  rw [Real.sqrt_eq_rpow]
  simpa only [Nat.cast_ofNat, Nat.reduceSubDiff] using largePrimeDivisorCount_le_pred hn hnN (le_refl (2 : ℕ))

/-- The expected number of large factors, obtained by counting their multiples.
Math Workspace anchor: h-5454e2ad3ea9bafc -/
theorem largePrimeDivisorCount_mean_formula (N : ℕ) (y : ℝ) :
    uniformNatMean N (fun n => (largePrimeDivisorCount n y : ℝ)) =
      ∑ p ∈ primesUpToReal N \ primesUpToReal y, ((N / p : ℕ) : ℝ) / (N : ℝ) := by
  classical
  let P := primesUpToReal N \ primesUpToReal y
  have h : uniformNatMean N (fun n => (largePrimeDivisorCount n y : ℝ)) =
      uniformNatMean N (fun n => ∑ p ∈ P, divisorIndicator p n) := by
    refine UniformNatMean.congr fun n hn => ?_
    have hs : n.primeFactors.filter (fun p : ℕ => y < (p : ℝ)) = P.filter (fun p => p ∣ n) := by
      ext p
      simp only [P, mem_filter, Finset.mem_sdiff, mem_primesUpToReal,
        Nat.mem_primeFactors_of_ne_zero (mem_Ioc.mp hn).1.ne']
      constructor
      · rintro ⟨⟨hp, hpn⟩, hpy⟩
        have hpN : (p : ℝ) ≤ N := by
          exact_mod_cast (Nat.le_of_dvd (mem_Ioc.mp hn).1 hpn).trans (mem_Ioc.mp hn).2
        exact ⟨⟨⟨hp, hpN⟩, fun h => (not_le_of_gt hpy) h.2⟩, hpn⟩
      · rintro ⟨⟨⟨hp, _⟩, hnot⟩, hpn⟩
        exact ⟨⟨hp, hpn⟩, lt_of_not_ge fun h => hnot ⟨hp, h⟩⟩
    rw [largePrimeDivisorCount, hs]
    simp only [divisorIndicator, ← sum_filter]
    simp
  rw [h, UniformNatMean.sum]
  exact sum_congr rfl fun p _ => uniformNatMean_divisorIndicator _ _

private theorem primeReciprocalPrefix_sub {x y : ℝ} (hy : y ≤ x) :
    (∑ p ∈ primesUpToReal x \ primesUpToReal y, 1 / (p : ℝ)) =
      primeReciprocalPrefix x - primeReciprocalPrefix y := by
  have hsub : primesUpToReal y ⊆ primesUpToReal x :=
    fun _ hp => mem_primesUpToReal.mpr ⟨(mem_primesUpToReal.mp hp).1, (mem_primesUpToReal.mp hp).2.trans hy⟩
  exact eq_sub_of_add_eq (sum_sdiff (f := fun p : ℕ => 1 / (p : ℝ)) hsub)

private theorem inv_log_nat_tendsto_zero : Tendsto (fun N : ℕ => 1 / Real.log (N : ℝ)) atTop (𝓝 0) := by
  simpa only [one_div] using (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).inv_tendsto_atTop

/-- The mean error for the large prime count is of order `1/log N` at each fixed exponent.
Math Workspace anchor: h-5454e2ad3ea9bafc -/
theorem largePrimeDivisorCount_mean_error_isBigO {h : ℕ} (hh : 2 ≤ h) :
    Asymptotics.IsBigO atTop
      (fun N : ℕ => uniformNatMean N (fun n => (largePrimeDivisorCount n ((N : ℝ) ^ (1 / (h : ℝ))) : ℝ)) -
        Real.log (h : ℝ))
      (fun N => 1 / Real.log (N : ℝ)) := by
  obtain ⟨C, hC0, hC⟩ := primeMertens_error_bound
  have hhR : 2 ≤ (h : ℝ) := by exact_mod_cast hh
  have hh0 : 0 < (h : ℝ) := by linarith
  have hY : Tendsto (fun N : ℕ => (N : ℝ) ^ (1 / (h : ℝ))) atTop atTop :=
    (tendsto_rpow_atTop (one_div_pos.mpr hh0)).comp tendsto_natCast_atTop_atTop
  refine Asymptotics.IsBigO.of_bound (1 + 8 * Real.log 2 + C + C * (h : ℝ)) ?_
  filter_upwards [eventually_ge_atTop (2 : ℕ), hY.eventually_ge_atTop (2 : ℝ)] with N hN hy
  let y := (N : ℝ) ^ (1 / (h : ℝ))
  let A := uniformNatMean N (fun n => (largePrimeDivisorCount n y : ℝ))
  let L := primeDivisorLogLog N
  have hNr : 2 ≤ (N : ℝ) := by exact_mod_cast hN
  have hN0 : 0 < (N : ℝ) := by linarith
  have hlog : 0 < Real.log (N : ℝ) := Real.log_pos (by linarith)
  have hyN : y ≤ (N : ℝ) := Real.rpow_le_self_of_one_le (by linarith)
    (by simpa using one_div_le_one_div_of_le zero_lt_one (by linarith : (1 : ℝ) ≤ (h : ℝ)))
  have hA : |A - (primeReciprocalPrefix N - primeReciprocalPrefix y)| ≤ (1 + 8 * Real.log 2) / Real.log (N : ℝ) := by
    rw [show A = _ from largePrimeDivisorCount_mean_formula N y, ← primeReciprocalPrefix_sub hyN]
    exact (primeIndicator_sum_rounding (by omega : 0 < N) sdiff_subset).trans (primeCounting_normalized_upper hN)
  have hLy : Real.log (Real.log y) = L - Real.log (h : ℝ) := log_log_rpow_div (by linarith) (by omega)
  have hB : |primeReciprocalPrefix N - L - primeMertensConstant| ≤ C / Real.log (N : ℝ) := hC _ hNr
  have hD : |primeReciprocalPrefix y - (L - Real.log (h : ℝ)) - primeMertensConstant| ≤ C * (h : ℝ) / Real.log (N : ℝ) := by
    have hylog : Real.log y = Real.log (N : ℝ) / (h : ℝ) := by
      dsimp only [y]
      rw [Real.log_rpow hN0, one_div_mul_eq_div]
    have hbound := hC y hy
    rw [hLy, hylog, div_div_eq_mul_div] at hbound
    exact hbound
  change ‖A - Real.log (h : ℝ)‖ ≤ _
  simp only [Real.norm_eq_abs, abs_of_nonneg (one_div_nonneg.mpr hlog.le), mul_one_div]
  have he : A - Real.log (h : ℝ) = (A - (primeReciprocalPrefix N - primeReciprocalPrefix y)) +
      ((primeReciprocalPrefix N - L - primeMertensConstant) -
        (primeReciprocalPrefix y - (L - Real.log (h : ℝ)) - primeMertensConstant)) := by ring
  rw [he]
  have hdiff : |(primeReciprocalPrefix N - L - primeMertensConstant) -
      (primeReciprocalPrefix y - (L - Real.log (h : ℝ)) - primeMertensConstant)| ≤
        C / Real.log (N : ℝ) + C * (h : ℝ) / Real.log (N : ℝ) := by
    have htri := abs_sub_le (primeReciprocalPrefix N - L - primeMertensConstant) 0
      (primeReciprocalPrefix y - (L - Real.log (h : ℝ)) - primeMertensConstant)
    simp only [sub_zero, zero_sub, abs_neg] at htri
    exact htri.trans (add_le_add hB hD)
  exact (abs_add_le _ _).trans ((add_le_add hA hdiff).trans_eq (by ring))

/-- The expected number above the `h`-th root tends to `log h`.
Math Workspace anchor: h-5454e2ad3ea9bafc -/
theorem largePrimeDivisorCount_mean_tendsto {h : ℕ} (hh : 2 ≤ h) :
    Tendsto (fun N : ℕ => uniformNatMean N (fun n => (largePrimeDivisorCount n ((N : ℝ) ^ (1 / (h : ℝ))) : ℝ)))
      atTop (𝓝 (Real.log (h : ℝ))) := by
  have he := (largePrimeDivisorCount_mean_error_isBigO hh).trans_tendsto inv_log_nat_tendsto_zero
  simpa only [sub_add_cancel, zero_add] using he.add_const (Real.log (h : ℝ))

/-- The limiting mean respects the pointwise bound.
Math Workspace anchor: h-5454e2ad3ea9bafc -/
theorem log_of_cutoff_exponent_le_pred {h : ℕ} (hh : 2 ≤ h) : Real.log (h : ℝ) ≤ h - 1 := by
  have hh0 : 0 < (h : ℝ) := by exact_mod_cast (show 0 < h by omega)
  exact Real.log_le_sub_one_of_pos hh0

/-! ## The centered second moment over the small primes -/

/-- The small prime indicators, centered at the sum of prime reciprocals.
Math Workspace anchor: h-9c7d375af1fb60ae -/
noncomputable def squareRootPrimeCentered (N n : ℕ) : ℝ :=
  (∑ p ∈ primesUpToReal (√(N : ℝ)), divisorIndicator p n) - primeReciprocalPrefix (√(N : ℝ))

private theorem centered_indicator_second_moment {N : ℕ} (hN : 0 < N)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    |uniformNatMean N (fun n => ((∑ p ∈ P, divisorIndicator p n) - ∑ p ∈ P, 1 / (p : ℝ)) ^ 2) -
      (∑ p ∈ P, (1 / (p : ℝ)) * (1 - 1 / (p : ℝ)))| ≤ (P.card : ℝ) ^ 2 * (2 / (N : ℝ)) := by
  let a (p : ℕ) := 1 / (p : ℝ)
  let f (p n : ℕ) := divisorIndicator p n - a p
  let D (p q : ℕ) := if p = q then a p * (1 - a p) else 0
  have ht : uniformNatMean N (fun n => ((∑ p ∈ P, divisorIndicator p n) - ∑ p ∈ P, 1 / (p : ℝ)) ^ 2) =
      ∑ p ∈ P, ∑ q ∈ P, uniformNatMean N (fun n => f p n * f q n) := by
    simp only [← sum_sub_distrib]
    exact UniformNatMean.sum_square N P f
  have hd : (∑ p ∈ P, ∑ q ∈ P, D p q) = ∑ p ∈ P, a p * (1 - a p) := by
    refine sum_congr rfl fun p hp => ?_
    simp [D, hp]
  have hterm (p q : ℕ) (hp : p ∈ P) (hq : q ∈ P) :
      |uniformNatMean N (fun n => f p n * f q n) - D p q| ≤ 2 / (N : ℝ) := by
    by_cases he : p = q
    · subst q
      simp only [D, if_pos rfl, ← pow_two, f, a]
      exact (primeIndicator_diagonal_error hN (hP p hp)).trans (div_le_div_of_nonneg_right (by norm_num) (by positivity))
    · simpa only [D, if_neg he, sub_zero, f, a] using primeIndicator_offDiagonal_error hN (hP p hp) (hP q hq) he
  rw [ht, ← hd, ← sum_sub_distrib]
  simp_rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun p hp =>
    (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun q hq => hterm p q hp hq)).trans_eq ?_)
  simp only [sum_const, nsmul_eq_mul]
  ring

private theorem prime_cutoff_card_le {x : ℝ} (hx : 0 ≤ x) : ((primesUpToReal x).card : ℝ) ≤ x := by
  have h := card_filter_le (s := Ioc (0 : ℕ) ⌊x⌋₊) Nat.Prime
  rw [Nat.card_Ioc, Nat.sub_zero] at h
  exact (by exact_mod_cast h : ((primesUpToReal x).card : ℝ) ≤ ⌊x⌋₊).trans (Nat.floor_le hx)

private theorem sqrt_ge_two {N : ℕ} (hN : 4 ≤ N) : 2 ≤ √(N : ℝ) := by
  have h : (2 : ℝ) ^ 2 ≤ (N : ℝ) := by norm_num; exact_mod_cast hN
  exact Real.le_sqrt_of_sq_le h

/-- The sum of reciprocal primes up to the square root differs from `log log N` by a bounded amount.
Math Workspace anchor: h-9c7d375af1fb60ae -/
theorem squareRootPrime_center_bounded :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 4 ≤ N → |primeReciprocalPrefix (√(N : ℝ)) - primeDivisorLogLog N| ≤ C := by
  obtain ⟨C, hC0, hC⟩ := primeMertens_error_bound
  let K := C / Real.log 2 + |primeMertensConstant - Real.log 2|
  have hlog₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨K, add_nonneg (div_nonneg hC0 hlog₂.le) (abs_nonneg _), ?_⟩
  intro N hN
  have hN4 : 4 ≤ (N : ℝ) := by exact_mod_cast hN
  have hroot := sqrt_ge_two hN
  have hlog : Real.log (Real.log (√(N : ℝ))) = primeDivisorLogLog N - Real.log 2 := by
    rw [Real.sqrt_eq_rpow]
    simpa only [Nat.cast_ofNat] using log_log_rpow_div (x := (N : ℝ)) (h := 2) (by linarith) (by decide)
  have hlow : Real.log 2 ≤ Real.log (√(N : ℝ)) := Real.log_le_log (by norm_num) hroot
  have hm := (hC _ hroot).trans (div_le_div_of_nonneg_left hC0 hlog₂ hlow)
  rw [hlog] at hm
  have he : primeReciprocalPrefix (√(N : ℝ)) - primeDivisorLogLog N =
      (primeReciprocalPrefix (√(N : ℝ)) - (primeDivisorLogLog N - Real.log 2) - primeMertensConstant) +
        (primeMertensConstant - Real.log 2) := by ring
  rw [he]
  exact (abs_add_le _ _).trans (add_le_add hm le_rfl)

/-- The centered small-prime second moment differs from `log log N` by a bounded amount.
Math Workspace anchor: h-9c7d375af1fb60ae -/
theorem squareRootPrime_second_moment_bounded :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 4 ≤ N →
      |uniformNatMean N (fun n => squareRootPrimeCentered N n ^ 2) - primeDivisorLogLog N| ≤ C := by
  obtain ⟨C, hC0, hC⟩ := squareRootPrime_center_bounded
  refine ⟨2 + 1 + C, by linarith, ?_⟩
  intro N hN
  let P := primesUpToReal (√(N : ℝ))
  let U := uniformNatMean N (fun n => squareRootPrimeCentered N n ^ 2)
  let A := ∑ p ∈ P, (1 / (p : ℝ)) * (1 - 1 / (p : ℝ))
  let B := primeReciprocalPrefix (√(N : ℝ))
  let L := primeDivisorLogLog N
  have hN0 : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hcard : (P.card : ℝ) ≤ √(N : ℝ) := prime_cutoff_card_le (Real.sqrt_nonneg _)
  have hU : |U - A| ≤ 2 := by
    have hb : (P.card : ℝ) ^ 2 ≤ (N : ℝ) := by
      have hs := pow_le_pow_left₀ (Nat.cast_nonneg P.card : 0 ≤ (P.card : ℝ)) hcard 2
      rwa [Real.sq_sqrt hN0.le] at hs
    refine (centered_indicator_second_moment (by omega : 0 < N) P (fun _ hp => (mem_primesUpToReal.mp hp).1)).trans ?_
    exact (mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ 2 / (N : ℝ))).trans_eq (by field_simp)
  have hA : |A - B| ≤ 1 := by
    have he : A - B = -(∑ p ∈ P, (1 / (p : ℝ)) ^ 2) := by
      dsimp only [A, B, primeReciprocalPrefix, P]
      rw [← sum_sub_distrib, ← sum_neg_distrib]
      exact sum_congr rfl fun _ _ => by ring
    rw [he, abs_neg, abs_of_nonneg (sum_nonneg fun _ _ => sq_nonneg _)]
    exact primeReciprocal_square_sum_le_one _
  have he : U - L = (U - A) + ((A - B) + (B - L)) := by ring
  change |U - L| ≤ _
  rw [he]
  exact (abs_add_le _ _).trans
    ((add_le_add hU ((abs_add_le _ _).trans (add_le_add hA (hC N hN)))).trans_eq (by ring))

/-! ## Transferring the estimate to the two full counts -/

/-- The second moment of a prime-factor count centered at the logarithmic center.
Math Workspace anchor: h-9c7d375af1fb60ae -/
noncomputable def primeDivisorSecondMoment (F : ℕ → ℕ) (N : ℕ) : ℝ :=
  uniformNatMean N (fun n => ((F n : ℝ) - primeDivisorLogLog N) ^ 2)

private theorem uniformNatMean_square_perturb {N : ℕ} (hN : 0 < N) (f g : ℕ → ℝ) :
    |uniformNatMean N (fun n => (f n + g n) ^ 2) - uniformNatMean N (fun n => f n ^ 2)| ≤
      2 * √(uniformNatMean N (fun n => f n ^ 2)) * √(uniformNatMean N (fun n => g n ^ 2)) +
        uniformNatMean N (fun n => g n ^ 2) := by
  let A := uniformNatMean N (fun n => f n ^ 2)
  let B := uniformNatMean N (fun n => g n ^ 2)
  let P := uniformNatMean N (fun n => f n * g n)
  have he : uniformNatMean N (fun n => (f n + g n) ^ 2) = A + (2 * P + B) := by
    rw [show uniformNatMean N (fun n => (f n + g n) ^ 2) =
        uniformNatMean N (fun n => f n ^ 2 + (2 * (f n * g n) + g n ^ 2)) from
      UniformNatMean.congr fun _ _ => by ring, UniformNatMean.add, UniformNatMean.add, UniformNatMean.const_mul]
  have hB : 0 ≤ B := UniformNatMean.nonneg fun _ _ => sq_nonneg _
  have hP : |P| ≤ √A * √B := UniformNatMean.abs_mul_le hN f g
  change |uniformNatMean N (fun n => (f n + g n) ^ 2) - A| ≤ 2 * √A * √B + B
  rw [he, add_sub_cancel_left]
  refine (abs_add_le _ _).trans ?_
  rw [abs_of_nonneg hB, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), mul_assoc]
  exact add_le_add (mul_le_mul_of_nonneg_left hP (by norm_num)) le_rfl

private theorem distinctPrime_center_remainder_bounded :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ N : ℕ, 4 ≤ N →
      uniformNatMean N (fun n => ((ω n : ℝ) - primeDivisorLogLog N - squareRootPrimeCentered N n) ^ 2) ≤ K := by
  obtain ⟨C, hC0, hC⟩ := squareRootPrime_center_bounded
  refine ⟨(1 + C) ^ 2, sq_nonneg _, ?_⟩
  intro N hN
  have hN0 : 0 < N := by omega
  let y := √(N : ℝ)
  let L := primeDivisorLogLog N
  let μ := primeReciprocalPrefix y
  calc
    _ ≤ uniformNatMean N (fun _ => (1 + C) ^ 2) := by
      refine UniformNatMean.mono fun n hn => ?_
      have hn0 := (mem_Ioc.mp hn).1
      have hnN := (mem_Ioc.mp hn).2
      let d := (largePrimeDivisorCount n y : ℝ)
      have hd : d ≤ 1 := by
        dsimp only [d, y]
        exact_mod_cast largePrimeDivisorCount_sqrt_le_one hn0 hnN
      have hd0 : 0 ≤ d := Nat.cast_nonneg _
      have he : (ω n : ℝ) - L - squareRootPrimeCentered N n = d + (μ - L) := by
        rw [cardDistinctFactors_split hn0 y]
        dsimp only [d, μ, y, squareRootPrimeCentered]
        ring
      have hb : |d + (μ - L)| ≤ 1 + C :=
        (abs_add_le _ _).trans (add_le_add (by simpa only [abs_of_nonneg hd0] using hd) (hC N hN))
      change ((ω n : ℝ) - L - squareRootPrimeCentered N n) ^ 2 ≤ _
      rw [he, ← sq_abs (d + (μ - L))]
      exact pow_le_pow_left₀ (abs_nonneg _) hb 2
    _ = _ := UniformNatMean.const hN0 _

private theorem totalPrime_center_remainder_bounded :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ N : ℕ, 4 ≤ N →
      uniformNatMean N (fun n => ((Ω n : ℝ) - primeDivisorLogLog N - squareRootPrimeCentered N n) ^ 2) ≤ K := by
  obtain ⟨K, hK0, hK⟩ := distinctPrime_center_remainder_bounded
  refine ⟨2 * K + 14, by linarith, ?_⟩
  intro N hN
  let L := primeDivisorLogLog N
  let g (n : ℕ) := (ω n : ℝ) - L - squareRootPrimeCentered N n
  let d (n : ℕ) := (Ω n : ℝ) - (ω n : ℝ)
  calc
    _ ≤ uniformNatMean N (fun n => 2 * g n ^ 2 + 2 * d n ^ 2) := by
      refine UniformNatMean.mono fun n _ => ?_
      have he : (Ω n : ℝ) - L - squareRootPrimeCentered N n = g n + d n := by dsimp only [g, d]; ring
      change ((Ω n : ℝ) - L - squareRootPrimeCentered N n) ^ 2 ≤ _
      rw [he]
      nlinarith [sq_nonneg (g n - d n)]
    _ = 2 * uniformNatMean N (fun n => g n ^ 2) + 2 * uniformNatMean N (fun n => d n ^ 2) := by
      rw [UniformNatMean.add, UniformNatMean.const_mul, UniformNatMean.const_mul]
    _ ≤ _ := by linarith [hK N hN, primeRepeated_square_mean_le_seven (N := N) (by omega)]

private theorem primeDivisorSecondMoment_error_of_perturbation (F : ℕ → ℕ)
    (hK : ∃ K : ℝ, 0 ≤ K ∧ ∀ N : ℕ, 4 ≤ N →
      uniformNatMean N (fun n => ((F n : ℝ) - primeDivisorLogLog N - squareRootPrimeCentered N n) ^ 2) ≤ K) :
    Asymptotics.IsBigO atTop (fun N => primeDivisorSecondMoment F N - primeDivisorLogLog N)
      (fun N => √(primeDivisorLogLog N)) := by
  obtain ⟨K, hK0, hK⟩ := hK
  obtain ⟨C, hC0, hC⟩ := squareRootPrime_second_moment_bounded
  let H := 2 * √(1 + C) * √K
  refine Asymptotics.IsBigO.of_bound (H + K + C) ?_
  filter_upwards [eventually_ge_atTop (4 : ℕ), primeDivisorLogLog_tendsto.eventually_ge_atTop (1 : ℝ)] with N hN hL
  let L := primeDivisorLogLog N
  let f := squareRootPrimeCentered N
  let g (n : ℕ) := (F n : ℝ) - L - f n
  let A := uniformNatMean N (fun n => f n ^ 2)
  let B := uniformNatMean N (fun n => g n ^ 2)
  have hN0 : 0 < N := by omega
  have hL0 : 0 ≤ L := by linarith
  have hA : |A - L| ≤ C := hC N hN
  have hB : B ≤ K := hK N hN
  have hAup : A ≤ (1 + C) * L := by
    have h := (le_abs_self (A - L)).trans hA
    nlinarith [mul_nonneg hC0 (sub_nonneg.mpr (show (1 : ℝ) ≤ L from hL))]
  have hAs : √A ≤ √(1 + C) * √L :=
    (Real.sqrt_le_sqrt hAup).trans_eq (Real.sqrt_mul (by linarith : 0 ≤ 1 + C) L)
  have hBx : √B ≤ √K := Real.sqrt_le_sqrt hB
  have hCross : 2 * √A * √B ≤ H * √L := by
    calc
      _ ≤ (2 * (√(1 + C) * √L)) * √K :=
        mul_le_mul (mul_le_mul_of_nonneg_left hAs (by norm_num)) hBx (Real.sqrt_nonneg B) (by positivity)
      _ = _ := by dsimp only [H]; ring
  have hEq : uniformNatMean N (fun n => (f n + g n) ^ 2) = primeDivisorSecondMoment F N :=
    UniformNatMean.congr fun n _ => by dsimp only [primeDivisorSecondMoment, g, L]; ring
  have hU := uniformNatMean_square_perturb hN0 f g
  rw [hEq] at hU
  have hU' : |primeDivisorSecondMoment F N - A| ≤ H * √L + K := hU.trans (add_le_add hCross hB)
  have hL1 : 1 ≤ √L := Real.one_le_sqrt.mpr hL
  simp only [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  change |primeDivisorSecondMoment F N - L| ≤ (H + K + C) * √L
  rw [show primeDivisorSecondMoment F N - L = (primeDivisorSecondMoment F N - A) + (A - L) by ring]
  refine (abs_add_le _ _).trans ((add_le_add hU' hA).trans ?_)
  nlinarith [mul_nonneg (add_nonneg hK0 hC0) (sub_nonneg.mpr hL1)]

/-- The second moment of the distinct-factor count is `log log N` with a square-root remainder.
Math Workspace anchor: h-9c7d375af1fb60ae -/
theorem cardDistinctFactors_second_moment_isBigO :
    Asymptotics.IsBigO atTop (fun N => primeDivisorSecondMoment ω N - primeDivisorLogLog N)
      (fun N => √(primeDivisorLogLog N)) :=
  primeDivisorSecondMoment_error_of_perturbation ω distinctPrime_center_remainder_bounded

/-- The same second-moment remainder holds when multiplicities are included.
Math Workspace anchor: h-a7255a632193e63d -/
theorem cardFactors_second_moment_isBigO :
    Asymptotics.IsBigO atTop (fun N => primeDivisorSecondMoment Ω N - primeDivisorLogLog N)
      (fun N => √(primeDivisorLogLog N)) :=
  primeDivisorSecondMoment_error_of_perturbation Ω totalPrime_center_remainder_bounded

/-! ## The proportions of deviating sample points -/

/-- The proportion having deviation greater than `ε log log N`.
Math Workspace anchor: h-9c7d375af1fb60ae -/
noncomputable def primeDivisorDeviation (F : ℕ → ℕ) (ε : ℝ) (N : ℕ) : ℝ :=
  uniformNatProportion N (fun n => ε * primeDivisorLogLog N < |(F n : ℝ) - primeDivisorLogLog N|)

private theorem primeDivisorDeviation_isBigO_of_moment (F : ℕ → ℕ)
    (hMoment : Asymptotics.IsBigO atTop (fun N => primeDivisorSecondMoment F N - primeDivisorLogLog N)
      (fun N => √(primeDivisorLogLog N))) {ε : ℝ} (hε : 0 < ε) :
    Asymptotics.IsBigO atTop (primeDivisorDeviation F ε) (fun N => 1 / primeDivisorLogLog N) := by
  obtain ⟨C, hC0, hC⟩ := hMoment.exists_pos
  refine Asymptotics.IsBigO.of_bound ((1 + C) / ε ^ 2) ?_
  filter_upwards [hC.bound, primeDivisorLogLog_tendsto.eventually_ge_atTop (1 : ℝ)] with N hM hL
  let L := primeDivisorLogLog N
  let A := primeDivisorSecondMoment F N
  have hL0 : 0 < L := by linarith
  have hLsq : √L ≤ L := Real.sqrt_le_iff.mpr ⟨hL0.le, by
    nlinarith [mul_nonneg hL0.le (sub_nonneg.mpr (show (1 : ℝ) ≤ L from hL))]⟩
  have hM' : |A - L| ≤ C * √L := by simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)] using hM
  have hA : A ≤ (1 + C) * L := by
    linarith [(le_abs_self (A - L)).trans hM', mul_le_mul_of_nonneg_left hLsq hC0.le]
  have hp := uniformNatProportion_abs_gt_le (N := N) (mul_pos hε hL0) (fun n => (F n : ℝ) - L)
  have hD0 : 0 ≤ primeDivisorDeviation F ε N := uniformNatProportion_nonneg _ _
  change ‖primeDivisorDeviation F ε N‖ ≤ ((1 + C) / ε ^ 2) * ‖1 / L‖
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hD0, abs_of_nonneg (one_div_nonneg.mpr hL0.le)]
  have he : ((1 + C) * L) / (ε * L) ^ 2 = ((1 + C) / ε ^ 2) * (1 / L) := by
    field_simp [hε.ne', hL0.ne']
  exact hp.trans ((div_le_div_of_nonneg_right hA (sq_nonneg _)).trans_eq he)

/-- The proportion of large relative deviations of the distinct-factor count has order at most `1/log log N`.
Math Workspace anchor: h-9c7d375af1fb60ae -/
theorem cardDistinctFactors_deviation_isBigO {ε : ℝ} (hε : 0 < ε) :
    Asymptotics.IsBigO atTop (primeDivisorDeviation ω ε) (fun N => 1 / primeDivisorLogLog N) :=
  primeDivisorDeviation_isBigO_of_moment ω cardDistinctFactors_second_moment_isBigO hε

/-- The corresponding deviation estimate holds for the multiplicity count.
Math Workspace anchor: h-a7255a632193e63d -/
theorem cardFactors_deviation_isBigO {ε : ℝ} (hε : 0 < ε) :
    Asymptotics.IsBigO atTop (primeDivisorDeviation Ω ε) (fun N => 1 / primeDivisorLogLog N) :=
  primeDivisorDeviation_isBigO_of_moment Ω cardFactors_second_moment_isBigO hε

private theorem inv_primeDivisorLogLog_tendsto_zero : Tendsto (fun N => 1 / primeDivisorLogLog N) atTop (𝓝 0) :=
  by simpa only [one_div] using primeDivisorLogLog_tendsto.inv_tendsto_atTop

private theorem uniformNatProportion_below_sqrt_le (N : ℕ) :
    uniformNatProportion N (fun n => (n : ℝ) < √(N : ℝ)) ≤ 1 / √(N : ℝ) := by
  classical
  let S := (Ioc (0 : ℕ) N).filter (fun n : ℕ => (n : ℝ) < √(N : ℝ))
  have hsub : S ⊆ Ioc 0 ⌊√(N : ℝ)⌋₊ := by
    intro n hn
    obtain ⟨hnS, hnlt⟩ := mem_filter.mp hn
    have hn0 := (mem_Ioc.mp hnS).1
    exact mem_Ioc.mpr ⟨hn0, (Nat.le_floor_iff' hn0.ne').mpr hnlt.le⟩
  have hcard := card_le_card hsub
  rw [Nat.card_Ioc, Nat.sub_zero] at hcard
  have hcardR : (S.card : ℝ) ≤ √(N : ℝ) :=
    (by exact_mod_cast hcard : (S.card : ℝ) ≤ ⌊√(N : ℝ)⌋₊).trans (Nat.floor_le (Real.sqrt_nonneg _))
  change (S.card : ℝ) / (N : ℝ) ≤ _
  exact (div_le_div_of_nonneg_right hcardR (Nat.cast_nonneg N)).trans_eq Real.sqrt_div_self'

private theorem primeDivisor_local_deviation_tendsto (F : ℕ → ℕ)
    (hMoment : Asymptotics.IsBigO atTop (fun N => primeDivisorSecondMoment F N - primeDivisorLogLog N)
      (fun N => √(primeDivisorLogLog N))) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun N => uniformNatProportion N (fun n =>
      ε * primeDivisorLogLog n < |(F n : ℝ) - primeDivisorLogLog n|)) atTop (𝓝 0) := by
  have hGlobal := (primeDivisorDeviation_isBigO_of_moment F hMoment (half_pos hε)).trans_tendsto
    inv_primeDivisorLogLog_tendsto_zero
  have hsmall : Tendsto (fun N : ℕ => 1 / √(N : ℝ)) atTop (𝓝 0) := by
    simpa only [one_div] using (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).inv_tendsto_atTop
  have hlim := hsmall.add hGlobal
  rw [zero_add] at hlim
  refine tendsto_const_nhds.squeeze' hlim (Eventually.of_forall fun N => uniformNatProportion_nonneg N _) ?_
  let M := 2 * ((ε + 1) * Real.log 2) / ε
  filter_upwards [eventually_ge_atTop (4 : ℕ), primeDivisorLogLog_tendsto.eventually_ge_atTop M] with N hN hL
  change uniformNatProportion N (fun n => ε * primeDivisorLogLog n < |(F n : ℝ) - primeDivisorLogLog n|) ≤
    1 / √(N : ℝ) + primeDivisorDeviation F (ε / 2) N
  refine (uniformNatProportion_le_add (Q := fun n => (n : ℝ) < √(N : ℝ))
    (R := fun n => (ε / 2) * primeDivisorLogLog N < |(F n : ℝ) - primeDivisorLogLog N|) ?_).trans
      (add_le_add (uniformNatProportion_below_sqrt_le N) le_rfl)
  intro n hn hdev
  by_cases hnlt : (n : ℝ) < √(N : ℝ)
  · exact Or.inl hnlt
  · refine Or.inr ?_
    let L := primeDivisorLogLog N
    let l := primeDivisorLogLog n
    have hn₂ : 2 ≤ (n : ℝ) := (sqrt_ge_two hN).trans (le_of_not_gt hnlt)
    have hN4 : 4 ≤ (N : ℝ) := by exact_mod_cast hN
    have hnle : (n : ℝ) ≤ N := by exact_mod_cast (mem_Ioc.mp hn).2
    have hl : l ≤ L := Real.log_le_log (Real.log_pos (by linarith : 1 < (n : ℝ)))
      (Real.log_le_log (by linarith : 0 < (n : ℝ)) hnle)
    have hsqrt : Real.log (Real.log (√(N : ℝ))) = L - Real.log 2 := by
      rw [Real.sqrt_eq_rpow]
      simpa only [Nat.cast_ofNat] using log_log_rpow_div (x := (N : ℝ)) (h := 2) (by linarith) (by decide)
    have hlower : L - Real.log 2 ≤ l := by
      rw [← hsqrt]
      have hroot := sqrt_ge_two hN
      exact Real.log_le_log (Real.log_pos (by linarith : 1 < √(N : ℝ)))
        (Real.log_le_log (by linarith : 0 < √(N : ℝ)) (le_of_not_gt hnlt))
    have heM : (ε / 2) * M = (ε + 1) * Real.log 2 := by
      dsimp only [M]
      field_simp
    have hMargin : (ε + 1) * Real.log 2 ≤ (ε / 2) * L := by
      rw [← heM]
      exact mul_le_mul_of_nonneg_left hL (half_pos hε).le
    have hr : ε * (L - Real.log 2) ≤ ε * l := mul_le_mul_of_nonneg_left hlower hε.le
    have htri := abs_sub_le (F n : ℝ) L l
    rw [abs_of_nonneg (sub_nonneg.mpr hl)] at htri
    change (ε / 2) * L < |(F n : ℝ) - L|
    change ε * l < |(F n : ℝ) - l| at hdev
    linarith

/-- The distinct-factor count has normal order `log log n` using each integer's own center.
Math Workspace anchor: h-9b5614e93ef8298d -/
theorem cardDistinctFactors_normal_order {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun N => uniformNatProportion N (fun n =>
      ε * primeDivisorLogLog n < |(ω n : ℝ) - primeDivisorLogLog n|)) atTop (𝓝 0) :=
  primeDivisor_local_deviation_tendsto ω cardDistinctFactors_second_moment_isBigO hε

/-- The same point-dependent center has normal order for the multiplicity count.
Math Workspace anchor: h-a7255a632193e63d -/
theorem cardFactors_normal_order {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun N => uniformNatProportion N (fun n =>
      ε * primeDivisorLogLog n < |(Ω n : ℝ) - primeDivisorLogLog n|)) atTop (𝓝 0) :=
  primeDivisor_local_deviation_tendsto Ω cardFactors_second_moment_isBigO hε

/-- The proportion of primes in the uniform sample tends to zero.
Math Workspace anchor: h-9b5614e93ef8298d -/
theorem uniformNatProportion_prime_tendsto_zero : Tendsto (fun N => uniformNatProportion N Nat.Prime) atTop (𝓝 0) := by
  have hlim := inv_log_nat_tendsto_zero.const_mul (1 + 8 * Real.log 2)
  rw [mul_zero] at hlim
  refine tendsto_const_nhds.squeeze' hlim (Eventually.of_forall fun N => uniformNatProportion_nonneg N _) ?_
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with N hN
  have he : uniformNatProportion N Nat.Prime = ((primesUpToReal N).card : ℝ) / N := by
    unfold uniformNatProportion primesUpToReal
    rw [Nat.floor_natCast]
    apply congrArg (fun s : Finset ℕ => (s.card : ℝ) / N)
    ext n
    simp only [mem_filter]
  rw [he, mul_one_div]
  exact primeCounting_normalized_upper hN

/-- Bounded distinct-factor counts occupy a proportion of order at most `1/log log N`.
Math Workspace anchor: h-4cb1692817a3bf03 -/
theorem cardDistinctFactors_bounded_proportion_isBigO (k : ℕ) :
    Asymptotics.IsBigO atTop (fun N => uniformNatProportion N (fun n => ω n ≤ k)) (fun N => 1 / primeDivisorLogLog N) := by
  refine (Asymptotics.IsBigO.of_bound' (g := primeDivisorDeviation ω (1 / 2)) ?_).trans
    (cardDistinctFactors_deviation_isBigO (by norm_num : (0 : ℝ) < 1 / 2))
  filter_upwards [primeDivisorLogLog_tendsto.eventually_ge_atTop (2 * ((k : ℝ) + 1))] with N hN
  have hD0 : 0 ≤ primeDivisorDeviation ω (1 / 2) N := uniformNatProportion_nonneg _ _
  simp only [Real.norm_eq_abs, abs_of_nonneg (uniformNatProportion_nonneg _ _), abs_of_nonneg hD0]
  refine uniformNatProportion_mono (Q := fun n => (1 / 2 : ℝ) * primeDivisorLogLog N <
    |(ω n : ℝ) - primeDivisorLogLog N|) fun n _ hn => ?_
  have hn' : (ω n : ℝ) ≤ k := by exact_mod_cast hn
  change (1 / 2 : ℝ) * primeDivisorLogLog N < |(ω n : ℝ) - primeDivisorLogLog N|
  rw [abs_of_nonpos (by linarith), neg_sub]
  linarith

/-- Restricting the multiplicity count restricts the distinct-factor count as well.
Math Workspace anchor: h-4cb1692817a3bf03 -/
theorem cardFactors_bounded_proportion_isBigO (k : ℕ) :
    Asymptotics.IsBigO atTop (fun N => uniformNatProportion N (fun n => Ω n ≤ k)) (fun N => 1 / primeDivisorLogLog N) := by
  refine (Asymptotics.IsBigO.of_bound' (g := fun N => uniformNatProportion N (fun n => ω n ≤ k)) ?_).trans
    (cardDistinctFactors_bounded_proportion_isBigO k)
  refine Eventually.of_forall fun N => ?_
  simp only [Real.norm_eq_abs, abs_of_nonneg (uniformNatProportion_nonneg _ _)]
  exact uniformNatProportion_mono fun n _ h => (cardDistinctFactors_le_cardFactors n).trans h

/-- For each fixed threshold both bounded-count proportions tend to zero.
Math Workspace anchor: h-4cb1692817a3bf03 -/
theorem primeDivisor_bounded_proportions_tendsto_zero (k : ℕ) :
    Tendsto (fun N => uniformNatProportion N (fun n => ω n ≤ k)) atTop (𝓝 0) ∧
    Tendsto (fun N => uniformNatProportion N (fun n => Ω n ≤ k)) atTop (𝓝 0) :=
  ⟨(cardDistinctFactors_bounded_proportion_isBigO k).trans_tendsto inv_primeDivisorLogLog_tendsto_zero,
    (cardFactors_bounded_proportion_isBigO k).trans_tendsto inv_primeDivisorLogLog_tendsto_zero⟩

end MathLibrary.ClassicalNumberTheory
