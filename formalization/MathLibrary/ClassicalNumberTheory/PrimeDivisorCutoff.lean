import MathLibrary.ClassicalNumberTheory.PrimeDivisorMomentComparison

/-! # The logarithmic cutoff for the fixed-moment comparison -/

namespace MathLibrary.ClassicalNumberTheory

open Filter Finset Real
open scoped Topology BigOperators

noncomputable section

/-- The cutoff with exponent 1 divided by the indicated power of the logarithmic center.
The chapter's main cutoff uses exponent parameter one.
Math Workspace anchor: h-c32287f41b674364 -/
def logPowerPrimeDivisorCutoff (β : ℝ) (N : ℕ) : ℝ :=
  (N : ℝ) ^ (1 / primeDivisorLogLog N ^ β)

private theorem primeDivisor_log_center_ratio {r : ℝ} (hr : 0 < r) :
    Tendsto (fun N => log (primeDivisorLogLog N) / primeDivisorLogLog N ^ r)
      atTop (𝓝 0) :=
  (isLittleO_log_rpow_atTop hr).tendsto_div_nhds_zero.comp primeDivisorLogLog_tendsto

private theorem log_log_cutoff {N : ℕ} (hN : 1 < N) (hL : 0 < primeDivisorLogLog N)
    (β : ℝ) :
    log (log (logPowerPrimeDivisorCutoff β N)) =
      primeDivisorLogLog N - β * log (primeDivisorLogLog N) := by
  have hNr : (1 : ℝ) < N := by exact_mod_cast hN
  rw [logPowerPrimeDivisorCutoff, log_rpow (by linarith : 0 < (N : ℝ)),
    one_div_mul_eq_div, log_div (log_pos hNr).ne' (rpow_pos_of_pos hL β).ne',
    log_rpow hL, primeDivisorLogLog]

private theorem log_center_sub_log_tendsto (β : ℝ) :
    Tendsto (fun N => primeDivisorLogLog N - β * log (primeDivisorLogLog N)) atTop atTop := by
  have hratio : Tendsto (fun N => β * (log (primeDivisorLogLog N) / primeDivisorLogLog N))
      atTop (𝓝 0) := by
    simpa only [rpow_one, mul_zero] using
      (primeDivisor_log_center_ratio (r := 1) zero_lt_one).const_mul β
  refine tendsto_atTop_mono' atTop ?_ (primeDivisorLogLog_tendsto.const_mul_atTop
    (show (0 : ℝ) < 1 / 2 by norm_num))
  filter_upwards [primeDivisorLogLog_tendsto.eventually_gt_atTop 0,
    hratio.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))] with N hL hsmall
  have h : β * log (primeDivisorLogLog N) < (1 / 2) * primeDivisorLogLog N :=
    (div_lt_iff₀ hL).mp (by simpa [mul_div_assoc] using hsmall)
  linarith

/-- The logarithmic cutoff itself tends to infinity.
Math Workspace anchor: h-f44df06864db3e4d -/
theorem logPowerPrimeDivisorCutoff_tendsto (β : ℝ) :
    Tendsto (logPowerPrimeDivisorCutoff β) atTop atTop := by
  refine (tendsto_exp_atTop.comp (tendsto_exp_atTop.comp (log_center_sub_log_tendsto β))).congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℕ), primeDivisorLogLog_tendsto.eventually_gt_atTop 0]
    with N hN hL
  have hNr : (1 : ℝ) < N := by exact_mod_cast hN
  have hz : 1 < logPowerPrimeDivisorCutoff β N :=
    one_lt_rpow hNr (one_div_pos.mpr (rpow_pos_of_pos hL β))
  simp only [Function.comp_apply, ← log_log_cutoff hN hL β, exp_log (log_pos hz),
    exp_log (zero_lt_one.trans hz)]

private theorem logPowerPrimeDivisorCutoff_eventually_le {β : ℝ} (hβ : 0 < β) :
    ∀ᶠ N in atTop, logPowerPrimeDivisorCutoff β N ≤ (N : ℝ) := by
  filter_upwards [eventually_ge_atTop (1 : ℕ), primeDivisorLogLog_tendsto.eventually_ge_atTop 1]
    with N hN hL
  have hNr : 1 ≤ (N : ℝ) := by exact_mod_cast hN
  have h : 1 / primeDivisorLogLog N ^ β ≤ 1 / (1 : ℝ) :=
    one_div_le_one_div_of_le zero_lt_one (one_le_rpow hL hβ.le)
  exact rpow_le_self_of_one_le hNr (by simpa only [div_one] using h)

private theorem primeReciprocalPrefix_bounded_error :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 2 ≤ x →
      |primeReciprocalPrefix x - log (log x)| ≤ C := by
  obtain ⟨C, hC, hb⟩ := primeMertens_error_bound
  refine ⟨C / log 2 + |primeMertensConstant|, by positivity, fun x hx => ?_⟩
  have hm : log 2 ≤ log x := log_le_log (by norm_num) hx
  have h₂ : 0 < log 2 := log_pos (by norm_num)
  calc
    _ = |(primeReciprocalPrefix x - log (log x) - primeMertensConstant) +
        primeMertensConstant| := by rw [sub_add_cancel]
    _ ≤ _ := (abs_add_le _ _).trans
      (add_le_add ((hb x hx).trans (div_le_div_of_nonneg_left hC h₂ hm)) le_rfl)

/-- The center is the logarithmic center minus β times its logarithm, up to bounded error.
Math Workspace anchor: h-f44df06864db3e4d -/
theorem logPowerPrimeDivisorCenter_error_bounded (β : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N in atTop,
      |primeReciprocalPrefix (logPowerPrimeDivisorCutoff β N) -
        (primeDivisorLogLog N - β * log (primeDivisorLogLog N))| ≤ C := by
  obtain ⟨C, hC, hb⟩ := primeReciprocalPrefix_bounded_error
  refine ⟨C, hC, ?_⟩
  filter_upwards [eventually_gt_atTop (1 : ℕ), primeDivisorLogLog_tendsto.eventually_gt_atTop 0,
    (logPowerPrimeDivisorCutoff_tendsto β).eventually_ge_atTop 2] with N hN hL hz
  simpa only [log_log_cutoff hN hL β] using hb _ hz

/-- The variance differs from the sum of the reciprocal primes by at most one.
Math Workspace anchor: h-f44df06864db3e4d -/
theorem truncatedPrimeDivisorVariance_error (z : ℝ) :
    |truncatedPrimeDivisorVariance z - primeReciprocalPrefix z| ≤ 1 := by
  have he : truncatedPrimeDivisorVariance z - primeReciprocalPrefix z =
      -(∑ p ∈ primesUpToReal z, (1 / (p : ℝ)) ^ 2) := by
    simp only [truncatedPrimeDivisorVariance, primeReciprocalPrefix,
      ← sum_sub_distrib, ← sum_neg_distrib]
    exact sum_congr rfl fun p _ => by ring
  rw [he, abs_neg, abs_of_nonneg (sum_nonneg fun _ _ => sq_nonneg _)]
  exact primeReciprocal_square_sum_le_one z

private theorem bounded_div_tendsto_zero {f g : ℕ → ℝ} {C : ℝ}
    (hg : Tendsto g atTop atTop) (hb : ∀ᶠ N in atTop, |f N| ≤ C) :
    Tendsto (fun N => f N / g N) atTop (𝓝 0) := by
  have h := (hg.inv_tendsto_atTop.const_mul C)
  apply squeeze_zero_norm' ?_ (by simpa only [mul_zero] using h)
  filter_upwards [hb, hg.eventually_gt_atTop 0] with N hN hgN
  rw [Real.norm_eq_abs, abs_div, abs_of_pos hgN]
  simpa only [div_eq_mul_inv] using div_le_div_of_nonneg_right hN hgN.le

private theorem cutoffVariance_ratio_from_bounded_error {z : ℕ → ℝ} {β C : ℝ}
    (hb : ∀ᶠ N in atTop,
      |primeReciprocalPrefix (z N) - (primeDivisorLogLog N - β * log (primeDivisorLogLog N))| ≤ C) :
    Tendsto (fun N => truncatedPrimeDivisorVariance (z N) / primeDivisorLogLog N)
      atTop (𝓝 1) := by
  let err (N : ℕ) := truncatedPrimeDivisorVariance (z N) -
    (primeDivisorLogLog N - β * log (primeDivisorLogLog N))
  have hE : Tendsto (fun N => err N / primeDivisorLogLog N) atTop (𝓝 0) := by
    apply bounded_div_tendsto_zero (C := 1 + C) primeDivisorLogLog_tendsto
    filter_upwards [hb] with N hN
    exact (abs_sub_le (truncatedPrimeDivisorVariance (z N)) (primeReciprocalPrefix (z N)) _).trans
      (add_le_add (truncatedPrimeDivisorVariance_error _) hN)
  have hlog : Tendsto (fun N => β * (log (primeDivisorLogLog N) / primeDivisorLogLog N))
      atTop (𝓝 0) := by
    simpa only [rpow_one, mul_zero] using
      (primeDivisor_log_center_ratio (r := 1) zero_lt_one).const_mul β
  have ht := (tendsto_const_nhds (x := (1 : ℝ))).sub hlog |>.add hE
  simp only [sub_zero, add_zero] at ht
  refine ht.congr' ?_
  filter_upwards [primeDivisorLogLog_tendsto.eventually_gt_atTop 0] with N hN
  simp only [err]
  field_simp
  ring

/-- The variance at the logarithmic cutoff is asymptotic to the logarithmic center.
Math Workspace anchor: h-f44df06864db3e4d -/
theorem logPowerPrimeDivisorVariance_ratio (β : ℝ) :
    Tendsto (fun N => truncatedPrimeDivisorVariance (logPowerPrimeDivisorCutoff β N) /
      primeDivisorLogLog N) atTop (𝓝 1) := by
  obtain ⟨C, _, hb⟩ := logPowerPrimeDivisorCenter_error_bounded β
  exact cutoffVariance_ratio_from_bounded_error hb

private theorem cutoffVariance_tendsto_from_ratio {z : ℕ → ℝ}
    (h : Tendsto (fun N => truncatedPrimeDivisorVariance (z N) / primeDivisorLogLog N)
      atTop (𝓝 1)) :
    Tendsto (fun N => truncatedPrimeDivisorVariance (z N)) atTop atTop := by
  refine tendsto_atTop_mono' _ ?_ (primeDivisorLogLog_tendsto.const_mul_atTop
    (show (0 : ℝ) < 1 / 2 by norm_num))
  filter_upwards [h.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)),
    primeDivisorLogLog_tendsto.eventually_gt_atTop 0] with N hN hL
  exact ((lt_div_iff₀ hL).mp hN).le

/-- The variance of the truncated count diverges.
Math Workspace anchor: h-f44df06864db3e4d -/
theorem logPowerPrimeDivisorVariance_tendsto (β : ℝ) :
    Tendsto (fun N => truncatedPrimeDivisorVariance (logPowerPrimeDivisorCutoff β N)) atTop atTop :=
  cutoffVariance_tendsto_from_ratio (logPowerPrimeDivisorVariance_ratio β)

/-- All fixed unstandardized moment error bounds vanish at the logarithmic cutoff.
Math Workspace anchor: h-ba81f2ea17e7261e -/
theorem logPowerPrimeDivisor_moment_error_tendsto {β : ℝ} (hβ : 0 < β) (m : ℕ) :
    Tendsto (fun N => (2 : ℝ) ^ m * (logPowerPrimeDivisorCutoff β N) ^ m / (N : ℝ))
      atTop (𝓝 0) := by
  have hLpow := (tendsto_rpow_atTop hβ).comp primeDivisorLogLog_tendsto
  have h := ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
    tendsto_natCast_atTop_atTop).const_mul ((2 : ℝ) ^ m)
  refine squeeze_zero' (Eventually.of_forall fun N => ?_) ?_
    (by simpa only [mul_zero] using h)
  · exact div_nonneg (mul_nonneg (by positivity)
      (pow_nonneg (rpow_nonneg (Nat.cast_nonneg N) _) m)) (Nat.cast_nonneg N)
  change (fun N => (2 : ℝ) ^ m * (logPowerPrimeDivisorCutoff β N) ^ m / (N : ℝ)) ≤ᶠ[atTop]
    (fun N => (2 : ℝ) ^ m * (N : ℝ) ^ (-(1 / 2) : ℝ))
  filter_upwards [eventually_gt_atTop (1 : ℕ),
    hLpow.eventually_ge_atTop (max 1 (2 * (m : ℝ)))] with N hN hpow
  have hNr : (1 : ℝ) < N := by exact_mod_cast hN
  change max 1 (2 * (m : ℝ)) ≤ primeDivisorLogLog N ^ β at hpow
  have hpow0 : 0 < primeDivisorLogLog N ^ β := zero_lt_one.trans_le ((le_max_left _ _).trans hpow)
  have hm : (m : ℝ) / primeDivisorLogLog N ^ β ≤ 1 / 2 := by
    apply (div_le_iff₀ hpow0).mpr
    linarith [(le_max_right (1 : ℝ) (2 * m)).trans hpow]
  have he : (logPowerPrimeDivisorCutoff β N) ^ m =
      (N : ℝ) ^ ((m : ℝ) / primeDivisorLogLog N ^ β) := by
    have hexp : (m : ℝ) / primeDivisorLogLog N ^ β =
        (1 / primeDivisorLogLog N ^ β) * (m : ℝ) := by ring
    rw [logPowerPrimeDivisorCutoff, hexp, rpow_mul (Nat.cast_nonneg N), rpow_natCast]
  have he' : (N : ℝ) ^ ((m : ℝ) / primeDivisorLogLog N ^ β) / (N : ℝ) =
      (N : ℝ) ^ ((m : ℝ) / primeDivisorLogLog N ^ β - 1) := by
    rw [rpow_sub (by linarith : 0 < (N : ℝ)), rpow_one]
  rw [he, mul_div_assoc, he']
  exact mul_le_mul_of_nonneg_left
    (rpow_le_rpow_of_exponent_le hNr.le (by linarith)) (by positivity)

private theorem power_cutoff_log_log {N : ℕ} (hN : 1 < N) {α : ℝ} (hα : 0 < α) :
    log (log ((N : ℝ) ^ α)) = primeDivisorLogLog N + log α := by
  have hNr : (1 : ℝ) < N := by exact_mod_cast hN
  rw [log_rpow (by linarith : 0 < (N : ℝ)), log_mul hα.ne' (log_pos hNr).ne',
    primeDivisorLogLog, add_comm]

private theorem power_cutoff_variance_ratio {α : ℝ} (hα : 0 < α) :
    Tendsto (fun N : ℕ => truncatedPrimeDivisorVariance ((N : ℝ) ^ α) / primeDivisorLogLog N)
      atTop (𝓝 1) := by
  obtain ⟨C, _, hb⟩ := primeReciprocalPrefix_bounded_error
  have hz := (tendsto_rpow_atTop hα).comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun N : ℕ => (N : ℝ)) atTop atTop)
  refine cutoffVariance_ratio_from_bounded_error (β := 0) (C := C + |log α|) ?_
  filter_upwards [eventually_gt_atTop (1 : ℕ), hz.eventually_ge_atTop 2] with N hN hZ
  simp only [zero_mul, sub_zero]
  have he := hb _ hZ
  simp only [Function.comp_apply] at he
  rw [power_cutoff_log_log hN hα] at he
  have h : primeReciprocalPrefix ((N : ℝ) ^ α) - primeDivisorLogLog N =
      (primeReciprocalPrefix ((N : ℝ) ^ α) - (primeDivisorLogLog N + log α)) + log α := by ring
  rw [h]
  exact (abs_add_le _ _).trans (add_le_add he le_rfl)

private theorem power_cutoff_bound_identity {N : ℕ} (hN : 0 < N) (α : ℝ) (m : ℕ) :
    (2 : ℝ) ^ m * ((N : ℝ) ^ α) ^ m / (N : ℝ) = (2 : ℝ) ^ m * (N : ℝ) ^ (α * m - 1) := by
  rw [mul_div_assoc, rpow_sub (by exact_mod_cast hN : 0 < (N : ℝ)), rpow_one,
    rpow_mul (Nat.cast_nonneg N), rpow_natCast]

/-- For a fixed power cutoff, the raw comparison bound vanishes below the threshold.
Math Workspace anchor: h-a0170b688cbdc451 -/
theorem powerPrimeDivisor_moment_error_below {α : ℝ} {m : ℕ} (hm : α * m < 1) :
    Tendsto (fun N : ℕ => (2 : ℝ) ^ m * ((N : ℝ) ^ α) ^ m / (N : ℝ)) atTop (𝓝 0) := by
  have hr := (tendsto_rpow_neg_atTop (sub_pos.mpr hm)).comp tendsto_natCast_atTop_atTop
  have ht := hr.const_mul ((2 : ℝ) ^ m)
  refine (by simpa only [neg_sub, mul_zero] using ht :
    Tendsto (fun N : ℕ => (2 : ℝ) ^ m * (N : ℝ) ^ (α * m - 1)) atTop (𝓝 0)).congr' ?_
  exact (eventually_gt_atTop (0 : ℕ)).mono fun N hN => (power_cutoff_bound_identity hN α m).symm

/-- At the threshold, the raw bound is constant and the standardized bound vanishes.
Math Workspace anchor: h-a0170b688cbdc451 -/
theorem powerPrimeDivisor_moment_error_at_threshold {α : ℝ} (hα : 0 < α) {m : ℕ}
    (hm : α * m = 1) :
    (∀ N : ℕ, 0 < N → (2 : ℝ) ^ m * ((N : ℝ) ^ α) ^ m / (N : ℝ) = (2 : ℝ) ^ m) ∧
    Tendsto (fun N : ℕ => ((2 : ℝ) ^ m * ((N : ℝ) ^ α) ^ m / (N : ℝ)) /
      (√(truncatedPrimeDivisorVariance ((N : ℝ) ^ α))) ^ m) atTop (𝓝 0) := by
  have hraw' (N : ℕ) (hN : 0 < N) :
      (2 : ℝ) ^ m * ((N : ℝ) ^ α) ^ m / (N : ℝ) = (2 : ℝ) ^ m := by
    simp [power_cutoff_bound_identity hN α m, hm]
  refine ⟨hraw', ?_⟩
  have hm0 : m ≠ 0 := by rintro rfl; norm_num at hm
  have hv := cutoffVariance_tendsto_from_ratio (power_cutoff_variance_ratio hα)
  have hs : Tendsto (fun N : ℕ => √(truncatedPrimeDivisorVariance ((N : ℝ) ^ α))) atTop atTop := by
    simpa only [sqrt_eq_rpow] using (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp hv
  have hp : Tendsto (fun N : ℕ => (√(truncatedPrimeDivisorVariance ((N : ℝ) ^ α))) ^ m)
      atTop atTop := by
    simpa only [rpow_natCast] using
      (tendsto_rpow_atTop (show 0 < (m : ℝ) from Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm0))).comp hs
  have ht := hp.inv_tendsto_atTop.const_mul ((2 : ℝ) ^ m)
  refine (by simpa only [mul_zero, ← div_eq_mul_inv] using ht :
    Tendsto (fun N : ℕ => (2 : ℝ) ^ m /
      (√(truncatedPrimeDivisorVariance ((N : ℝ) ^ α))) ^ m) atTop (𝓝 0)).congr' ?_
  exact (eventually_gt_atTop (0 : ℕ)).mono fun N hN => by simp only [hraw' N hN]

/-- Above the fixed-power threshold, even the standardized comparison bound diverges.
Math Workspace anchor: h-a0170b688cbdc451 -/
theorem powerPrimeDivisor_moment_error_above {α : ℝ} (hα : 0 < α) {m : ℕ}
    (hm : 1 < α * m) :
    Tendsto (fun N : ℕ => ((2 : ℝ) ^ m * ((N : ℝ) ^ α) ^ m / (N : ℝ)) /
      (√(truncatedPrimeDivisorVariance ((N : ℝ) ^ α))) ^ m) atTop atTop := by
  let V (N : ℕ) := truncatedPrimeDivisorVariance ((N : ℝ) ^ α)
  let δ := α * (m : ℝ) - 1
  let r := (m : ℝ) / 2
  have hr : 0 ≤ r := by dsimp only [r]; positivity
  have hδ : 0 < δ := sub_pos.mpr hm
  have hv := power_cutoff_variance_ratio hα
  have hV := cutoffVariance_tendsto_from_ratio hv
  have hR : Tendsto (fun N : ℕ => (√(V N)) ^ m / (N : ℝ) ^ δ) atTop (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · have hlog := ((isLittleO_log_rpow_rpow_atTop r hδ).tendsto_div_nhds_zero.comp
        (tendsto_natCast_atTop_atTop : Tendsto (fun N : ℕ => (N : ℝ)) atTop atTop)).const_mul ((2 : ℝ) ^ r)
      refine squeeze_zero' (Eventually.of_forall fun _ => by positivity) ?_
        (by simpa only [mul_zero, Function.comp_apply, mul_div_assoc] using hlog)
      filter_upwards [eventually_gt_atTop (1 : ℕ), primeDivisorLogLog_tendsto.eventually_gt_atTop 0,
        hv.eventually (gt_mem_nhds (by norm_num : (1 : ℝ) < 2)),
        hV.eventually_ge_atTop 0] with N hN hL hratio hV0
      have hNr : (1 : ℝ) < N := by exact_mod_cast hN
      have hlog0 : 0 ≤ log (N : ℝ) := (log_pos hNr).le
      have hlim : V N ≤ 2 * log (N : ℝ) := by
        have h := ((div_lt_iff₀ hL).mp hratio).le
        exact h.trans (mul_le_mul_of_nonneg_left (log_le_self hlog0) (by norm_num))
      have hs (x : ℝ) (hx : 0 ≤ x) : (√x) ^ m = x ^ r := by
        rw [sqrt_eq_rpow, show r = (1 / 2 : ℝ) * (m : ℝ) by dsimp only [r]; ring,
          rpow_mul hx, rpow_natCast]
      change (√(V N)) ^ m / (N : ℝ) ^ δ ≤
        (2 : ℝ) ^ r * (log (N : ℝ) ^ r / (N : ℝ) ^ δ)
      rw [hs _ hV0, ← mul_div_assoc, ← mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hlog0]
      exact div_le_div_of_nonneg_right (rpow_le_rpow hV0 hlim hr) (rpow_nonneg (Nat.cast_nonneg N) _)
    · filter_upwards [eventually_gt_atTop (0 : ℕ), hV.eventually_gt_atTop 0] with N hN hVN
      exact div_pos (pow_pos (sqrt_pos.mpr hVN) _) (rpow_pos_of_pos (by exact_mod_cast hN) _)
  refine (hR.inv_tendsto_nhdsGT_zero.const_mul_atTop (by positivity : (0 : ℝ) < 2 ^ m)).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
  change (2 : ℝ) ^ m * ((√(V N)) ^ m / (N : ℝ) ^ δ)⁻¹ = _
  rw [inv_div, ← mul_div_assoc, ← power_cutoff_bound_identity hN α m]

/-- The omitted mean is bounded above by the omitted reciprocal sum, with rounding error
at most the number of prime coordinates divided by the sample size.
Math Workspace anchor: h-a0170b688cbdc451 -/
theorem largePrimeDivisorCount_mean_rounding {N : ℕ} (hN : 0 < N) (z : ℝ) :
    let R := uniformNatMean N (fun n => (largePrimeDivisorCount n z : ℝ))
    let A := ∑ p ∈ primesUpToReal N \ primesUpToReal z, (1 / (p : ℝ))
    R ≤ A ∧ |R - A| ≤ ((primesUpToReal N).card : ℝ) / (N : ℝ) := by
  dsimp only
  rw [largePrimeDivisorCount_mean_formula]
  refine ⟨sum_le_sum fun p hp => ?_, primeIndicator_sum_rounding hN sdiff_subset⟩
  rw [← uniformNatMean_divisorIndicator]
  exact sub_nonneg.mp (uniformNatMean_divisorIndicator_rounding hN
    (mem_primesUpToReal.mp (mem_sdiff.mp hp).1).1.pos).1

/-- The omitted mean is β times the logarithm of the center, up to bounded error.
Math Workspace anchor: h-a0170b688cbdc451 -/
theorem logPowerPrimeDivisor_omitted_mean_error_bounded {β : ℝ} (hβ : 0 < β) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N in atTop,
      |uniformNatMean N (fun n => (largePrimeDivisorCount n (logPowerPrimeDivisorCutoff β N) : ℝ)) -
        β * log (primeDivisorLogLog N)| ≤ C := by
  obtain ⟨C, hC, hb⟩ := primeReciprocalPrefix_bounded_error
  obtain ⟨D, hD, hd⟩ := logPowerPrimeDivisorCenter_error_bounded β
  refine ⟨1 + C + D, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (2 : ℕ), logPowerPrimeDivisorCutoff_eventually_le hβ, hd]
    with N hN hz hdN
  let y := logPowerPrimeDivisorCutoff β N
  let R := uniformNatMean N (fun n => (largePrimeDivisorCount n y : ℝ))
  let μ := primeReciprocalPrefix y
  let L := primeDivisorLogLog N
  have hR : |R - (primeReciprocalPrefix N - μ)| ≤ 1 := by
    have hsub : primesUpToReal y ⊆ primesUpToReal N := fun p hp =>
      mem_primesUpToReal.mpr ⟨(mem_primesUpToReal.mp hp).1, (mem_primesUpToReal.mp hp).2.trans hz⟩
    have hdiff : (∑ p ∈ primesUpToReal N \ primesUpToReal y, 1 / (p : ℝ)) =
        primeReciprocalPrefix N - μ :=
      eq_sub_of_add_eq (sum_sdiff (f := fun p : ℕ => 1 / (p : ℝ)) hsub)
    rw [← hdiff]
    have hNpos : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
    have hcard : (primesUpToReal (N : ℝ)).card ≤ N := by
      simpa [primesUpToReal] using
        (card_filter_le (s := Ioc 0 ⌊(N : ℝ)⌋₊) (p := Nat.Prime))
    exact (largePrimeDivisorCount_mean_rounding (by omega : 0 < N) y).2.trans
      ((div_le_one₀ hNpos).mpr (Nat.cast_le.mpr hcard))
  change |R - β * log L| ≤ _
  have he := hb (N : ℝ) (by exact_mod_cast hN)
  have heq : R - β * log L = (R - (primeReciprocalPrefix N - μ)) +
      ((primeReciprocalPrefix N - L) - (μ - (L - β * log L))) := by ring
  rw [heq]
  have hp := abs_sub_le (primeReciprocalPrefix N - L) 0 (μ - (L - β * log L))
  simp only [sub_zero, zero_sub, abs_neg] at hp
  exact (abs_add_le _ _).trans ((add_le_add hR
    (hp.trans (add_le_add he hdN))).trans (by linarith))

/-- After division by the square root of the center, the omitted mean vanishes.
Math Workspace anchor: h-a0170b688cbdc451 -/
theorem logPowerPrimeDivisor_omitted_mean_scaled_tendsto {β : ℝ} (hβ : 0 < β) :
    Tendsto (fun N => uniformNatMean N
      (fun n => (largePrimeDivisorCount n (logPowerPrimeDivisorCutoff β N) : ℝ)) /
        √(primeDivisorLogLog N)) atTop (𝓝 0) := by
  obtain ⟨C, _, hb⟩ := logPowerPrimeDivisor_omitted_mean_error_bounded hβ
  have hs : Tendsto (fun N => √(primeDivisorLogLog N)) atTop atTop := by
    simpa only [sqrt_eq_rpow] using
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp primeDivisorLogLog_tendsto
  have hlog := (primeDivisor_log_center_ratio (r := 1 / 2) (by norm_num)).const_mul β
  have hE := bounded_div_tendsto_zero hs hb
  simpa only [← sqrt_eq_rpow, ← mul_div_assoc, ← add_div, sub_add_cancel, mul_zero, zero_add]
    using hE.add hlog

/-- The centering correction vanishes on the square-root scale.
Math Workspace anchor: h-2e4d164dbf60d6ec -/
theorem logPowerPrimeDivisor_center_scaled_tendsto (β : ℝ) :
    Tendsto (fun N => (primeReciprocalPrefix (logPowerPrimeDivisorCutoff β N) -
      primeDivisorLogLog N) / √(primeDivisorLogLog N)) atTop (𝓝 0) := by
  obtain ⟨C, _, hb⟩ := logPowerPrimeDivisorCenter_error_bounded β
  have hs : Tendsto (fun N => √(primeDivisorLogLog N)) atTop atTop := by
    simpa only [sqrt_eq_rpow] using
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp primeDivisorLogLog_tendsto
  have hlog := (primeDivisor_log_center_ratio (r := 1 / 2) (by norm_num)).const_mul β
  have hE := bounded_div_tendsto_zero hs hb
  have ht := hE.sub hlog
  simp only [← sqrt_eq_rpow, ← mul_div_assoc, ← sub_div, mul_zero, sub_zero] at ht
  refine ht.congr' (Eventually.of_forall fun N => ?_)
  congr 1
  ring

end

end MathLibrary.ClassicalNumberTheory
