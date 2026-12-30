import MathLibrary.ClassicalNumberTheory.PrimeDivisorCharacteristic

/-! # The Erdős–Kac theorem and its paired exercises -/

namespace MathLibrary.ClassicalNumberTheory

open ArithmeticFunction Filter Finset Real
open scoped ArithmeticFunction.omega ArithmeticFunction.Omega BigOperators Topology

noncomputable section

/-- Center and scale a prime-divisor statistic using the common logarithmic center.
Math Workspace anchor: h-f2d1d2f5844fdf4a -/
def standardizedPrimeDivisorCount (f : ℕ → ℕ) (N n : ℕ) : ℝ :=
  ((f n : ℝ) - primeDivisorLogLog N) / √(primeDivisorLogLog N)

private theorem uniformNatProportion_congr {N : ℕ} {P Q : ℕ → Prop}
    (h : ∀ n ∈ Ioc 0 N, P n ↔ Q n) :
    uniformNatProportion N P = uniformNatProportion N Q :=
  (uniformNatProportion_mono fun n hn => (h n hn).mp).antisymm
    (uniformNatProportion_mono fun n hn => (h n hn).mpr)

private theorem uniformNatProportion_abs_gt_le_first {N : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (f : ℕ → ℝ) (hf : ∀ n ∈ Ioc 0 N, 0 ≤ f n) :
    uniformNatProportion N (fun n => δ < |f n|) ≤ uniformNatMean N f / δ := by
  classical
  rw [uniformNatProportion_eq_mean, div_eq_inv_mul, ← UniformNatMean.const_mul]
  refine UniformNatMean.mono fun n hn => ?_
  rw [abs_of_nonneg (hf n hn)]
  by_cases h : δ < f n
  · rw [if_pos h, inv_mul_eq_div]
    exact (one_le_div₀ hδ).mpr h.le
  · rw [if_neg h]
    exact mul_nonneg (by positivity) (hf n hn)

private theorem uniformNatProportion_add_small {f g : ℕ → ℕ → ℝ}
    (hf : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun N => uniformNatProportion N (fun n => ε < |f N n|)) atTop (𝓝 0))
    (hg : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun N => uniformNatProportion N (fun n => ε < |g N n|)) atTop (𝓝 0))
    (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun N => uniformNatProportion N (fun n => ε < |f N n + g N n|)) atTop (𝓝 0) := by
  have hhalf : 0 < ε / 2 := by positivity
  apply squeeze_zero (fun N => uniformNatProportion_nonneg N _) ?_
    (by simpa only [zero_add] using (hf _ hhalf).add (hg _ hhalf))
  refine fun N => uniformNatProportion_le_add fun n _ hn => ?_
  by_contra! h
  linarith [abs_add_le (f N n) (g N n), h.1, h.2]

private theorem uniformNatProportion_small_constant {c : ℕ → ℝ} (hc : Tendsto c atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun N => uniformNatProportion N (fun _ => ε < |c N|)) atTop (𝓝 0) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Metric.tendsto_nhds.mp hc ε hε] with N hN
  rw [Real.dist_eq, sub_zero] at hN
  simp [uniformNatProportion, not_lt_of_ge hN.le]

private theorem uniformNatProportion_small_second_moment {f : ℕ → ℕ → ℝ}
    (h : Tendsto (fun N => uniformNatMean N (fun n => f N n ^ 2)) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun N => uniformNatProportion N (fun n => ε < |f N n|)) atTop (𝓝 0) := by
  exact squeeze_zero (fun N => uniformNatProportion_nonneg N _)
    (fun N => uniformNatProportion_abs_gt_le hε (f N))
    (by simpa only [zero_div] using h.div_const (ε ^ 2))

private theorem truncatedPrimeDivisor_scale_tendsto (β : ℝ) :
    Tendsto (fun N => √(truncatedPrimeDivisorVariance (logPowerPrimeDivisorCutoff β N)) /
      √(primeDivisorLogLog N) - 1) atTop (𝓝 0) := by
  have h := (logPowerPrimeDivisorVariance_ratio β).sqrt.sub_const (1 : ℝ)
  simp only [sqrt_one, sub_self] at h
  refine h.congr' ?_
  filter_upwards [(logPowerPrimeDivisorVariance_tendsto β).eventually_ge_atTop 0] with N hN
  rw [sqrt_div hN]

private theorem omittedPrimeDivisor_small {β : ℝ} (hβ : 0 < β) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun N => uniformNatProportion N (fun n => ε <
      |(largePrimeDivisorCount n (logPowerPrimeDivisorCutoff β N) : ℝ) /
        √(primeDivisorLogLog N)|)) atTop (𝓝 0) := by
  let R (N n : ℕ) := (largePrimeDivisorCount n (logPowerPrimeDivisorCutoff β N) : ℝ) /
    √(primeDivisorLogLog N)
  have h : Tendsto (fun N => uniformNatMean N (R N)) atTop (𝓝 0) := by
    simpa only [R, div_eq_inv_mul, UniformNatMean.const_mul] using
      logPowerPrimeDivisor_omitted_mean_scaled_tendsto hβ
  exact squeeze_zero (fun N => uniformNatProportion_nonneg N _)
    (fun N => uniformNatProportion_abs_gt_le_first hε (R N) (fun n _ => by dsimp only [R]; positivity))
    (by simpa only [zero_div] using h.div_const ε)

private theorem scaledTruncatedPrimeDivisor_small {β : ℝ} (hβ : 0 < β) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun N => uniformNatProportion N (fun n => ε <
      |(√(truncatedPrimeDivisorVariance (logPowerPrimeDivisorCutoff β N)) /
          √(primeDivisorLogLog N) - 1) * standardizedTruncatedPrimeDivisorCount β N n|))
      atTop (𝓝 0) := by
  have hm := standardizedTruncatedPrimeDivisor_moment_tendsto hβ 2
  have ht := ((truncatedPrimeDivisor_scale_tendsto β).pow 2).mul hm
  exact uniformNatProportion_small_second_moment
    (by simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0), zero_mul, mul_pow, UniformNatMean.const_mul] using ht) hε

/-- Removing the logarithmic cutoff changes the standardized statistic by a term that tends
to zero in probability.
Math Workspace anchor: h-2e4d164dbf60d6ec -/
theorem truncatedPrimeDivisor_remove_cutoff {β : ℝ} (hβ : 0 < β) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun N => uniformNatProportion N (fun n => ε <
      |standardizedPrimeDivisorCount ω N n - standardizedTruncatedPrimeDivisorCount β N n|))
      atTop (𝓝 0) := by
  let z := logPowerPrimeDivisorCutoff β
  let L := primeDivisorLogLog
  let V N := truncatedPrimeDivisorVariance (z N)
  let W := standardizedTruncatedPrimeDivisorCount β
  let S (N n : ℕ) := (√(V N) / √(L N) - 1) * W N n
  let c (N : ℕ) := (primeReciprocalPrefix (z N) - L N) / √(L N)
  let R (N n : ℕ) := (largePrimeDivisorCount n (z N) : ℝ) / √(L N)
  have hS := scaledTruncatedPrimeDivisor_small hβ
  have hc (δ : ℝ) (hδ : 0 < δ) :
      Tendsto (fun N => uniformNatProportion N (fun _ => δ < |c N|)) atTop (𝓝 0) :=
    uniformNatProportion_small_constant (logPowerPrimeDivisor_center_scaled_tendsto β) hδ
  have hR := omittedPrimeDivisor_small hβ
  have ht := uniformNatProportion_add_small (f := S)
    (g := fun N n => c N + R N n) hS
    (uniformNatProportion_add_small (f := fun N _ => c N) (g := R) hc hR) ε hε
  refine ht.congr' ?_
  filter_upwards [primeDivisorLogLog_tendsto.eventually_gt_atTop 0,
    (logPowerPrimeDivisorVariance_tendsto β).eventually_gt_atTop 0] with N hL hV
  refine uniformNatProportion_congr fun n hn => ?_
  have hs := cardDistinctFactors_split (mem_Ioc.mp hn).1 (z N)
  have hs' : (ω n : ℝ) = truncatedPrimeDivisorCount (z N) n + largePrimeDivisorCount n (z N) := hs
  have he : standardizedPrimeDivisorCount ω N n - W N n = S N n + (c N + R N n) := by
    rw [standardizedPrimeDivisorCount, hs']
    dsimp only [S, c, R, W, standardizedTruncatedPrimeDivisorCount, L, V, z]
    field_simp [sqrt_ne_zero'.mpr hL, sqrt_ne_zero'.mpr hV]
    ring
  change (ε < |S N n + (c N + R N n)|) ↔
    (ε < |standardizedPrimeDivisorCount ω N n - W N n|)
  rw [he]

/-- Erdős–Kac for the number of distinct prime factors, with any fixed positive log-cutoff power.
Math Workspace anchor: h-2e4d164dbf60d6ec -/
theorem cardDistinctFactors_erdosKac_with_cutoff {β : ℝ} (hβ : 0 < β) (x : ℝ) :
    Tendsto (fun N => uniformNatProportion N (fun n => standardizedPrimeDivisorCount ω N n ≤ x))
      atTop (𝓝 (standardNormalCDF x)) :=
  uniformNatProportion_tendsto_of_small_perturbation continuous_standardNormalCDF
    (standardizedTruncatedPrimeDivisor_cdf_tendsto hβ) (truncatedPrimeDivisor_remove_cutoff hβ) x

/-- Theorem 10.2 for distinct prime factors.
Math Workspace anchor: h-2e4d164dbf60d6ec -/
theorem cardDistinctFactors_erdosKac (x : ℝ) :
    Tendsto (fun N => uniformNatProportion N (fun n => standardizedPrimeDivisorCount ω N n ≤ x))
      atTop (𝓝 (standardNormalCDF x)) :=
  cardDistinctFactors_erdosKac_with_cutoff (β := 1) zero_lt_one x

private theorem primeDivisor_repetitions_scaled_small (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun N => uniformNatProportion N (fun n => ε <
      |((Ω n : ℝ) - (ω n : ℝ)) / √(primeDivisorLogLog N)|)) atTop (𝓝 0) := by
  apply uniformNatProportion_small_second_moment ?_ hε
  refine squeeze_zero' (Eventually.of_forall fun _ => UniformNatMean.nonneg (fun _ _ => sq_nonneg _)) ?_
    (by simpa only [mul_zero, ← div_eq_mul_inv] using
      (primeDivisorLogLog_tendsto.inv_tendsto_atTop.const_mul (7 : ℝ)))
  filter_upwards [eventually_gt_atTop (0 : ℕ), primeDivisorLogLog_tendsto.eventually_gt_atTop 0]
    with N hN hL
  simp_rw [div_pow, div_eq_inv_mul, UniformNatMean.const_mul, sq_sqrt hL.le]
  exact mul_le_mul_of_nonneg_left (primeRepeated_square_mean_le_seven hN) (inv_nonneg.mpr hL.le)
    |>.trans_eq (by simp only [Pi.inv_apply]; ring)

private theorem standardizedPrimeDivisorCount_difference (N n : ℕ) :
    standardizedPrimeDivisorCount Ω N n - standardizedPrimeDivisorCount ω N n =
      ((Ω n : ℝ) - (ω n : ℝ)) / √(primeDivisorLogLog N) := by
  rw [standardizedPrimeDivisorCount, standardizedPrimeDivisorCount, ← sub_div]
  congr 1
  ring

/-- Theorem 10.2 for prime factors counted with multiplicity.
Math Workspace anchor: h-2e4d164dbf60d6ec -/
theorem cardFactors_erdosKac (x : ℝ) :
    Tendsto (fun N => uniformNatProportion N (fun n => standardizedPrimeDivisorCount Ω N n ≤ x))
      atTop (𝓝 (standardNormalCDF x)) := by
  apply uniformNatProportion_tendsto_of_small_perturbation continuous_standardNormalCDF cardDistinctFactors_erdosKac
  intro δ hδ
  simpa only [standardizedPrimeDivisorCount_difference] using primeDivisor_repetitions_scaled_small δ hδ

/-- The masses at the endpoints of a standardized prime-divisor window vanish.
Math Workspace anchor: h-6521e71348a24f5b -/
theorem cardDistinctFactors_erdosKac_endpoint (x : ℝ) :
    Tendsto (fun N => uniformNatProportion N (fun n => standardizedPrimeDivisorCount ω N n = x))
      atTop (𝓝 0) :=
  uniformNatProportion_singleton_tendsto continuous_standardNormalCDF cardDistinctFactors_erdosKac x

/-- Exercise 10.4. Including both endpoints gives the central Gaussian probability.
Math Workspace anchor: h-6521e71348a24f5b -/
theorem cardDistinctFactors_erdosKac_closed_window {a : ℝ} (ha : 0 < a) :
    Tendsto (fun N => uniformNatProportion N (fun n =>
      |(ω n : ℝ) - primeDivisorLogLog N| ≤ a * √(primeDivisorLogLog N)))
      atTop (𝓝 (2 * standardNormalCDF a - 1)) := by
  have ht := uniformNatProportion_Icc_tendsto continuous_standardNormalCDF cardDistinctFactors_erdosKac
    (show -a ≤ a by linarith)
  rw [standardNormalCDF_neg, show standardNormalCDF a - (1 - standardNormalCDF a) =
    2 * standardNormalCDF a - 1 by ring] at ht
  refine ht.congr' ?_
  filter_upwards [primeDivisorLogLog_tendsto.eventually_gt_atTop 0] with N hN
  refine uniformNatProportion_congr fun n _ => ?_
  rw [← abs_le, standardizedPrimeDivisorCount, abs_div, abs_of_pos (sqrt_pos.mpr hN),
    div_le_iff₀ (sqrt_pos.mpr hN)]

/-- Exercise 10.4. Excluding both endpoints gives the same limit.
Math Workspace anchor: h-6521e71348a24f5b -/
theorem cardDistinctFactors_erdosKac_open_window {a : ℝ} (ha : 0 < a) :
    Tendsto (fun N => uniformNatProportion N (fun n =>
      |(ω n : ℝ) - primeDivisorLogLog N| < a * √(primeDivisorLogLog N)))
      atTop (𝓝 (2 * standardNormalCDF a - 1)) := by
  have ht := uniformNatProportion_Ioo_tendsto continuous_standardNormalCDF cardDistinctFactors_erdosKac
    (show -a < a by linarith)
  rw [standardNormalCDF_neg, show standardNormalCDF a - (1 - standardNormalCDF a) =
    2 * standardNormalCDF a - 1 by ring] at ht
  refine ht.congr' ?_
  filter_upwards [primeDivisorLogLog_tendsto.eventually_gt_atTop 0] with N hN
  refine uniformNatProportion_congr fun n _ => ?_
  rw [← abs_lt, standardizedPrimeDivisorCount, abs_div, abs_of_pos (sqrt_pos.mpr hN),
    div_lt_iff₀ (sqrt_pos.mpr hN)]

/-- Exercise 10.5. The two tests at the common center disagree on a vanishing proportion.
Math Workspace anchor: h-d7cb30ad703ccf70 -/
theorem primeDivisor_center_comparison_disagreement_tendsto :
    Tendsto (fun N => uniformNatProportion N (fun n =>
      ((ω n : ℝ) ≤ primeDivisorLogLog N) ≠ ((Ω n : ℝ) ≤ primeDivisorLogLog N)))
      atTop (𝓝 0) := by
  let X := standardizedPrimeDivisorCount ω
  let D (N n : ℕ) := ((Ω n : ℝ) - (ω n : ℝ)) / √(primeDivisorLogLog N)
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hF⟩ := Metric.continuousAt_iff.mp
    (continuous_standardNormalCDF.continuousAt (x := 0)) (ε / 2) (by positivity)
  let η := δ / 2
  have hη : 0 < η := by dsimp only [η]; positivity
  have hh : standardNormalCDF 0 - standardNormalCDF (-η) < ε / 2 := by
    have h := hF (x := -η) (by
      rw [Real.dist_eq, sub_zero, abs_neg, abs_of_pos hη]
      dsimp only [η]
      linarith)
    rw [Real.dist_eq, abs_lt] at h
    linarith [h.1]
  have hI := uniformNatProportion_Ioc_tendsto cardDistinctFactors_erdosKac (a := -η) (b := 0) (by linarith)
  have hD := primeDivisor_repetitions_scaled_small η hη
  filter_upwards [primeDivisorLogLog_tendsto.eventually_gt_atTop 0,
    hI.eventually (gt_mem_nhds hh), hD.eventually (gt_mem_nhds (show (0 : ℝ) < ε / 2 by positivity))]
    with N hL hN hDN
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (uniformNatProportion_nonneg N _)]
  have h := uniformNatProportion_le_add (N := N)
    (P := fun n => ((ω n : ℝ) ≤ primeDivisorLogLog N) ≠ ((Ω n : ℝ) ≤ primeDivisorLogLog N))
    (Q := fun n => -η < X N n ∧ X N n ≤ 0) (R := fun n => η < |D N n|) (fun n _ hn => by
      have hm : (ω n : ℝ) ≤ Ω n := by exact_mod_cast cardDistinctFactors_le_cardFactors n
      have hω : (ω n : ℝ) ≤ primeDivisorLogLog N := by
        by_contra h
        exact hn (propext ⟨fun hh' => (h hh').elim, fun hh' => hm.trans hh'⟩)
      have hΩ : primeDivisorLogLog N < (Ω n : ℝ) := by
        by_contra! h
        exact hn (propext ⟨fun _ => h, fun _ => hω⟩)
      by_cases he : η < |D N n|
      · exact Or.inr he
      · refine Or.inl ⟨?_, ?_⟩
        · have hp : 0 < standardizedPrimeDivisorCount Ω N n :=
            div_pos (sub_pos.mpr hΩ) (sqrt_pos.mpr hL)
          have hd : D N n ≤ η := (abs_le.mp (le_of_not_gt he)).2
          have heq : standardizedPrimeDivisorCount Ω N n - X N n = D N n :=
            standardizedPrimeDivisorCount_difference N n
          linarith
        · exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hω) (sqrt_nonneg _))
  change uniformNatProportion N (fun n => -η < X N n ∧ X N n ≤ 0) < ε / 2 at hN
  change uniformNatProportion N (fun n => η < |D N n|) < ε / 2 at hDN
  linarith

end

end MathLibrary.ClassicalNumberTheory
