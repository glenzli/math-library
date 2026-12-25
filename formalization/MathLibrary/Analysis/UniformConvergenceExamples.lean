import MathLibrary.Analysis.FunctionSequences
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

/-!
# Uniform limits of powers and a cosine series

A sequence index `n : ℕ` denotes the textbook's positive index `n+1`.
For partial sums, the index remains the number of terms.
-/

open Filter Finset Set
open scoped Topology BigOperators

namespace MathLibrary.Analysis

/-! ## Powers on the unit interval -/

/-- The endpoint indicator giving the pointwise limit of powers on the unit interval. -/
noncomputable def endpoint_power_limit (x : ℝ) : ℝ :=
  if x = 1 then 1 else 0

/-- Positive integer powers converge pointwise to the right endpoint indicator. -/
theorem unit_powers_pointwise :
    ∀ x ∈ Set.Icc (0 : ℝ) 1, Tendsto (fun n : ℕ ↦ x ^ (n + 1)) atTop
      (𝓝 (endpoint_power_limit x)) := by
  intro x hx
  rcases hx.2.eq_or_lt with heq | hlt
  · subst x
    simpa only [endpoint_power_limit, if_pos rfl, one_pow] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 1))
  · have hpow := tendsto_pow_atTop_nhds_zero_of_abs_lt_one
      (by rwa [abs_of_nonneg hx.1] : |x| < 1)
    simpa only [endpoint_power_limit, if_neg hlt.ne, Function.comp_def] using
      hpow.comp (tendsto_add_atTop_nat 1)

private theorem unit_powers_half_open_lub (n : ℕ) :
    IsLUB (Set.range (fun x : Set.Ico (0 : ℝ) 1 ↦ (x : ℝ) ^ (n + 1))) 1 := by
  let E := Set.Ico (0 : ℝ) 1
  have hcl : (1 : ℝ) ∈ closure E := by
    dsimp [E]
    rw [closure_Ico zero_ne_one]
    exact ⟨zero_le_one, le_rfl⟩
  haveI : NeBot (𝓝[E] (1 : ℝ)) := mem_closure_iff_nhdsWithin_neBot.mp hcl
  refine ⟨?_, ?_⟩
  · rintro _ ⟨x, rfl⟩
    exact pow_le_one₀ x.2.1 x.2.2.le
  · intro B hB
    have hc : ContinuousWithinAt (fun x : ℝ ↦ x ^ (n + 1)) E 1 :=
      (continuous_id.pow (n + 1)).continuousWithinAt
    have hlim : Tendsto (fun x : ℝ ↦ x ^ (n + 1)) (𝓝[E] (1 : ℝ)) (𝓝 1) := by
      simpa only [ContinuousWithinAt, one_pow] using hc
    have hevent : ∀ᶠ x in 𝓝[E] (1 : ℝ), x ∈ E := self_mem_nhdsWithin
    exact le_of_tendsto hlim (hevent.mono fun x hx ↦ hB (mem_range_self (⟨x, hx⟩ : E)))

/-- Each positive power has error supremum one on the closed unit interval,
and no point attains that value. Uniform convergence fails on both the closed
interval and the interval with its right endpoint deleted. -/
theorem unit_powers_sup_error_and_not_uniform :
    (∀ n : ℕ,
      sSup (Set.range (fun x : Set.Icc (0 : ℝ) 1 ↦ |(x : ℝ) ^ (n + 1) - endpoint_power_limit x|)) = 1 ∧
        ∀ x ∈ Set.Icc (0 : ℝ) 1, |x ^ (n + 1) - endpoint_power_limit x| < 1) ∧
      (¬ ∃ f : ℝ → ℝ, TendstoUniformlyOn (fun n : ℕ ↦ fun x : ℝ ↦ x ^ (n + 1)) f atTop
        (Set.Icc (0 : ℝ) 1)) ∧
      (¬ ∃ f : ℝ → ℝ, TendstoUniformlyOn (fun n : ℕ ↦ fun x : ℝ ↦ x ^ (n + 1)) f atTop
        (Set.Ico (0 : ℝ) 1)) := by
  let E := Set.Icc (0 : ℝ) 1
  let H := Set.Ico (0 : ℝ) 1
  have hsubset : H ⊆ E := Ico_subset_Icc_self
  have herror (n : ℕ) (x : ℝ) (hx : x ∈ E) :
      |x ^ (n + 1) - endpoint_power_limit x| < 1 := by
    rcases hx.2.eq_or_lt with h | h
    · subst x
      norm_num [endpoint_power_limit]
    · rw [endpoint_power_limit, if_neg h.ne, sub_zero, abs_of_nonneg (pow_nonneg hx.1 _)]
      exact pow_lt_one₀ hx.1 h (Nat.succ_ne_zero _)
  have hhalf : ¬ ∃ f : ℝ → ℝ, TendstoUniformlyOn (fun n : ℕ ↦ fun x : ℝ ↦ x ^ (n + 1)) f atTop H := by
    rintro ⟨f, hf⟩
    have hfzero : EqOn f (fun _ ↦ 0) H := by
      intro x hx
      have hz := unit_powers_pointwise x (hsubset hx)
      rw [endpoint_power_limit, if_neg hx.2.ne] at hz
      exact tendsto_nhds_unique (hf.tendsto_at hx) hz
    have h := hf.congr_right hfzero
    obtain ⟨N, hN⟩ := eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp h (1 / 2) (by norm_num))
    have hb : (1 / 2 : ℝ) ∈ upperBounds
        (Set.range (fun x : H ↦ (x : ℝ) ^ (N + 1))) := by
      rintro _ ⟨x, rfl⟩
      have hnear := hN N le_rfl x x.2
      rw [Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg (pow_nonneg x.2.1 _)] at hnear
      exact hnear.le
    have hbad := (unit_powers_half_open_lub N).2 hb
    norm_num at hbad
  refine ⟨fun n ↦ ⟨?_, herror n⟩, ?_, hhalf⟩
  · have hlub : IsLUB
        (Set.range (fun x : E ↦ |(x : ℝ) ^ (n + 1) - endpoint_power_limit x|)) 1 := by
      refine ⟨?_, ?_⟩
      · rintro _ ⟨x, rfl⟩
        exact (herror n x x.2).le
      · intro B hB
        apply (unit_powers_half_open_lub n).2
        rintro _ ⟨x, rfl⟩
        have hvalue := hB (mem_range_self (⟨(x : ℝ), hsubset x.2⟩ : E))
        change |(x : ℝ) ^ (n + 1) - endpoint_power_limit x| ≤ B at hvalue
        rwa [endpoint_power_limit, if_neg x.2.2.ne, sub_zero, abs_of_nonneg (pow_nonneg x.2.1 _)]
          at hvalue
    haveI : Nonempty E := ⟨⟨0, le_rfl, zero_le_one⟩⟩
    exact hlub.csSup_eq (range_nonempty _)
  · rintro ⟨f, h⟩
    exact hhalf ⟨f, h.mono hsubset⟩

/-- On any closed initial interval ending strictly below one, the powers
converge uniformly to zero. The maximum error is attained at the right
endpoint, including for the singleton interval at zero. -/
theorem unit_powers_uniform_on_shorter_interval {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r < 1) :
    TendstoUniformlyOn (fun n : ℕ ↦ fun x : ℝ ↦ x ^ (n + 1)) (fun _ ↦ 0) atTop
      (Set.Icc 0 r) ∧
      ∀ n : ℕ, IsGreatest (Set.range (fun x : Set.Icc 0 r ↦ |(x : ℝ) ^ (n + 1)|)) (r ^ (n + 1)) := by
  have hpow : Tendsto (fun n : ℕ ↦ r ^ (n + 1)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_abs_lt_one (by rwa [abs_of_nonneg hr₀])).comp
      (tendsto_add_atTop_nat 1)
  have hupper (n : ℕ) {x : ℝ} (hx : x ∈ Set.Icc 0 r) :
      |x ^ (n + 1)| ≤ r ^ (n + 1) := by
    rw [abs_of_nonneg (pow_nonneg hx.1 _)]
    exact pow_le_pow_left₀ hx.1 hx.2 _
  refine ⟨Metric.tendstoUniformlyOn_iff.mpr ?_, fun n ↦ ⟨?_, ?_⟩⟩
  · intro ε hε
    filter_upwards [hpow.eventually (gt_mem_nhds hε)] with n hn x hx
    rw [Real.dist_eq, zero_sub, abs_neg]
    exact (hupper n hx).trans_lt hn
  · exact ⟨⟨r, hr₀, le_rfl⟩, abs_of_nonneg (pow_nonneg hr₀ _)⟩
  · rintro _ ⟨x, rfl⟩
    exact hupper n x.2

/-! ## A uniformly convergent cosine series -/

/-- The terms `cos(kx)/(k(k+1))`, indexed from zero. -/
noncomputable def cosine_telescope_term (k : ℕ) (x : ℝ) : ℝ :=
  Real.cos (((k : ℝ) + 1) * x) * telescoping_reciprocal_term k

/-- The cosine series with the telescoping reciprocal coefficients. -/
noncomputable def cosine_telescope_sum (x : ℝ) : ℝ :=
  ∑' k, cosine_telescope_term k x

private theorem cosine_telescope_term_bound (k : ℕ) (x : ℝ) :
    |cosine_telescope_term k x| ≤ telescoping_reciprocal_term k := by
  have hnonneg : 0 ≤ telescoping_reciprocal_term k := by
    unfold telescoping_reciprocal_term
    positivity
  rw [cosine_telescope_term, abs_mul, abs_of_nonneg hnonneg]
  exact (mul_le_mul_of_nonneg_right (Real.abs_cos_le_one _) hnonneg).trans_eq (one_mul _)

/-- The cosine series converges uniformly on the entire real line. Its
maximum error after `N` terms is `1/(N+1)`, attained at zero. -/
theorem cosine_telescope_uniform_and_exact_error :
    TendstoUniformly (fun N x ↦ ∑ k ∈ range N, cosine_telescope_term k x) cosine_telescope_sum atTop ∧
      ∀ N : ℕ,
        IsGreatest (Set.range (fun x : ℝ ↦
          |cosine_telescope_sum x - ∑ k ∈ range N, cosine_telescope_term k x|)) (1 / ((N : ℝ) + 1)) := by
  have hM : Summable telescoping_reciprocal_term := by
    simpa only [Nat.add_zero] using (hasSum_telescoping_reciprocal_tail 0).summable
  refine ⟨tendstoUniformlyOn_univ.mp ?_, fun N ↦ ⟨?_, ?_⟩⟩
  · exact tendstoUniformlyOn_tsum_nat hM
      (by simpa only [Real.norm_eq_abs] using fun k x (_ : x ∈ (Set.univ : Set ℝ)) ↦
        cosine_telescope_term_bound k x)
  · refine ⟨0, ?_⟩
    change |cosine_telescope_sum 0 - ∑ k ∈ range N, cosine_telescope_term k 0| = _
    simp only [cosine_telescope_sum, cosine_telescope_term, mul_zero, Real.cos_zero, one_mul]
    rw [← hM.sum_add_tsum_nat_add N, add_sub_cancel_left,
      (hasSum_telescoping_reciprocal_tail N).tsum_eq, abs_of_nonneg (by positivity)]
  · rintro _ ⟨x, rfl⟩
    exact (reciprocal_majorant_series_bound (fun k ↦ cosine_telescope_term_bound k x)).2.2 N

private theorem cosine_telescope_term_interval_integral (k : ℕ) :
    (∫ x in (0 : ℝ)..Real.pi, cosine_telescope_term k x) = 0 := by
  let t : ℝ := (k : ℝ) + 1
  have ht : 0 < t := by dsimp [t]; positivity
  have hsin : Real.sin (t * Real.pi) = 0 := by
    simpa only [t, Nat.cast_add, Nat.cast_one] using Real.sin_nat_mul_pi (k + 1)
  change (∫ x in (0 : ℝ)..Real.pi, Real.cos (t * x) * telescoping_reciprocal_term k) = 0
  rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_comp_mul_left Real.cos ht.ne',
    mul_zero, integral_cos, hsin, Real.sin_zero, sub_zero, smul_zero, zero_mul]

/-- The uniform cosine sum is continuous, Darboux integrable on `[0,π]`,
and has integral zero on that interval. -/
theorem cosine_telescope_darboux_integral :
    Continuous cosine_telescope_sum ∧ Darboux.IntegrableOn cosine_telescope_sum 0 Real.pi ∧
      Darboux.lowerIntegral cosine_telescope_sum 0 Real.pi = 0 := by
  let p (N : ℕ) (x : ℝ) := ∑ k ∈ range N, cosine_telescope_term k x
  have hc (k : ℕ) : Continuous (cosine_telescope_term k) := by
    unfold cosine_telescope_term
    fun_prop
  have hp (N : ℕ) : Continuous (p N) := continuous_finset_sum _ fun k _ ↦ hc k
  have hu : TendstoUniformly p cosine_telescope_sum atTop := cosine_telescope_uniform_and_exact_error.1
  have hp_int (N : ℕ) : Darboux.IntegrableOn (p N) 0 Real.pi :=
    Darboux.integrableOn_of_continuousOn Real.pi_pos.le (hp N).continuousOn
  have hlim := darboux_integral_uniform_limit Real.pi_pos.le hp_int hu.tendstoUniformlyOn
  have hpartial (N : ℕ) : Darboux.lowerIntegral (p N) 0 Real.pi = 0 := by
    rw [← Darboux.orientedIntegral_of_le Real.pi_pos.le,
      Darboux.orientedIntegral_eq_intervalIntegral_of_continuousOn (hp N).continuousOn]
    unfold p
    rw [intervalIntegral.integral_finset_sum (fun k _ ↦ (hc k).intervalIntegrable 0 Real.pi)]
    exact Finset.sum_eq_zero fun k _ ↦ cosine_telescope_term_interval_integral k
  have hzero : Tendsto (fun N ↦ Darboux.lowerIntegral (p N) 0 Real.pi) atTop (𝓝 0) := by
    simpa only [hpartial] using (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (0 : ℝ)) atTop (𝓝 0))
  exact ⟨hu.continuous (Frequently.of_forall hp), hlim.1, tendsto_nhds_unique hlim.2.2 hzero⟩

end MathLibrary.Analysis
