import MathLibrary.Probability.BranchingProcesses.ExtinctionThreshold
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Probability.Moments.Variance

open Set Filter MeasureTheory MeasureTheory.Measure ProbabilityTheory
open scoped BigOperators ENNReal Topology

namespace MathLibrary.Probability.BranchingProcesses

/-- An exact polynomial second-order remainder of s^k about s=1.
The double geometric sum also covers k=0,1 without negative exponents. -/
noncomputable def second_count_remainder (s : ℝ) (k : ℕ) : ℝ :=
  ∑ j ∈ Finset.range k, geom_count s j

theorem second_count_remainder_identity (s : ℝ) (k : ℕ) :
    second_count_remainder s k * (1-s)^2 = s^k - 1 + (k : ℝ)*(1-s) := by
  have hgeom : ∀ j, geom_count s j * (1-s) = 1 - s^j :=
    fun j => geom_sum_mul_neg s j
  have hg : second_count_remainder s k * (1-s) = (k : ℝ) - geom_count s k := by
    unfold second_count_remainder
    rw [Finset.sum_mul]
    simp_rw [hgeom]
    rw [Finset.sum_sub_distrib]
    simp [geom_count]
  calc
    second_count_remainder s k * (1-s)^2 =
        (second_count_remainder s k * (1-s)) * (1-s) := by ring
    _ = ((k : ℝ) - geom_count s k) * (1-s) := by rw [hg]
    _ = _ := by rw [sub_mul, hgeom]; ring

theorem second_count_remainder_one (k : ℕ) :
    second_count_remainder 1 k = (k : ℝ) * ((k : ℝ)-1)/2 := by
  induction k with
  | zero => simp [second_count_remainder]
  | succ k ih =>
    rw [second_count_remainder, Finset.sum_range_succ]
    change second_count_remainder 1 k + geom_count 1 k = _
    rw [ih]
    simp [geom_count, Nat.cast_succ]
    ring

private theorem geom_count_bounds {s : ℝ} (hs : s ∈ Icc 0 1) (k : ℕ) :
    0 ≤ geom_count s k ∧ geom_count s k ≤ k := by
  refine ⟨Finset.sum_nonneg fun j _ => pow_nonneg hs.1 j, ?_⟩
  calc
    geom_count s k ≤ ∑ _i ∈ Finset.range k, (1 : ℝ) :=
      Finset.sum_le_sum fun i _ => pow_le_one₀ hs.1 hs.2
    _ = k := by simp

/-- Positive remainder and its sharp pointwise bound, including both
endpoints of the domain. -/
theorem second_count_remainder_bounds {s : ℝ} (hs : s ∈ Icc 0 1) (k : ℕ) :
    0 ≤ second_count_remainder s k ∧
    second_count_remainder s k ≤ (k : ℝ)*((k : ℝ)-1)/2 := by
  refine ⟨Finset.sum_nonneg fun j _ => (geom_count_bounds hs j).1, ?_⟩
  rw [← second_count_remainder_one]
  exact Finset.sum_le_sum fun j _ => by
    simpa [geom_count] using (geom_count_bounds hs j).2

theorem continuous_second_count_remainder (k : ℕ) :
    Continuous (fun s : ℝ => second_count_remainder s k) :=
  continuous_finset_sum _ fun _j _ => continuous_finset_sum _ fun i _ => continuous_id.pow i

/-- Survival generating function g(u)=1-f(1-u). -/
noncomputable def survival_pgf (p : ℕ → ℝ) (u : ℝ) : ℝ := 1 - pgf p (1-u)

/-- For any mean-one count law with finite second moment, the value of the
second-order coefficient is one half its variance about mean one. -/
noncomputable def critical_variance (p : ℕ → ℝ) : ℝ :=
  ∑' k : ℕ, p k * ((k : ℝ)-1)^2

private theorem remainder_summable
    {p : ℕ → ℝ} (hp : ∀ k, 0 ≤ p k)
    (hsecond : Summable (fun k : ℕ => p k * (k : ℝ)^2))
    {s : ℝ} (hs : s ∈ Icc 0 1) :
    Summable (fun k => p k * second_count_remainder s k) := by
  apply Summable.of_nonneg_of_le (fun k => mul_nonneg (hp k) (second_count_remainder_bounds hs k).1)
      _ hsecond
  intro k
  apply mul_le_mul_of_nonneg_left _ (hp k)
  have h := (second_count_remainder_bounds hs k).2
  have hk : 0 ≤ (k : ℝ) := Nat.cast_nonneg _
  nlinarith

private theorem critical_variance_hasSum
    {p : ℕ → ℝ} (hp : ∀ k, 0 ≤ p k)
    (hnorm : HasSum p 1) (hmean : HasSum (fun k : ℕ => p k * (k : ℝ)) 1)
    (hsecond : Summable (fun k : ℕ => p k * (k : ℝ)^2)) :
    HasSum (fun k => p k * ((k : ℝ)-1)^2)
      (2 * (∑' k, p k * second_count_remainder 1 k)) := by
  have hr := (remainder_summable hp hsecond (show (1 : ℝ) ∈ Icc 0 1 from ⟨zero_le_one,le_rfl⟩)).hasSum
  have hcomb := (hr.mul_left 2).add (hnorm.sub hmean)
  rw [sub_self, add_zero] at hcomb
  convert hcomb using 1
  funext k
  rw [second_count_remainder_one]
  ring

theorem critical_variance_eq_double_remainder
    {p : ℕ → ℝ} (hp : ∀ k, 0 ≤ p k)
    (hnorm : HasSum p 1) (hmean : HasSum (fun k : ℕ => p k * (k : ℝ)) 1)
    (hsecond : Summable (fun k : ℕ => p k * (k : ℝ)^2)) :
    critical_variance p = 2 * (∑' k, p k * second_count_remainder 1 k) :=
  (critical_variance_hasSum hp hnorm hmean hsecond).tsum_eq

/-- The difference quotient is exactly a convergent weighted remainder
series on (0,1]. This finite-polynomial identity avoids differentiation
under an infinite sum. -/
theorem critical_defect_eq_remainder
    {p : ℕ → ℝ} (hp : ∀ k, 0 ≤ p k)
    (hnorm : HasSum p 1) (hmean : HasSum (fun k : ℕ => p k * (k : ℝ)) 1)
    (hsecond : Summable (fun k : ℕ => p k * (k : ℝ)^2))
    {u : ℝ} (hu : u ∈ Ioc 0 1) :
    (u-survival_pgf p u) / u^2 =
        ∑' k, p k * second_count_remainder (1-u) k := by
  have hs : 1-u ∈ Icc 0 1 := ⟨by linarith [hu.2], by linarith [hu.1]⟩
  have hr := (remainder_summable hp hsecond hs).hasSum.mul_left (u^2)
  have hf := (pgf_summable hp hnorm.summable hs).hasSum.sub hnorm
  change HasSum (fun k => p k * (1-u)^k - p k) (pgf p (1-u)-1) at hf
  have hcomb := hf.add (hmean.mul_left u)
  have heq : (fun k => u^2 * (p k * second_count_remainder (1-u) k)) =
    (fun k => (p k * (1-u)^k - p k)+(u*(p k*(k:ℝ)))) := by
    funext k
    have h := second_count_remainder_identity (1-u) k
    rw [show 1-(1-u)=u by ring] at h
    calc
      u^2 * (p k * second_count_remainder (1-u) k) =
        p k * (second_count_remainder (1-u) k * u^2) := by ring
      _ = _ := by rw [h]; ring
  rw [heq] at hr
  have h := hr.tsum_eq.symm.trans hcomb.tsum_eq
  unfold survival_pgf
  apply (div_eq_iff (pow_ne_zero _ hu.1.ne')).2
  linarith

/-- Quadratic asymptotic coefficient for the survival PGF in the full
countably supported finite-second-moment law. -/
theorem critical_defect_limit
    {p : ℕ → ℝ} (hp : ∀ k, 0 ≤ p k)
    (hnorm : HasSum p 1) (hmean : HasSum (fun k : ℕ => p k * (k : ℝ)) 1)
    (hsecond : Summable (fun k : ℕ => p k * (k : ℝ)^2)) :
    Tendsto (fun u => (u-survival_pgf p u)/u^2) (𝓝[Ioc 0 1] 0)
      (𝓝 (critical_variance p/2)) := by
  have hlim : Tendsto (fun u : ℝ => ∑' k, p k * second_count_remainder (1-u) k)
      (𝓝[Ioc 0 1] 0) (𝓝 (∑' k, p k * second_count_remainder 1 k)) := by
    apply tendsto_tsum_of_dominated_convergence hsecond
    · intro k
      have hcont : Continuous (fun u : ℝ => p k * second_count_remainder (1-u) k) :=
        continuous_const.mul ((continuous_second_count_remainder k).comp
          (continuous_const.sub continuous_id))
      have hh : Tendsto (fun u : ℝ => p k * second_count_remainder (1-u) k)
          (𝓝[Ioc 0 1] 0) (𝓝 (p k * second_count_remainder (1-0) k)) :=
        hcont.continuousAt.continuousWithinAt
      simpa only [sub_zero] using hh
    · filter_upwards [self_mem_nhdsWithin (s := Ioc (0 : ℝ) 1) (a := 0)] with u hu k
      have hs : 1-u ∈ Icc 0 1 := ⟨by linarith [hu.2], by linarith [hu.1]⟩
      have h := second_count_remainder_bounds hs k
      rw [Real.norm_of_nonneg (mul_nonneg (hp k) h.1)]
      apply mul_le_mul_of_nonneg_left _ (hp k)
      have hk : 0 ≤ (k : ℝ) := Nat.cast_nonneg _
      nlinarith [h.2]
  rw [critical_variance_eq_double_remainder hp hnorm hmean hsecond, mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin (s := Ioc (0 : ℝ) 1) (a := 0)] with u hu
  exact (critical_defect_eq_remainder hp hnorm hmean hsecond hu).symm

open Asymptotics in
/-- Literal little-o form of the one-step critical expansion. -/
theorem critical_survival_pgf_expansion
    {p : ℕ → ℝ} (hp : ∀ k, 0 ≤ p k)
    (hnorm : HasSum p 1) (hmean : HasSum (fun k : ℕ => p k * (k : ℝ)) 1)
    (hsecond : Summable (fun k : ℕ => p k * (k : ℝ)^2)) :
    (fun u => survival_pgf p u - (u - (critical_variance p/2)*u^2))
      =o[𝓝[Ioc 0 1] 0] (fun u => u^2) := by
  apply (isLittleO_iff_tendsto' ?_).mpr
  · have hc : Tendsto (fun _ : ℝ => critical_variance p/2) (𝓝[Ioc 0 1] 0)
        (𝓝 (critical_variance p/2)) := tendsto_const_nhds
    have h := hc.sub (critical_defect_limit hp hnorm hmean hsecond)
    simp only [sub_self] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin (s := Ioc (0:ℝ) 1) (a := 0)] with u hu
    field_simp [hu.1.ne']
    ring
  · filter_upwards [self_mem_nhdsWithin (s := Ioc (0:ℝ) 1) (a := 0)] with u hu
    exact fun h => (pow_ne_zero _ hu.1.ne' h).elim

/-- A critical mean-one law gives strictly positive survival generating
values for every positive u≤1, and g(u)≤u. -/
theorem critical_survival_pgf_pos_le
    {p : ℕ → ℝ} (hp : ∀ k, 0 ≤ p k)
    (hnorm : HasSum p 1) (hmean : HasSum (fun k : ℕ => p k * (k : ℝ)) 1)
    (hsecond : Summable (fun k : ℕ => p k * (k : ℝ)^2))
    {u : ℝ} (hu : u ∈ Ioc 0 1) :
    0 < survival_pgf p u ∧ survival_pgf p u ≤ u := by
  have hs : 1-u ∈ Icc 0 1 := ⟨by linarith [hu.2], by linarith [hu.1]⟩
  have hsum := hnorm.sub (pgf_summable hp hnorm.summable hs).hasSum
  change HasSum (fun k => p k - p k*(1-u)^k) (survival_pgf p u) at hsum
  have hne : ∃ k : ℕ, k ≠ 0 ∧ 0 < p k := by
    by_contra! h
    have hzero : (fun k : ℕ => p k*(k : ℝ)) = 0 := by
      funext k
      by_cases hk : k = 0
      · simp [hk]
      have hz := le_antisymm (h k hk) (hp k)
      simp [hz]
    rw [hzero] at hmean
    have ht := hmean.tsum_eq
    simp at ht
  obtain ⟨k,hk,hpk⟩ := hne
  have hnon : ∀ j, 0 ≤ p j - p j*(1-u)^j := by
    intro j
    have h := mul_nonneg (hp j) (sub_nonneg.mpr (pow_le_one₀ (n := j) hs.1 hs.2))
    rw [mul_sub, mul_one] at h
    exact h
  have hterm : 0 < p k - p k*(1-u)^k := by
    have hpow : (1-u)^k < 1 := pow_lt_one₀ hs.1 (by linarith [hu.1]) hk
    have h := mul_lt_mul_of_pos_left hpow hpk
    linarith
  refine ⟨?_,?_⟩
  · rw [← hsum.tsum_eq]
    exact hterm.trans_le (hsum.summable.le_tsum k fun j _ => hnon j)
  · have h := critical_defect_eq_remainder hp hnorm hmean hsecond hu
    have hpos : 0 ≤ ∑' k, p k * second_count_remainder (1-u) k :=
      tsum_nonneg fun k => mul_nonneg (hp k) (second_count_remainder_bounds hs k).1
    have hh : 0 ≤ (u-survival_pgf p u)/u^2 := by rw [h]; exact hpos
    have hnum := mul_nonneg hh (pow_nonneg hu.1.le 2)
    rw [div_mul_cancel₀ _ (pow_ne_zero _ hu.1.ne')] at hnum
    linarith

/-- Pure sequence part: a positive sequence tending to zero whose normalized
one-step decrement tends to a positive a satisfies n u_n → 1/a.
This is the telescoping reciprocal/Cesàro argument, not an assumed limit. -/
theorem critical_reciprocal_sequence_limit
    (u : ℕ → ℝ) {a : ℝ} (ha : 0 < a) (hu : ∀ n, 0 < u n)
    (hlim : Tendsto u atTop (𝓝 0))
    (hdec : Tendsto (fun n => (u n-u (n+1))/(u n)^2) atTop (𝓝 a)) :
    Tendsto (fun n : ℕ => (n : ℝ) * u n) atTop (𝓝 a⁻¹) := by
  let r := fun n => (u n-u (n+1))/(u n)^2
  have hr : Tendsto r atTop (𝓝 a) := hdec
  have hratio : Tendsto (fun n => u (n+1) / u n) atTop (𝓝 1) := by
    have hc : Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 1) := tendsto_const_nhds
    have ht := hc.sub (hlim.mul hr)
    simp only [zero_mul, sub_zero] at ht
    refine ht.congr fun n => ?_
    unfold r
    field_simp [(hu n).ne']
    ring
  let d := fun n => (u (n+1))⁻¹ - (u n)⁻¹
  have hd : Tendsto d atTop (𝓝 a) := by
    have ht := hr.div hratio one_ne_zero
    simp only [div_one] at ht
    refine ht.congr fun n => ?_
    dsimp [r,d]
    field_simp [(hu n).ne', (hu (n+1)).ne']
  have htel : ∀ n, (∑ i ∈ Finset.range n, d i) = (u n)⁻¹ - (u 0)⁻¹ := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      dsimp [d]
      ring
  have hc := hd.cesaro
  simp_rw [htel] at hc
  have h0 : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * (u 0)⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).mul_const (u 0)⁻¹
  have hsum := hc.add h0
  simp only [add_zero] at hsum
  have hinv : Tendsto (fun n : ℕ => ((n : ℝ) * u n)⁻¹) atTop (𝓝 a) := by
    refine hsum.congr fun n => ?_
    rw [mul_sub, sub_add_cancel, mul_inv_rev]
    ring
  simpa using hinv.inv₀ ha.ne'

/-- The nonnegative extended second moment of the offspring law. -/
noncomputable def offspring_second_moment (ν : Measure ℕ) : ℝ≥0∞ :=
  ∑' k : ℕ, (k : ℝ≥0∞)^2 * ν {k}

theorem offspring_second_moment_eq_lintegral (ν : Measure ℕ) :
    offspring_second_moment ν = ∫⁻ k : ℕ, (k : ℝ≥0∞)^2 ∂ν := by
  rw [offspring_second_moment, lintegral_countable']

private theorem mean_one_real_hasSum (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (hmean : offspring_mean ν = 1) :
    HasSum (fun k : ℕ => ν.real {k} * (k : ℝ)) 1 := by
  have hfinite : offspring_mean ν ≠ ∞ := by rw [hmean]; simp
  have h := ENNReal.hasSum_toReal hfinite
  rw [← ENNReal.tsum_toReal_eq (f := fun k : ℕ => (k : ℝ≥0∞) * ν {k})
    (fun k => ENNReal.mul_ne_top (ENNReal.natCast_ne_top k) (measure_ne_top ν {k}))] at h
  change HasSum (fun k : ℕ => ((k : ℝ≥0∞) * ν {k}).toReal)
    (offspring_mean ν).toReal at h
  simpa [hmean, ENNReal.toReal_mul, Measure.real, mul_comm] using h

private theorem second_real_summable (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (hsecond : offspring_second_moment ν ≠ ∞) :
    Summable (fun k : ℕ => ν.real {k} * (k : ℝ)^2) := by
  have h := (ENNReal.hasSum_toReal hsecond).summable
  simpa [ENNReal.toReal_mul, ENNReal.toReal_pow, Measure.real, mul_comm] using h

/-- The critical variance series agrees with the usual probability variance
of the natural-number offspring count, not just an arbitrary coefficient. -/
theorem critical_variance_eq_variance (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (hmean : offspring_mean ν = 1) :
    critical_variance (fun k => ν.real {k}) = ProbabilityTheory.variance
      (fun k : ℕ => (k : ℝ)) ν := by
  have he : (∫ k : ℕ, (k : ℝ) ∂ν) = 1 := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun k => Nat.cast_nonneg k)
      (measurable_of_countable _).aestronglyMeasurable]
    simp only [ENNReal.ofReal_natCast, ← offspring_mean_eq_lintegral, hmean, ENNReal.toReal_one]
  rw [ProbabilityTheory.variance_eq_integral (measurable_of_countable _).aemeasurable, he]
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all ν fun k : ℕ => sq_nonneg ((k : ℝ)-1))
    (measurable_of_countable (fun k : ℕ => ((k : ℝ)-1)^2)).aestronglyMeasurable, lintegral_countable']
  rw [ENNReal.tsum_toReal_eq (fun k => ENNReal.mul_ne_top
    ENNReal.ofReal_ne_top (measure_ne_top ν {k}))]
  unfold critical_variance
  simp_rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg _), Measure.real]
  congr 1
  funext k
  ring

/-- Mathlib's positive real variance entails a genuinely finite second
moment (its real variance is zero for infinite variance). Thus in the
critical theorem no separate moment bound beyond positive finite variance
is needed. -/
theorem positive_count_variance_second_moment_finite
    (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (hvar : 0 < ProbabilityTheory.variance (fun k : ℕ => (k : ℝ)) ν) :
    offspring_second_moment ν ≠ ∞ := by
  have hm : AEStronglyMeasurable (fun k : ℕ => (k : ℝ)) ν :=
    (measurable_of_countable _).aestronglyMeasurable
  have hLp := memLp_two_of_variance_ne_zero hm hvar.ne'
  have hi := (memLp_two_iff_integrable_sq hm).mp hLp
  have hfin := hi.hasFiniteIntegral
  rw [hasFiniteIntegral_iff_enorm] at hfin
  rw [offspring_second_moment_eq_lintegral]
  apply ne_of_lt
  convert hfin using 1
  congr 1
  funext k
  rw [Real.enorm_of_nonneg (sq_nonneg (k : ℝ)), ENNReal.ofReal_pow (Nat.cast_nonneg _),
    ENNReal.ofReal_natCast]

open Asymptotics in
/-- One-step expansion and bounds for the actual critical offspring law,
with the coefficient stated as Mathlib's variance. -/
theorem critical_offspring_pgf_expansion
    (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (hmean : offspring_mean ν = 1)
    (hvar : 0 < ProbabilityTheory.variance (fun k : ℕ => (k : ℝ)) ν) :
    ((fun u => survival_pgf (fun k => ν.real {k}) u -
      (u - (ProbabilityTheory.variance (fun k : ℕ => (k : ℝ)) ν/2)*u^2))
      =o[𝓝[Ioc 0 1] 0] (fun u => u^2)) ∧
    ∀ u ∈ Ioc (0 : ℝ) 1, 0 < survival_pgf (fun k => ν.real {k}) u ∧
      survival_pgf (fun k => ν.real {k}) u ≤ u := by
  have hmR := mean_one_real_hasSum ν hmean
  have h2 := second_real_summable ν (positive_count_variance_second_moment_finite ν hvar)
  have h := critical_survival_pgf_expansion (p := fun k => ν.real {k})
    (fun _ => measureReal_nonneg) (offspring_mass_hasSum ν) hmR h2
  rw [critical_variance_eq_variance ν hmean] at h
  exact ⟨h,fun u hu => critical_survival_pgf_pos_le (p := fun k => ν.real {k})
    (fun _ => measureReal_nonneg) (offspring_mass_hasSum ν) hmR h2 hu⟩

private theorem not_deterministic_of_positive_variance
    (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (hpos : 0 < critical_variance (fun k => ν.real {k})) :
    ν.real {1} ≠ 1 := by
  intro h1
  have hz : ∀ k ≠ 1, ν.real {k} = 0 := by
    intro k hk
    have hs := (offspring_mass_hasSum ν).summable.sum_le_tsum
      ({k,1} : Finset ℕ) (fun _ _ => measureReal_nonneg)
    rw [Finset.sum_pair hk, (offspring_mass_hasSum ν).tsum_eq, h1] at hs
    exact le_antisymm (by linarith) measureReal_nonneg
  unfold critical_variance at hpos
  rw [tsum_eq_single 1] at hpos
  · norm_num at hpos
  · intro k hk
    change ν.real {k} * ((k : ℝ)-1)^2 = 0
    rw [hz k hk, zero_mul]

/-- The finite-generation survival probability in the abstract count-label space. -/
noncomputable def branching_survival_probability
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : Label → Ω → ℕ) (n : ℕ) : ℝ :=
  μ.real (branching_empty_event X n)ᶜ

section IndependentLabels

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
theorem branching_survival_probability_eq_positive
    (X : Label → Ω → ℕ) (n : ℕ) :
    branching_survival_probability μ X n =
      μ.real {ω | 0 < generation_size n (fun v => X v ω)} := by
  unfold branching_survival_probability branching_empty_event empty_generation
  congr 1
  ext ω
  simp only [mem_compl_iff, mem_preimage, mem_setOf_eq, Nat.pos_iff_ne_zero]

theorem branching_survival_probability_eq
    (X : Label → Ω → ℕ) (hm : ∀ v, Measurable (X v)) (n : ℕ) :
    branching_survival_probability μ X n = 1 - μ.real (branching_empty_event X n) := by
  rw [branching_survival_probability, measureReal_compl (measurableSet_branching_empty_event X hm n),
    probReal_univ]

theorem branching_survival_probability_succ
    (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (X : Label → Ω → ℕ) (hm : ∀ v, Measurable (X v))
    (hi : iIndepFun X μ) (hlaw : ∀ v, μ.map (X v) = ν) (n : ℕ) :
    branching_survival_probability μ X (n+1) =
      survival_pgf (fun k => ν.real {k}) (branching_survival_probability μ X n) := by
  rw [branching_survival_probability_eq μ X hm (n+1),
    branching_extinction_probability_succ μ ν X hm hi hlaw n,
    branching_survival_probability_eq μ X hm n,survival_pgf]
  congr 2
  ring

/-- The critical count law has g(u)>0 for all u>0 in the unit interval, and
the actual finite-generation survival probabilities decrease to zero.
The mean and second moment conditions are on the offspring distribution,
not imposed on the generation sizes. -/
theorem branching_critical_survival_controls
    (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (X : Label → Ω → ℕ) (hm : ∀ v, Measurable (X v))
    (hi : iIndepFun X μ) (hlaw : ∀ v, μ.map (X v) = ν)
    (hmean : offspring_mean ν = 1)
    (hsecond : offspring_second_moment ν ≠ ∞)
    (hvar : 0 < ProbabilityTheory.variance (fun k : ℕ => (k : ℝ)) ν) :
    (∀ n, branching_survival_probability μ X n ∈ Ioc 0 1) ∧
    Antitone (branching_survival_probability μ X) ∧
    Tendsto (branching_survival_probability μ X) atTop (𝓝 0) := by
  have hmR := mean_one_real_hasSum ν hmean
  have h2R := second_real_summable ν hsecond
  have hg : ∀ {u : ℝ}, u ∈ Ioc 0 1 →
      0 < survival_pgf (fun k => ν.real {k}) u ∧
      survival_pgf (fun k => ν.real {k}) u ≤ u :=
    fun {_} hu => critical_survival_pgf_pos_le (p := fun k => ν.real {k})
      (fun _ => measureReal_nonneg) (offspring_mass_hasSum ν) hmR h2R hu
  have hp : ∀ n, branching_survival_probability μ X n ∈ Ioc 0 1 := by
    intro n
    induction n with
    | zero =>
      rw [branching_survival_probability, branching_empty_event_zero]
      simp [probReal_univ]
    | succ n ih =>
      rw [branching_survival_probability_succ μ ν X hm hi hlaw]
      exact ⟨(hg ih).1, (hg ih).2.trans ih.2⟩
  refine ⟨hp, ?_, ?_⟩
  · apply antitone_nat_of_succ_le
    intro n
    rw [branching_survival_probability_succ μ ν X hm hi hlaw]
    exact (hg (hp n)).2
  · have hvar' : 0 < critical_variance (fun k => ν.real {k}) := by
      rwa [critical_variance_eq_variance ν hmean]
    have hq := (branching_mean_extinction_criterion μ ν X hm hi hlaw
      (not_deterministic_of_positive_variance ν hvar')).mpr (by rw [hmean])
    have ht : Tendsto (fun n => μ.real (branching_empty_event X n)) atTop (𝓝 1) := by
      rw [← hq]
      exact (ENNReal.tendsto_toReal (measure_ne_top μ (⋃ n, branching_empty_event X n))).comp
        (tendsto_measure_iUnion_atTop (branching_empty_event_mono X))
    have hc : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
    have hl := hc.sub ht
    simp only [sub_self] at hl
    exact hl.congr (fun n => (branching_survival_probability_eq μ X hm n).symm)

/-- Actual critical Galton–Watson survival asymptotic with finite positive
offspring variance: n P(Z_n>0) → 2/σ². The IID labeled family, extinction
criterion, PGF expansion and convergent reciprocal differences are all
proved, not posited as generation-level assumptions. -/
theorem branching_critical_survival_limit
    (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (X : Label → Ω → ℕ) (hm : ∀ v, Measurable (X v))
    (hi : iIndepFun X μ) (hlaw : ∀ v, μ.map (X v) = ν)
    (hmean : offspring_mean ν = 1)
    (hvar : 0 < ProbabilityTheory.variance (fun k : ℕ => (k : ℝ)) ν) :
    Tendsto (fun n : ℕ => (n : ℝ) * branching_survival_probability μ X n) atTop
      (𝓝 (2 / ProbabilityTheory.variance (fun k : ℕ => (k : ℝ)) ν)) := by
  have hsecond := positive_count_variance_second_moment_finite ν hvar
  obtain ⟨hu,_,hulim⟩ := branching_critical_survival_controls μ ν X hm hi hlaw hmean hsecond hvar
  let u := branching_survival_probability μ X
  let a := ProbabilityTheory.variance (fun k : ℕ => (k : ℝ)) ν / 2
  have hwithin : Tendsto u atTop (𝓝[Ioc 0 1] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hulim, Eventually.of_forall hu⟩
  have hd := (critical_defect_limit (p := fun k => ν.real {k}) (fun _ => measureReal_nonneg)
    (offspring_mass_hasSum ν) (mean_one_real_hasSum ν hmean) (second_real_summable ν hsecond)).comp hwithin
  rw [critical_variance_eq_variance ν hmean] at hd
  have hdec : Tendsto (fun n => (u n-u (n+1))/(u n)^2) atTop (𝓝 a) := by
    refine hd.congr fun n => ?_
    dsimp only [Function.comp_apply]
    exact congrArg (fun x => (u n-x)/(u n)^2)
      (branching_survival_probability_succ μ ν X hm hi hlaw n).symm
  have h := critical_reciprocal_sequence_limit u (div_pos hvar (by norm_num))
    (fun n => (hu n).1) hulim hdec
  change Tendsto _ _ (𝓝 (2 / ProbabilityTheory.variance (fun k : ℕ => (k : ℝ)) ν))
  convert h using 1
  simp [inv_div]

/-- Exact critical binary example: the finite probabilities, quadratic
recursion, variance and the survival and ratio limits in example 3.3. -/
theorem branching_critical_zero_or_two_example
    (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (X : Label → Ω → ℕ) (hm : ∀ v, Measurable (X v))
    (hi : iIndepFun X μ) (hlaw : ∀ v, μ.map (X v) = ν)
    (hmass : ∀ k, ν.real {k} = zero_or_count_mass (1/2) 2 k) :
    let u := branching_survival_probability μ X
    (∀ s, pgf (fun k => ν.real {k}) s = (1+s^2)/2) ∧
    ProbabilityTheory.variance (fun k : ℕ => (k : ℝ)) ν = 1 ∧
    (∀ n, u (n+1) = u n-(u n)^2/2) ∧
    u 1 = 1/2 ∧ u 2 = 3/8 ∧ u 3 = 39/128 ∧
    Tendsto (fun n : ℕ => (n : ℝ)*u n) atTop (𝓝 2) ∧
    Tendsto (fun n => u (n+1)/u n) atTop (𝓝 1) := by
  dsimp only
  let u := branching_survival_probability μ X
  have hmassE : ∀ k, ν {k} = ENNReal.ofReal (zero_or_count_mass (1/2) 2 k) := by
    intro k
    rw [← hmass k]
    exact (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
  have hmean : offspring_mean ν = 1 := by
    rw [offspring_mean, tsum_eq_single 2]
    · rw [hmassE]; norm_num [zero_or_count_mass, ENNReal.ofReal_div_of_pos,div_eq_mul_inv]
      exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)
    · intro k hk
      rw [hmassE]
      by_cases h0 : k = 0
      · subst k; simp
      · simp [zero_or_count_mass,hk,h0]
  have hsecond : offspring_second_moment ν ≠ ∞ := by
    rw [offspring_second_moment, tsum_eq_single 2]
    · rw [hmassE]
      exact ENNReal.mul_ne_top (ENNReal.pow_ne_top (ENNReal.natCast_ne_top _)) ENNReal.ofReal_ne_top
    · intro k hk
      rw [hmassE]
      by_cases h0 : k = 0
      · subst k; norm_num
      · simp [zero_or_count_mass,hk,h0]
  have hvar : ProbabilityTheory.variance (fun k : ℕ => (k : ℝ)) ν = 1 := by
    rw [← critical_variance_eq_variance ν hmean, critical_variance]
    simp_rw [hmass]
    rw [tsum_eq_sum (s := ({0,2} : Finset ℕ)) (fun k hk => by
      have h0 : k ≠ 0 := fun h => hk (by simp [h])
      have h2 : k ≠ 2 := fun h => hk (by simp [h])
      simp [zero_or_count_mass,h0,h2])]
    norm_num [zero_or_count_mass]
  have hf : ∀ s, pgf (fun k => ν.real {k}) s = (1+s^2)/2 := by
    intro s
    rw [show (fun k => ν.real {k}) = zero_or_count_mass (1/2) 2 from funext hmass,
      pgf_zero_or_count_mass (hm := by decide)]
    ring
  have hrec : ∀ n, u (n+1) = u n - (u n)^2/2 := by
    intro n
    rw [show u (n+1) = survival_pgf (fun k => ν.real {k}) (u n)
      from branching_survival_probability_succ μ ν X hm hi hlaw n,
      survival_pgf,hf]
    ring
  have h0 : u 0 = 1 := by
    simp [u, branching_survival_probability,branching_empty_event_zero,probReal_univ]
  have h1 : u 1 = 1/2 := by
    change u (0+1)=1/2
    rw [hrec,h0]
    norm_num
  have h2 : u 2 = 3/8 := by
    change u (1+1)=3/8
    rw [hrec,h1]
    norm_num
  have h3 : u 3 = 39/128 := by
    change u (2+1)=39/128
    rw [hrec,h2]
    norm_num
  refine ⟨hf,hvar,hrec,h1,h2,h3,?_,?_⟩
  · have h := branching_critical_survival_limit μ ν X hm hi hlaw hmean
      (by rw [hvar]; norm_num)
    simpa [hvar] using h
  · obtain ⟨hp,_,hl⟩ := branching_critical_survival_controls μ ν X hm hi hlaw
      hmean hsecond (by rw [hvar]; norm_num)
    change Tendsto u atTop (𝓝 0) at hl
    have hc : Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 1) := tendsto_const_nhds
    have h := hc.sub (hl.div_const 2)
    simp only [zero_div,sub_zero] at h
    refine h.congr fun n => ?_
    change 1-u n/2 = u (n+1)/u n
    rw [hrec]
    have hne : u n ≠ 0 := (hp n).1.ne'
    field_simp [hne]

end IndependentLabels
end MathLibrary.Probability.BranchingProcesses
