import MathLibrary.SpecialFunctions.QBinomial
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Tactic

namespace MathLibrary.SpecialFunctions
open Filter Finset
open scoped BigOperators Topology

/-- The coefficient of the general infinite q-binomial series. -/
noncomputable def infiniteQBinomialCoefficient (q : ℝ) (a : ℂ) (n : ℕ) : ℂ :=
  q_pochhammer a (q:ℂ) n / q_factorial (q:ℂ) n

private theorem qpow_lt_one {q : ℝ} (hq : 0 < q) (hq1 : q < 1) (n : ℕ) :
    q^(n+1) < 1 := pow_lt_one₀ hq.le hq1 (by omega)

private theorem factorial_ne {q : ℝ} (hq : 0 < q) (hq1 : q < 1) (n : ℕ) :
    q_factorial (q : ℂ) n ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro j _
  have hreal : (1 - q^(j+1) : ℝ) ≠ 0 := sub_ne_zero.mpr (ne_of_gt (qpow_lt_one hq hq1 j))
  exact_mod_cast hreal

private theorem coefficient_zero (q : ℝ) (a : ℂ) :
    infiniteQBinomialCoefficient q a 0 = 1 := by
  simp [infiniteQBinomialCoefficient, q_pochhammer, q_factorial]

private theorem coefficient_succ {q : ℝ} (hq : 0 < q) (hq1 : q < 1) (a : ℂ) (n : ℕ) :
    infiniteQBinomialCoefficient q a (n+1) =
      ((1-a*(q:ℂ)^n)/(1-(q:ℂ)^(n+1))) * infiniteQBinomialCoefficient q a n := by
  have hfac := factorial_ne hq hq1 n
  have hreal : (1 - q^(n+1) : ℝ) ≠ 0 := sub_ne_zero.mpr (ne_of_gt (qpow_lt_one hq hq1 n))
  have hsub : (1 - (q : ℂ)^(n+1)) ≠ 0 := by exact_mod_cast hreal
  unfold infiniteQBinomialCoefficient
  rw [show q_pochhammer a (q:ℂ) (n+1) = q_pochhammer a (q:ℂ) n * (1-a*(q:ℂ)^n) by
    simp only [q_pochhammer, prod_range_succ],
    show q_factorial (q:ℂ) (n+1) = q_factorial (q:ℂ) n * (1-(q:ℂ)^(n+1)) by
      simp only [q_factorial, prod_range_succ]]
  field_simp

private theorem coefficient_ratio {q : ℝ} (hq : 0 < q) (hq1 : q < 1) (a : ℂ) (n : ℕ) :
    ‖infiniteQBinomialCoefficient q a (n+1)‖ =
      (‖1-a*(q:ℂ)^n‖/(1-q^(n+1))) * ‖infiniteQBinomialCoefficient q a n‖ := by
  have hnorm : ‖1-(q:ℂ)^(n+1)‖ = 1-q^(n+1) := by
    rw [show (1-(q:ℂ)^(n+1)) = ((1-q^(n+1):ℝ):ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (sub_pos.mpr (qpow_lt_one hq hq1 n))]
  rw [coefficient_succ hq hq1, norm_mul, norm_div, hnorm]

private theorem summable_majorant {q R : ℝ} (hq : 0 < q) (hq1 : q < 1) (a : ℂ)
    (hR : 0 ≤ R) (hR1 : R < 1) :
    Summable (fun n : ℕ => ‖infiniteQBinomialCoefficient q a n‖ * R^n) := by
  let r : ℝ := (1+R)/2
  apply summable_of_ratio_norm_eventually_le (r := r) (by dsimp [r]; linarith)
  have hqnorm : ‖(q:ℂ)‖ < 1 := by simpa [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hq] using hq1
  have hclim : Tendsto (fun n : ℕ => (q:ℂ)^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_norm_lt_one hqnorm
  have hnlim : Tendsto (fun n : ℕ => ‖1-a*(q:ℂ)^n‖) atTop (𝓝 1) := by
    have hn : Tendsto (fun n : ℕ => (1:ℂ)-a*(q:ℂ)^n) atTop (𝓝 1) := by
      simpa only [mul_zero, sub_zero] using (tendsto_const_nhds (x := (1:ℂ))).sub (hclim.const_mul a)
    simpa only [norm_one] using hn.norm
  have hlim : Tendsto (fun n : ℕ => q^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hq.le hq1
  have hshift : Tendsto (fun n : ℕ => q^(n+1)) atTop (𝓝 0) := by
    simpa only [pow_succ, zero_mul] using hlim.mul_const q
  have hd : Tendsto (fun n : ℕ => 1-q^(n+1)) atTop (𝓝 1) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x:= (1:ℝ))).sub hshift
  have hratio : Tendsto (fun n : ℕ => ‖1-a*(q:ℂ)^n‖/(1-q^(n+1))*R) atTop (𝓝 R) := by
    simpa only [one_div_one, one_mul] using (hnlim.div hd (by norm_num)).mul_const R
  have hRr : R < r := by dsimp [r]; linarith
  filter_upwards [hratio.eventually_lt_const hRr] with n hn
  simp only [Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (norm_nonneg _) (pow_nonneg hR _))]
  rw [coefficient_ratio hq hq1, pow_succ R]
  calc
    _ = (‖1-a*(q:ℂ)^n‖/(1-q^(n+1))*R) * (‖infiniteQBinomialCoefficient q a n‖*R^n) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hn.le (mul_nonneg (norm_nonneg _) (pow_nonneg hR _))

/-- Math Workspace anchor: h-87fe3805e5cfd7bd. Absolute uniform majorant on every closed subdisk. -/
theorem infinite_q_binomial_uniform_absolute {q R : ℝ} (hq : 0 < q) (hq1 : q < 1) (a : ℂ)
    (hR : 0 ≤ R) (hR1 : R < 1) :
    ∃ M : ℕ → ℝ, Summable M ∧ (∀ n, 0 ≤ M n) ∧
      ∀ n (z : ℂ), ‖z‖ ≤ R → ‖infiniteQBinomialCoefficient q a n * z^n‖ ≤ M n := by
  refine ⟨fun n => ‖infiniteQBinomialCoefficient q a n‖*R^n, summable_majorant hq hq1 a hR hR1,
    fun n => mul_nonneg (norm_nonneg _) (pow_nonneg hR _), ?_⟩
  intro n z hz
  rw [norm_mul, norm_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hz _) (norm_nonneg _)

private theorem terms_summable {q : ℝ} (hq : 0 < q) (hq1 : q < 1) (a z : ℂ) (hz : ‖z‖ < 1) :
    Summable (fun n => infiniteQBinomialCoefficient q a n * z^n) := by
  obtain ⟨M, hM, _, hb⟩ := infinite_q_binomial_uniform_absolute hq hq1 a (norm_nonneg z) hz
  exact hM.of_norm_bounded (fun n => hb n z le_rfl)

/-- The general q-binomial series, used inside its proved domain of summation. -/
noncomputable def infiniteQBinomialSeries (q : ℝ) (a z : ℂ) : ℂ :=
  ∑' n : ℕ, infiniteQBinomialCoefficient q a n * z^n

private theorem series_zero (q : ℝ) (a : ℂ) : infiniteQBinomialSeries q a 0 = 1 := by
  unfold infiniteQBinomialSeries
  rw [tsum_eq_single 0 (fun n hn => by simp [zero_pow hn]), pow_zero, mul_one, coefficient_zero]

private theorem series_continuousAt_zero {q : ℝ} (hq : 0 < q) (hq1 : q < 1) (a : ℂ) :
    ContinuousAt (infiniteQBinomialSeries q a) 0 := by
  obtain ⟨M,hM,_,hb⟩ := infinite_q_binomial_uniform_absolute hq hq1 a
    (show (0:ℝ) ≤ 1/2 by norm_num) (show (1/2:ℝ) < 1 by norm_num)
  have hUniform : TendstoUniformlyOn
      (fun s : Finset ℕ => fun z : ℂ => ∑ n ∈ s, infiniteQBinomialCoefficient q a n * z^n)
      (infiniteQBinomialSeries q a) atTop (Metric.closedBall 0 (1/2)) :=
    tendstoUniformlyOn_tsum hM (fun n z hz => hb n z (by simpa [Metric.mem_closedBall, dist_zero_right] using hz))
  have hcont : ContinuousOn (infiniteQBinomialSeries q a) (Metric.closedBall 0 (1/2)) := by
    apply hUniform.continuousOn
    apply Filter.Eventually.frequently
    exact Filter.Eventually.of_forall (fun s => by fun_prop)
  exact hcont.continuousAt (Metric.closedBall_mem_nhds 0 (by norm_num))

private theorem coefficient_step {q : ℝ} (hq : 0 < q) (hq1 : q < 1) (a : ℂ) (n : ℕ) :
    infiniteQBinomialCoefficient q a (n+1) - infiniteQBinomialCoefficient q a n =
      (q : ℂ)^(n+1) * infiniteQBinomialCoefficient q a (n+1) -
        a*(q : ℂ)^n * infiniteQBinomialCoefficient q a n := by
  have hreal : (1 - q^(n+1) : ℝ) ≠ 0 := sub_ne_zero.mpr (ne_of_gt (qpow_lt_one hq hq1 n))
  have hsub : (1 - (q : ℂ)^(n+1)) ≠ 0 := by exact_mod_cast hreal
  have hh := coefficient_succ hq hq1 a n
  rw [hh]
  field_simp
  ring

private theorem qmul_disk {q : ℝ} (hq : 0 < q) (hq1 : q < 1) {z : ℂ} (hz : ‖z‖ < 1) (n : ℕ) :
    ‖(q:ℂ)^n*z‖ < 1 := by
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hq]
  have hp : q^n ≤ 1 := pow_le_one₀ hq.le hq1.le
  exact (mul_le_of_le_one_left (norm_nonneg z) hp).trans_lt hz

/-- The q-dilation equation in the open unit disk. -/
theorem infinite_q_binomial_shift {q : ℝ} (hq : 0 < q) (hq1 : q < 1) (a z : ℂ) (hz : ‖z‖ < 1) :
    (1-z)*infiniteQBinomialSeries q a z = (1-a*z)*infiniteQBinomialSeries q a ((q:ℂ)*z) := by
  let f : ℕ → ℂ := fun n => infiniteQBinomialCoefficient q a n * z^n
  let g : ℕ → ℂ := fun n => infiniteQBinomialCoefficient q a n * ((q : ℂ)*z)^n
  have hf : Summable f := terms_summable hq hq1 a z hz
  have hg : Summable g := terms_summable hq hq1 a ((q : ℂ)*z)
    (by simpa only [pow_one] using qmul_disk hq hq1 hz 1)
  have hfs : Summable (fun n => f (n+1)) := (summable_nat_add_iff 1).2 hf
  have hgs : Summable (fun n => g (n+1)) := (summable_nat_add_iff 1).2 hg
  have hzf : Summable (fun n => z*f n) := hf.mul_left z
  have hzg : Summable (fun n => (a*z)*g n) := hg.mul_left (a*z)
  have hterm (n : ℕ) : f (n+1)-z*f n = g (n+1)-(a*z)*g n := by
    dsimp [f,g]
    simp only [mul_pow]
    calc
      _ = (infiniteQBinomialCoefficient q a (n+1)-infiniteQBinomialCoefficient q a n) * z^(n+1) := by
        rw [pow_succ z]; ring
      _ = ((q : ℂ)^(n+1)*infiniteQBinomialCoefficient q a (n+1) -
            a*(q:ℂ)^n*infiniteQBinomialCoefficient q a n)*z^(n+1) := by
        rw [coefficient_step hq hq1]
      _ = _ := by rw [pow_succ z]; ring
  have hsum : (∑' n, (f (n+1) - z*f n)) = (∑' n, (g (n+1) - (a*z)*g n)) := tsum_congr hterm
  rw [hfs.tsum_sub hzf, hgs.tsum_sub hzg, hf.tsum_mul_left z, hg.tsum_mul_left (a*z)] at hsum
  have hf0 : f 0 = 1 := by simp [f, coefficient_zero]
  have hg0 : g 0 = 1 := by simp [g, coefficient_zero]
  change (1-z)*(∑' n, f n) = (1-a*z)*(∑' n, g n)
  rw [hf.tsum_eq_zero_add, hg.tsum_eq_zero_add, hf0, hg0]
  rw [hf.tsum_eq_zero_add, hg.tsum_eq_zero_add, hf0, hg0] at hsum
  linear_combination hsum

private theorem step_product {q : ℝ} (hq : 0 < q) (hq1 : q < 1)
    (a z : ℂ) (hz : ‖z‖ < 1) (n : ℕ) :
    q_pochhammer z (q:ℂ) n * infiniteQBinomialSeries q a z =
      q_pochhammer (a*z) (q:ℂ) n * infiniteQBinomialSeries q a ((q:ℂ)^n*z) := by
  induction n with
  | zero => simp [q_pochhammer]
  | succ n ih =>
    simp only [q_pochhammer, prod_range_succ]
    have hnext := infinite_q_binomial_shift hq hq1 a ((q:ℂ)^n*z) (qmul_disk hq hq1 hz n)
    change (q_pochhammer z (q:ℂ) n * (1-z*(q:ℂ)^n)) * infiniteQBinomialSeries q a z =
      (q_pochhammer (a*z) (q:ℂ) n * (1-a*z*(q:ℂ)^n)) *
      infiniteQBinomialSeries q a ((q:ℂ)^(n+1)*z)
    calc
      _ = (1-(q:ℂ)^n*z)*(q_pochhammer z (q:ℂ) n * infiniteQBinomialSeries q a z) := by ring
      _ = q_pochhammer (a*z) (q:ℂ) n * ((1-(q:ℂ)^n*z)*infiniteQBinomialSeries q a ((q:ℂ)^n*z)) := by rw [ih]; ring
      _ = _ := by
        rw [hnext, show (q:ℂ)^(n+1)*z = (q:ℂ)*((q:ℂ)^n*z) by rw [pow_succ]; ring]
        ring

private theorem q_geom_absolute {q : ℝ} (hq : 0 < q) (hq1 : q < 1) (z : ℂ) :
    Summable (fun n : ℕ => ‖-z*(q:ℂ)^n‖) := by
  have hqnorm : ‖(q:ℂ)‖ < 1 := by simpa [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hq] using hq1
  have hgeom : Summable (fun n : ℕ => ‖(q:ℂ)‖^n) := summable_geometric_of_lt_one (norm_nonneg _) hqnorm
  simpa only [norm_mul, norm_neg, norm_pow] using hgeom.mul_left ‖z‖

/-- Math Workspace anchor: h-f275707dbca6f1b0. The q-Pochhammer product actually converges for every complex parameter. -/
theorem infinite_q_pochhammer_multipliable {q : ℝ} (hq : 0 < q) (hq1 : q < 1) (z : ℂ) :
    Multipliable (fun n : ℕ => 1-z*(q:ℂ)^n) := by
  simpa only [sub_eq_add_neg, neg_mul] using multipliable_one_add_of_summable (q_geom_absolute hq hq1 z)

/-- Math Workspace anchor: h-f275707dbca6f1b0. The denominator product is nonzero throughout the open unit disk. -/
theorem infinite_q_pochhammer_nonzero {q : ℝ} (hq : 0 < q) (hq1 : q < 1) (z : ℂ) (hz : ‖z‖ < 1) :
    (∏' n : ℕ, (1-z*(q:ℂ)^n)) ≠ 0 := by
  have hn : ∀ n : ℕ, (1:ℂ)+(-z*(q:ℂ)^n) ≠ 0 := by
    intro n
    rw [neg_mul, ← sub_eq_add_neg]
    apply sub_ne_zero.mpr
    intro he
    have h := qmul_disk hq hq1 hz n
    rw [mul_comm, ← he, norm_one] at h
    exact lt_irrefl _ h
  simpa only [sub_eq_add_neg, neg_mul] using tprod_one_add_ne_zero_of_summable hn (q_geom_absolute hq hq1 z)

/-- Math Workspace anchor: h-f275707dbca6f1b0. The actual product quotient equals the general convergent series. -/
theorem infinite_q_binomial_product {q : ℝ} (hq : 0 < q) (hq1 : q < 1) (a z : ℂ) (hz : ‖z‖ < 1) :
    (∏' j : ℕ, (1-a*z*(q:ℂ)^j)) / (∏' j : ℕ, (1-z*(q:ℂ)^j)) =
      ∑' n : ℕ, ((∏ j ∈ range n, (1-a*(q:ℂ)^j)) /
        (∏ j ∈ range n, (1-(q:ℂ)^(j+1)))) * z^n := by
  let P : ℂ := ∏' j : ℕ, (1-z*(q:ℂ)^j)
  let Q : ℂ := ∏' j : ℕ, (1-a*z*(q:ℂ)^j)
  have hp : Tendsto (fun n => q_pochhammer z (q:ℂ) n) atTop (𝓝 P) :=
    (infinite_q_pochhammer_multipliable hq hq1 z).hasProd.tendsto_prod_nat
  have hQ : Tendsto (fun n => q_pochhammer (a*z) (q:ℂ) n) atTop (𝓝 Q) :=
    (infinite_q_pochhammer_multipliable hq hq1 (a*z)).hasProd.tendsto_prod_nat
  have hqnorm : ‖(q:ℂ)‖ < 1 := by simpa [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hq] using hq1
  have hzlim : Tendsto (fun n : ℕ => (q:ℂ)^n*z) atTop (𝓝 0) := by
    simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hqnorm).mul_const z
  have hS : Tendsto (fun n : ℕ => infiniteQBinomialSeries q a ((q:ℂ)^n*z)) atTop (𝓝 1) := by
    simpa only [series_zero] using (series_continuousAt_zero hq hq1 a).tendsto.comp hzlim
  have hlim₁ := hp.mul_const (infiniteQBinomialSeries q a z)
  have hlim₂ := hQ.mul hS
  rw [mul_one] at hlim₂
  have hEq : P * infiniteQBinomialSeries q a z = Q :=
    tendsto_nhds_unique hlim₁ (by simpa only [← step_product hq hq1 a z hz] using hlim₂)
  have hP : P ≠ 0 := infinite_q_pochhammer_nonzero hq hq1 z hz
  change Q/P = infiniteQBinomialSeries q a z
  apply (div_eq_iff hP).2
  rw [mul_comm, hEq]

/-- Math Workspace anchor: h-87fe3805e5cfd7bd. Uniform convergence of absolute sums on each strictly smaller closed disk. -/
theorem infinite_q_binomial_uniform_norm {q R : ℝ} (hq : 0 < q) (hq1 : q < 1) (a : ℂ)
    (hR : 0 ≤ R) (hR1 : R < 1) :
    TendstoUniformlyOn
      (fun s : Finset ℕ => fun z : ℂ => ∑ n ∈ s, ‖infiniteQBinomialCoefficient q a n * z^n‖)
      (fun z : ℂ => ∑' n : ℕ, ‖infiniteQBinomialCoefficient q a n * z^n‖) atTop
      {z : ℂ | ‖z‖ ≤ R} := by
  obtain ⟨M, hM, _, hb⟩ := infinite_q_binomial_uniform_absolute hq hq1 a hR hR1
  exact tendstoUniformlyOn_tsum hM (fun n z hz => by simpa only [norm_norm] using hb n z hz)

/-- Math Workspace anchor: h-87fe3805e5cfd7bd. Absolute summability at every interior point. -/
theorem infinite_q_binomial_summable_norm {q : ℝ} (hq : 0 < q) (hq1 : q < 1) (a z : ℂ)
    (hz : ‖z‖ < 1) : Summable (fun n : ℕ => ‖infiniteQBinomialCoefficient q a n * z^n‖) := by
  obtain ⟨M, hM, _, hb⟩ := infinite_q_binomial_uniform_absolute hq hq1 a (norm_nonneg z) hz
  exact hM.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => hb n z le_rfl)

/-- Math Workspace anchor: h-373dac5a9a1f8c61. Euler's first q-series in the open unit disk. -/
theorem euler_first_q_series {q : ℝ} (hq : 0 < q) (hq1 : q < 1) (z : ℂ) (hz : ‖z‖ < 1) :
    1/(∏' j : ℕ, (1-z*(q:ℂ)^j)) =
      ∑' n : ℕ, z^n / (∏ j ∈ range n, (1-(q:ℂ)^(j+1))) := by
  have he := infinite_q_binomial_product hq hq1 0 z hz
  simpa only [zero_mul, sub_zero, prod_const_one, tprod_one, one_div, inv_mul_eq_div] using he

end MathLibrary.SpecialFunctions
