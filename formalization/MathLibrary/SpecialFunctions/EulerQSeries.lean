import MathLibrary.SpecialFunctions.QBinomial
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Tactic

namespace MathLibrary.SpecialFunctions
open Filter Finset
open scoped BigOperators Topology

/-- Euler's second q-series coefficient. The q-factorial definition is shared
with the finite q-binomial theorem. -/
noncomputable def eulerQCoefficient (q : ℝ) (n : ℕ) : ℂ :=
  (-1 : ℂ)^n * (q : ℂ)^(n*(n-1)/2) / q_factorial (q : ℂ) n

private theorem qpow_lt_one {q : ℝ} (hq : 0 < q) (hq1 : q < 1) (n : ℕ) :
    q^(n+1) < 1 := pow_lt_one₀ hq.le hq1 (by omega)

private theorem factorial_ne {q : ℝ} (hq : 0 < q) (hq1 : q < 1) (n : ℕ) :
    q_factorial (q : ℂ) n ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro j _
  have hreal : (1 - q^(j+1) : ℝ) ≠ 0 := sub_ne_zero.mpr (ne_of_gt (qpow_lt_one hq hq1 j))
  exact_mod_cast hreal

private theorem triangle_succ (n : ℕ) :
    (n+1)*((n+1)-1)/2 = n*(n-1)/2 + n := by
  rw [← Finset.sum_range_id, Finset.sum_range_succ, Finset.sum_range_id]

private theorem coefficient_zero (q : ℝ) : eulerQCoefficient q 0 = 1 := by
  simp [eulerQCoefficient, q_factorial]

private theorem coefficient_succ {q : ℝ} (hq : 0 < q) (hq1 : q < 1) (n : ℕ) :
    eulerQCoefficient q (n+1) =
      (- (q : ℂ)^n / (1-(q : ℂ)^(n+1))) * eulerQCoefficient q n := by
  have hfac := factorial_ne hq hq1 n
  have hreal : (1 - q^(n+1) : ℝ) ≠ 0 := sub_ne_zero.mpr (ne_of_gt (qpow_lt_one hq hq1 n))
  have hsub : (1 - (q : ℂ)^(n+1)) ≠ 0 := by exact_mod_cast hreal
  unfold eulerQCoefficient
  rw [triangle_succ, pow_add, pow_succ (-1 : ℂ), show q_factorial (q : ℂ) (n+1) =
    q_factorial (q : ℂ) n * (1-(q : ℂ)^(n+1)) by simp only [q_factorial, prod_range_succ]]
  field_simp
  ring

private theorem coefficient_ratio {q : ℝ} (hq : 0 < q) (hq1 : q < 1) (n : ℕ) :
    ‖eulerQCoefficient q (n+1)‖ =
      (q^n / (1-q^(n+1))) * ‖eulerQCoefficient q n‖ := by
  rw [coefficient_succ hq hq1, norm_mul, norm_div, norm_neg, norm_pow, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hq, ← Complex.ofReal_pow, ← Complex.ofReal_one,
    ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (sub_pos.mpr (qpow_lt_one hq hq1 n))]

private theorem summable_majorant {q R : ℝ} (hq : 0 < q) (hq1 : q < 1) (hR : 0 ≤ R) :
    Summable (fun n : ℕ => ‖eulerQCoefficient q n‖ * R^n) := by
  apply summable_of_ratio_norm_eventually_le (r := (1/2 : ℝ)) (by norm_num)
  have hlim : Tendsto (fun n : ℕ => q^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hq.le hq1
  have hshift : Tendsto (fun n : ℕ => q^(n+1)) atTop (𝓝 0) := by
    simpa only [pow_succ, zero_mul] using hlim.mul_const q
  have hratio : Tendsto (fun n : ℕ => q^n/(1-q^(n+1))*R) atTop (𝓝 0) := by
    have hd : Tendsto (fun n : ℕ => 1-q^(n+1)) atTop (𝓝 1) := by
      simpa only [sub_zero] using (tendsto_const_nhds (x:= (1:ℝ))).sub hshift
    simpa only [zero_div, zero_mul] using (hlim.div hd (by norm_num)).mul_const R
  filter_upwards [hratio.eventually_lt_const (show (0:ℝ) < 1/2 by norm_num)] with n hn
  simp only [Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (norm_nonneg _) (pow_nonneg hR _))]
  rw [coefficient_ratio hq hq1, pow_succ R]
  calc
    _ = (q^n/(1-q^(n+1))*R) * (‖eulerQCoefficient q n‖ * R^n) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hn.le (mul_nonneg (norm_nonneg _) (pow_nonneg hR _))

/-- Math Workspace anchor: h-986d90f580aec0d8. A summable majorant on any closed disk. -/
theorem euler_q_series_uniform_absolute {q R : ℝ} (hq : 0 < q) (hq1 : q < 1) (hR : 0 ≤ R) :
    ∃ M : ℕ → ℝ, Summable M ∧ (∀ n, 0 ≤ M n) ∧
      ∀ n (z : ℂ), ‖z‖ ≤ R → ‖eulerQCoefficient q n * z^n‖ ≤ M n := by
  refine ⟨fun n => ‖eulerQCoefficient q n‖*R^n, summable_majorant hq hq1 hR,
    fun n => mul_nonneg (norm_nonneg _) (pow_nonneg hR _), ?_⟩
  intro n z hz
  rw [norm_mul, norm_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hz _) (norm_nonneg _)

private theorem terms_summable {q : ℝ} (hq : 0 < q) (hq1 : q < 1) (z : ℂ) :
    Summable (fun n => eulerQCoefficient q n * z^n) := by
  obtain ⟨M, hM, _, hb⟩ := euler_q_series_uniform_absolute hq hq1 (norm_nonneg z)
  exact hM.of_norm_bounded (fun n => hb n z le_rfl)

/-- Euler's second series as a globally convergent function. -/
noncomputable def eulerQSeries (q : ℝ) (z : ℂ) : ℂ :=
  ∑' n : ℕ, eulerQCoefficient q n * z^n

private theorem series_zero (q : ℝ) : eulerQSeries q 0 = 1 := by
  unfold eulerQSeries
  rw [tsum_eq_single 0 (fun n hn => by simp [zero_pow hn]), pow_zero, mul_one, coefficient_zero]

private theorem series_continuousAt_zero {q : ℝ} (hq : 0 < q) (hq1 : q < 1) :
    ContinuousAt (eulerQSeries q) 0 := by
  obtain ⟨M,hM,_,hb⟩ := euler_q_series_uniform_absolute hq hq1 (show (0:ℝ) ≤ 1 by norm_num)
  have hUniform : TendstoUniformlyOn
      (fun s : Finset ℕ => fun z : ℂ => ∑ n ∈ s, eulerQCoefficient q n * z^n)
      (eulerQSeries q) atTop (Metric.closedBall 0 1) :=
    tendstoUniformlyOn_tsum hM (fun n z hz => hb n z (by simpa [Metric.mem_closedBall, dist_zero_right] using hz))
  have hcont : ContinuousOn (eulerQSeries q) (Metric.closedBall 0 1) := by
    apply hUniform.continuousOn
    apply Filter.Eventually.frequently
    exact Filter.Eventually.of_forall (fun s => by fun_prop)
  exact hcont.continuousAt (Metric.closedBall_mem_nhds 0 (by norm_num))

private theorem coefficient_step {q : ℝ} (hq : 0 < q) (hq1 : q < 1) (n : ℕ) :
    eulerQCoefficient q (n+1) =
      (q : ℂ)^(n+1) * eulerQCoefficient q (n+1) - (q : ℂ)^n * eulerQCoefficient q n := by
  have hreal : (1 - q^(n+1) : ℝ) ≠ 0 := sub_ne_zero.mpr (ne_of_gt (qpow_lt_one hq hq1 n))
  have hsub : (1 - (q : ℂ)^(n+1)) ≠ 0 := by exact_mod_cast hreal
  have hh := coefficient_succ hq hq1 n
  rw [hh]
  field_simp
  ring

/-- The series satisfies Euler's multiplicative q-step equation. -/
theorem euler_q_series_shift {q : ℝ} (hq : 0 < q) (hq1 : q < 1) (z : ℂ) :
    eulerQSeries q z = (1-z)*eulerQSeries q ((q:ℂ)*z) := by
  let f : ℕ → ℂ := fun n => eulerQCoefficient q n * z^n
  let g : ℕ → ℂ := fun n => eulerQCoefficient q n * ((q : ℂ)*z)^n
  have hf : Summable f := terms_summable hq hq1 z
  have hg : Summable g := terms_summable hq hq1 ((q : ℂ)*z)
  have hgs : Summable (fun n => g (n+1)) := (summable_nat_add_iff 1).2 hg
  have hzg : Summable (fun n => z*g n) := hg.mul_left z
  have hterm (n : ℕ) : f (n+1) = g (n+1)-z*g n := by
    dsimp [f,g]
    simp only [mul_pow]
    calc
      eulerQCoefficient q (n+1) * z^(n+1) =
          ((q : ℂ)^(n+1) * eulerQCoefficient q (n+1) - (q : ℂ)^n * eulerQCoefficient q n) * z^(n+1) := by
        exact congrArg (fun a => a*z^(n+1)) (coefficient_step hq hq1 n)
      _ = _ := by rw [pow_succ z]; ring
  change (∑' n, f n) = (1-z) * ∑' n, g n
  rw [hf.tsum_eq_zero_add]
  have hf0 : f 0 = 1 := by simp [f, coefficient_zero]
  have hg0 : g 0 = 1 := by simp [g, coefficient_zero]
  rw [hf0, tsum_congr hterm, hgs.tsum_sub hzg, hg.tsum_mul_left z, hg.tsum_eq_zero_add, hg0]
  ring

private theorem step_product {q : ℝ} (hq : 0 < q) (hq1 : q < 1) (z : ℂ) (n : ℕ) :
    eulerQSeries q z = q_pochhammer z (q:ℂ) n * eulerQSeries q ((q:ℂ)^n*z) := by
  induction n with
  | zero => simp [q_pochhammer]
  | succ n ih =>
    rw [ih, euler_q_series_shift hq hq1 ((q:ℂ)^n*z)]
    simp only [q_pochhammer, prod_range_succ, pow_succ]
    rw [show (q:ℂ)^n * (q:ℂ) * z = (q:ℂ)*((q:ℂ)^n*z) by ring]
    ring

/-- Math Workspace anchor: h-2ab01aff2b6417b8. The actual infinite product converges to Euler's series. -/
theorem euler_q_series_hasProd {q : ℝ} (hq : 0 < q) (hq1 : q < 1) (z : ℂ) :
    HasProd (fun n : ℕ => 1-z*(q:ℂ)^n) (eulerQSeries q z) := by
  have hqnorm : ‖(q:ℂ)‖ < 1 := by simpa [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hq] using hq1
  have hrealgeom : Summable (fun n : ℕ => ‖(q:ℂ)‖^n) := summable_geometric_of_lt_one (norm_nonneg _) hqnorm
  have hsumm : Summable (fun n : ℕ => ‖-z*(q:ℂ)^n‖) := by
    simpa only [norm_mul, norm_neg, norm_pow] using hrealgeom.mul_left ‖z‖
  have hm : Multipliable (fun n : ℕ => 1-z*(q:ℂ)^n) := by
    simpa only [sub_eq_add_neg, neg_mul] using multipliable_one_add_of_summable hsumm
  let P : ℂ := ∏' n : ℕ, (1-z*(q:ℂ)^n)
  have hp : Tendsto (fun n => q_pochhammer z (q:ℂ) n) atTop (𝓝 P) := hm.hasProd.tendsto_prod_nat
  have hzlim : Tendsto (fun n : ℕ => (q:ℂ)^n*z) atTop (𝓝 0) := by
    simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hqnorm).mul_const z
  have hE : Tendsto (fun n : ℕ => eulerQSeries q ((q:ℂ)^n*z)) atTop (𝓝 1) := by
    simpa only [series_zero] using (series_continuousAt_zero hq hq1).tendsto.comp hzlim
  have hprod := hp.mul hE
  have hEq : P = eulerQSeries q z := by
    rw [mul_one] at hprod
    have hconstant : Tendsto (fun n : ℕ =>
        q_pochhammer z (q:ℂ) n * eulerQSeries q ((q:ℂ)^n*z)) atTop (𝓝 (eulerQSeries q z)) := by
      simpa only [← step_product hq hq1] using (tendsto_const_nhds (x := eulerQSeries q z))
    exact tendsto_nhds_unique hprod hconstant
  exact hEq ▸ hm.hasProd

/-- Math Workspace anchor: h-2ab01aff2b6417b8. The exact product equals the textbook series. -/
theorem euler_q_series_product {q : ℝ} (hq : 0 < q) (hq1 : q < 1) (z : ℂ) :
    (∏' j : ℕ, (1-z*(q:ℂ)^j)) =
      ∑' n : ℕ, ((-1 : ℂ)^n * (q:ℂ)^(n*(n-1)/2) /
        (∏ j ∈ range n, (1-(q:ℂ)^(j+1)))) * z^n := by
  simpa only [eulerQSeries, eulerQCoefficient, q_factorial] using
    (euler_q_series_hasProd hq hq1 z).tprod_eq

/-- Math Workspace anchor: h-986d90f580aec0d8. Uniform summation of absolute values on each disk. -/
theorem euler_q_series_uniform_norm {q R : ℝ} (hq : 0 < q) (hq1 : q < 1) (hR : 0 ≤ R) :
    TendstoUniformlyOn
      (fun s : Finset ℕ => fun z : ℂ => ∑ n ∈ s, ‖eulerQCoefficient q n * z^n‖)
      (fun z : ℂ => ∑' n : ℕ, ‖eulerQCoefficient q n * z^n‖) atTop
      {z : ℂ | ‖z‖ ≤ R} := by
  obtain ⟨M, hM, _, hb⟩ := euler_q_series_uniform_absolute hq hq1 hR
  exact tendstoUniformlyOn_tsum hM (fun n z hz => by simpa only [norm_norm] using hb n z hz)

/-- Math Workspace anchor: h-986d90f580aec0d8. Absolute summability at every complex argument. -/
theorem euler_q_series_summable_norm {q : ℝ} (hq : 0 < q) (hq1 : q < 1) (z : ℂ) :
    Summable (fun n : ℕ => ‖eulerQCoefficient q n * z^n‖) := by
  obtain ⟨M, hM, _, hb⟩ := euler_q_series_uniform_absolute hq hq1 (norm_nonneg z)
  exact hM.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => hb n z le_rfl)

end MathLibrary.SpecialFunctions
