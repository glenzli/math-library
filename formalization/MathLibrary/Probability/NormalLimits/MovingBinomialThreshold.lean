import MathLibrary.Probability.NormalLimits.FairBinomialExamples
import MathLibrary.Probability.WeakConvergence.UniformCdfLimit

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology

namespace MathLibrary.Probability.NormalLimits

open MathLibrary.Probability.WeakConvergence

private theorem quarter_le_one : (1/4 : ℝ≥0) ≤ 1 := by
  rw [← NNReal.coe_le_coe]
  norm_num

/-- The upper-tail count threshold for the binomial law with success probability one quarter. -/
noncomputable def quarterCutoff (n : ℕ) : ℕ :=
  ⌈(n : ℝ)/4 + Real.sqrt (3*(n : ℝ))/4⌉₊

/-- The exact finite binomial upper-tail probability at the moving cutoff. -/
theorem quarter_cutoff_tail_sum (n : ℕ) :
    (PMF.binomial (1/4 : ℝ≥0) quarter_le_one n).toMeasure.real
      {k : Fin (n+1) | quarterCutoff n ≤ k.val} =
      ∑ k ∈ Finset.Icc (quarterCutoff n) n,
        (n.choose k : ℝ)*(1/4 : ℝ)^k*(3/4 : ℝ)^(n-k) := by
  have hSet : {k : Fin (n+1) | quarterCutoff n ≤ k.val} =
      {k : Fin (n+1) | quarterCutoff n ≤ k.val ∧ k.val ≤ n} := by
    ext k
    exact ⟨fun h => ⟨h, Nat.le_of_lt_succ k.isLt⟩, fun h => h.1⟩
  rw [hSet, binomial_count_band_mass quarter_le_one n (quarterCutoff n) n le_rfl]
  norm_num

/-- The normalized predecessor of the integer cutoff is the CDF evaluation point. -/
noncomputable def quarterPredecessor (n : ℕ) : ℝ :=
  ((quarterCutoff n : ℝ) - 1 - (n : ℝ)/4)/(Real.sqrt (3*(n : ℝ))/4)

private theorem quarterScale (n : ℕ) :
    Real.sqrt ((n : ℝ)*(1/4)*(1-1/4)) = Real.sqrt (3*(n : ℝ))/4 := by
  have h := Real.mul_self_sqrt (by positivity : 0 ≤ (3 : ℝ)*(n : ℝ))
  apply (Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)).mpr
  nlinarith

private theorem quarter_scale_pos (n : ℕ) (hn : 0 < n) :
    0 < Real.sqrt (3*(n : ℝ))/4 := by
  have h : 0 < (n : ℝ) := by exact_mod_cast hn
  positivity

/-- Ceiling rounding puts the predecessor below one, with a one-count rounding error. -/
theorem quarter_predecessor_bounds (n : ℕ) (hn : 0 < n) :
    1 - 1/(Real.sqrt (3*(n : ℝ))/4) ≤ quarterPredecessor n ∧ quarterPredecessor n < 1 := by
  let s := Real.sqrt (3*(n : ℝ))/4
  have hs : 0 < s := quarter_scale_pos n hn
  let x := (n : ℝ)/4+s
  have hx : 0 ≤ x := by dsimp [x,s]; positivity
  have hLow : x ≤ (quarterCutoff n : ℝ) := Nat.le_ceil x
  have hHigh : (quarterCutoff n : ℝ) < x+1 := Nat.ceil_lt_add_one hx
  change 1-1/s ≤ ((quarterCutoff n : ℝ)-1-(n : ℝ)/4)/s ∧
    ((quarterCutoff n : ℝ)-1-(n : ℝ)/4)/s < 1
  have hOne : 1-1/s = (s-1)/s := by field_simp [hs.ne']
  rw [hOne, div_le_div_iff_of_pos_right hs, div_lt_iff₀ hs]
  constructor <;> dsimp [x] at hLow hHigh <;> linarith

theorem quarter_predecessor_limit :
    Tendsto quarterPredecessor atTop (𝓝 1) := by
  have hScale : Tendsto (fun n : ℕ => Real.sqrt (3*(n : ℝ))/4) atTop atTop := by
    have h := (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop (by norm_num : (0 : ℝ) < 3)
    have hs := Real.tendsto_sqrt_atTop.comp h
    simpa only [Function.comp_def, div_eq_mul_inv, mul_comm] using
      hs.const_mul_atTop (by norm_num : (0 : ℝ) < (4 : ℝ)⁻¹)
  have hOne : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  have hLow : Tendsto (fun n : ℕ => 1-1/(Real.sqrt (3*(n : ℝ))/4)) atTop (𝓝 1) := by
    simpa only [Function.comp_def, one_div, sub_zero] using
      hOne.sub (tendsto_inv_atTop_zero.comp hScale)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hLow hOne ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    exact (quarter_predecessor_bounds n hn).1
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    exact (quarter_predecessor_bounds n hn).2.le

/-- The upper-tail probability is one minus the CDF at the standardized predecessor. -/
theorem quarter_cutoff_tail_cdf (n : ℕ) (hn : 0 < n) :
    (PMF.binomial (1/4 : ℝ≥0) quarter_le_one n).toMeasure.real
      {k : Fin (n+1) | quarterCutoff n ≤ k.val} =
      1-cdf (standardizedBinomial (1/4 : ℝ≥0) quarter_le_one n : Measure ℝ)
        (quarterPredecessor n) := by
  have hs := quarter_scale_pos n hn
  have hQuarter : ((1/4 : ℝ≥0) : ℝ) = 1/4 := by norm_num
  have hPre : standardizedCount ((1/4 : ℝ≥0) : ℝ) n ⁻¹' Iic (quarterPredecessor n) =
      {k : Fin (n+1) | quarterCutoff n ≤ k.val}ᶜ := by
    ext k
    change standardizedCount ((1/4 : ℝ≥0) : ℝ) n k ≤ quarterPredecessor n ↔
      ¬quarterCutoff n ≤ k.val
    rw [hQuarter, standardizedCount, quarterScale, quarterPredecessor,
      div_le_div_iff_of_pos_right hs, not_le]
    have h : (k.val : ℝ) + 1 ≤ (quarterCutoff n : ℝ) ↔ k.val < quarterCutoff n := by
      exact_mod_cast (Nat.succ_le_iff (m := k.val) (n := quarterCutoff n))
    constructor
    · intro hk
      exact h.mp (by linarith)
    · intro hk
      have hk' := h.mpr hk
      linarith
  rw [cdf_eq_real]
  change _ = 1-((PMF.binomial (1/4 : ℝ≥0) quarter_le_one n).toMeasure.map
    (standardizedCount ((1/4 : ℝ≥0) : ℝ) n)).real (Iic (quarterPredecessor n))
  rw [map_measureReal_apply Measurable.of_discrete measurableSet_Iic, hPre, measureReal_compl
    MeasurableSet.of_discrete, probReal_univ]
  ring

/-- At a moving cutoff converging to a fixed point, uniform CDF convergence applies to the
true finite count laws. -/
theorem quarter_cutoff_tail_limit :
    Tendsto (fun n : ℕ => (PMF.binomial (1/4 : ℝ≥0) quarter_le_one n).toMeasure.real
      {k : Fin (n+1) | quarterCutoff n ≤ k.val}) atTop
      (𝓝 (1-cdf (gaussianReal 0 1) 1)) := by
  let laws (n : ℕ) := standardizedBinomial (1/4 : ℝ≥0) quarter_le_one n
  let F := cdf (gaussianReal 0 1)
  let G (n : ℕ) := cdf (laws n : Measure ℝ)
  have hC := (standardizedBinomial_fixed_limit (p := (1/4 : ℝ≥0)) (by norm_num)).1
  have hError : Tendsto (fun n => G n (quarterPredecessor n)-F (quarterPredecessor n))
      atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [uniform_error_of_continuous_cdf standardNormal_cdf_continuous hC hε] with n hn
    simpa [Real.dist_eq, G, laws, F] using hn (quarterPredecessor n)
  have hCenter : Tendsto (fun n => F (quarterPredecessor n)) atTop (𝓝 (F 1)) :=
    standardNormal_cdf_continuous.continuousAt.tendsto.comp quarter_predecessor_limit
  have hMove : Tendsto (fun n => G n (quarterPredecessor n)) atTop (𝓝 (F 1)) := by
    simpa only [sub_add_cancel, zero_add] using hError.add hCenter
  refine (tendsto_const_nhds.sub hMove).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  exact (quarter_cutoff_tail_cdf n hn).symm

end MathLibrary.Probability.NormalLimits
