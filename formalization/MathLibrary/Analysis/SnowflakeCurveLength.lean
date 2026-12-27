import MathLibrary.Analysis.MetricCurveLength
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.MetricSpace.Snowflaking

namespace MathLibrary.Analysis

open Set Filter
open scoped ENNReal Topology

variable {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)

local notation "γ" =>
  (Metric.Snowflaking.toSnowflaking : ℝ → Metric.Snowflaking ℝ α hα₀ hα₁.le)

/-- The sum over the uniform partition of `[0,1]` has the exact power `n^(1-α)`. -/
theorem real_snowflake_equal_partition_sum (n : ℕ) (hn : 0 < n) :
    (∑ i ∈ Finset.range n,
      dist (γ ((↑(i + 1) : ℝ) / ↑n)) (γ ((i : ℝ) / ↑n))) = (n : ℝ) ^ (1 - α) := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have step (i : ℕ) : (↑(i + 1) : ℝ) / ↑n - (i : ℝ) / ↑n = 1 / ↑n := by
    rw [← sub_div, Nat.cast_add, Nat.cast_one]
    simp
  calc
    _ = ∑ _i ∈ Finset.range n, (1 / (n : ℝ)) ^ α := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Metric.Snowflaking.dist_toSnowflaking_toSnowflaking, Real.dist_eq, step,
        abs_of_pos (one_div_pos.mpr hn')]
    _ = (n : ℝ) * (1 / (n : ℝ)) ^ α := by simp [nsmul_eq_mul]
    _ = (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-α) := by
      rw [Real.rpow_one, Real.rpow_neg_eq_inv_rpow, one_div]
    _ = _ := by rw [← Real.rpow_add hn', sub_eq_add_neg]

/-- The identity curve into the real snowflake has infinite metric length on `[0,1]`. -/
theorem real_snowflake_curve_length_eq_top : eVariationOn γ (Icc 0 1) = ⊤ := by
  set length := eVariationOn γ (Icc 0 1)
  have partitionLower (n : ℕ) (hn : 0 < n) :
      ENNReal.ofReal ((n : ℝ) ^ (1 - α)) ≤ length := by
    have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
    let u (i : ℕ) : ℝ := (i : ℝ) / ↑n
    have hmono : StrictMonoOn u (Iic n) := by
      intro i _ j _ hij
      exact (div_lt_div_iff_of_pos_right hn').mpr (by exact_mod_cast hij)
    have hmem : ∀ i ∈ Iic n, u i ∈ Icc (0 : ℝ) 1 := by
      intro i hi
      refine ⟨div_nonneg (by positivity) hn'.le, ?_⟩
      exact (div_le_one₀ hn').mpr (by exact_mod_cast (show i ≤ n from hi))
    have hu0 : u 0 = 0 := by simp [u]
    have hun : u n = 1 := div_self hn'.ne'
    change ENNReal.ofReal ((n : ℝ) ^ (1 - α)) ≤ eVariationOn γ (Icc 0 1)
    rw [← real_snowflake_equal_partition_sum hα₀ hα₁ n hn,
      eVariationOn_eq_metric_endpoint_partition_sums]
    exact le_iSup_of_le ⟨n, u, hmono, hmem, hu0, hun⟩ le_rfl
  by_contra hfinite
  have hGrowth : Tendsto (fun n : ℕ => (n : ℝ) ^ (1 - α)) atTop atTop :=
    (tendsto_rpow_atTop (sub_pos.mpr hα₁)).comp tendsto_natCast_atTop_atTop
  have hAbove : ∀ᶠ n : ℕ in atTop, length.toReal < (n : ℝ) ^ (1 - α) :=
    hGrowth.eventually_gt_atTop _
  obtain ⟨n, hn, hlt⟩ := ((eventually_gt_atTop (0 : ℕ)).and hAbove).exists
  exact hlt.not_ge ((ENNReal.ofReal_le_iff_le_toReal hfinite).mp (partitionLower n hn))

/-- The continuous real snowflake curve has infinite length, no interval-integrable
control, and a distance quotient tending to infinity through both sides at zero.

Math Workspace anchor: h-d0377ed832a17dd0 Infinite length and metric speed of the real snowflake curve.
-/
theorem real_snowflake_curve_counterexample :
    ContinuousOn γ (Icc 0 1) ∧ eVariationOn γ (Icc 0 1) = ⊤ ∧
    (∀ g : ℝ → ℝ, ¬ HasIntervalIntegralControlOn γ 0 1 g) ∧
    (∀ t h : ℝ, h ≠ 0 → dist (γ (t + h)) (γ t) / |h| = |h| ^ (α - 1)) ∧
    (∀ t : ℝ, Tendsto (fun h : ℝ => dist (γ (t + h)) (γ t) / |h|) (𝓝[≠] 0) atTop) := by
  have hLength := real_snowflake_curve_length_eq_top hα₀ hα₁
  have hQuot (t h : ℝ) (hh : h ≠ 0) :
      dist (γ (t + h)) (γ t) / |h| = |h| ^ (α - 1) := by
    rw [Metric.Snowflaking.dist_toSnowflaking_toSnowflaking, Real.dist_eq,
      show t + h - t = h by ring, Real.rpow_sub_one (abs_ne_zero.mpr hh)]
  refine ⟨Metric.Snowflaking.continuous_toSnowflaking.continuousOn, hLength, ?_, hQuot, ?_⟩
  · intro g hg
    have hzero : (0 : ℝ) ∈ Icc 0 1 := ⟨le_rfl, zero_le_one⟩
    have hone : (1 : ℝ) ∈ Icc 0 1 := ⟨zero_le_one, le_rfl⟩
    have hBound := hg.eVariationOn_le hzero hone
    rw [hLength] at hBound
    exact ENNReal.ofReal_ne_top (top_le_iff.mp hBound)
  · intro t
    have hAbs : Tendsto (fun h : ℝ => |h|) (𝓝[≠] (0 : ℝ)) (𝓝[>] 0) :=
      tendsto_abs_nhdsNE_zero
    refine ((tendsto_rpow_neg_nhdsGT_zero (sub_neg.mpr hα₁)).comp hAbs).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h hh
    exact (hQuot t h (by simpa using hh)).symm

end MathLibrary.Analysis
