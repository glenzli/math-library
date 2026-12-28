import MathLibrary.Analysis.TakagiThirdSlopes.TakagiThirdSlope

namespace MathLibrary.Analysis

open Set Filter
open scoped Topology

/-- A derivative controls moving secants whose endpoints approach from opposite sides. -/
theorem tendsto_bracketing_secant_of_hasDerivAt {f : ℝ → ℝ} {x d : ℝ} {a b : ℕ → ℝ}
    (hf : HasDerivAt f d x) (ha : Tendsto a atTop (𝓝 x)) (hb : Tendsto b atTop (𝓝 x))
    (hLeft : ∀ n, a n < x) (hRight : ∀ n, x < b n) :
    Tendsto (fun n => (f (b n) - f (a n)) / (b n - a n)) atTop (𝓝 d) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  have hSmall : ∀ᶠ t in 𝓝 x, |f t - f x - (t - x) * d| ≤ (ε / 2) * |t - x| := by
    simpa only [Real.norm_eq_abs, smul_eq_mul] using hf.isLittleO.bound (half_pos hε)
  filter_upwards [ha.eventually hSmall, hb.eventually hSmall] with n hSmallA hSmallB
  have hDen : 0 < b n - a n := sub_pos.mpr ((hLeft n).trans (hRight n))
  let eA := f (a n) - f x - (a n - x) * d
  let eB := f (b n) - f x - (b n - x) * d
  have hA : |eA| ≤ (ε / 2) * (x - a n) := by
    rw [abs_of_nonpos (sub_nonpos.mpr (hLeft n).le)] at hSmallA
    simpa only [eA, neg_sub] using hSmallA
  have hB : |eB| ≤ (ε / 2) * (b n - x) := by
    rwa [abs_of_nonneg (sub_nonneg.mpr (hRight n).le)] at hSmallB
  have hDifference : |eB - eA| ≤ (ε / 2) * (b n - a n) := by
    calc
      _ ≤ |eB| + |eA| := by simpa only [sub_eq_add_neg, abs_neg] using abs_add_le eB (-eA)
      _ ≤ (ε / 2) * (b n - x) + (ε / 2) * (x - a n) := add_le_add hB hA
      _ = _ := by ring
  have hSecant : (f (b n) - f (a n)) / (b n - a n) - d = (eB - eA) / (b n - a n) := by
    dsimp only [eA, eB]
    field_simp
    ring
  rw [Real.dist_eq, hSecant, abs_div, abs_of_pos hDen]
  exact (div_lt_iff₀ hDen).2 (hDifference.trans_lt (mul_lt_mul_of_pos_right (half_lt_self hε) hDen))

private theorem tendsto_takagi_third_endpoints :
    Tendsto (fun n : ℕ => dyadicNode n (takagiThirdCellIndex n)) atTop (𝓝 (1 / 3 : ℝ)) ∧
      Tendsto (fun n : ℕ => dyadicNode n (takagiThirdCellIndex n + 1)) atTop (𝓝 (1 / 3 : ℝ)) := by
  constructor
  · refine Metric.tendsto_nhds.2 fun ε hε => ?_
    filter_upwards [Metric.tendsto_nhds.1 tendsto_takagiDyadicStep_zero ε hε] with n hn
    have hCell := one_third_mem_takagiThirdCell n
    have hWidth : dyadicNode n (takagiThirdCellIndex n + 1) - dyadicNode n (takagiThirdCellIndex n) =
        takagiDyadicStep n := dyadicNode_width n (takagiThirdCellIndex n)
    rw [Real.dist_eq, sub_zero, abs_of_pos (takagiDyadicStep_pos n)] at hn
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hCell.1.le)]
    linarith only [hWidth, hCell.2.le, hn]
  · refine Metric.tendsto_nhds.2 fun ε hε => ?_
    filter_upwards [Metric.tendsto_nhds.1 tendsto_takagiDyadicStep_zero ε hε] with n hn
    have hCell := one_third_mem_takagiThirdCell n
    have hWidth : dyadicNode n (takagiThirdCellIndex n + 1) - dyadicNode n (takagiThirdCellIndex n) =
        takagiDyadicStep n := dyadicNode_width n (takagiThirdCellIndex n)
    rw [Real.dist_eq, sub_zero, abs_of_pos (takagiDyadicStep_pos n)] at hn
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hCell.2.le)]
    linarith only [hWidth, hCell.1.le, hn]

/-- The alternating dyadic secants across `1/3` have no finite limit.

Math Workspace anchor: h-d18f7a1c66190cd0
-/
theorem not_tendsto_takagiDyadicSlope_third (d : ℝ) :
    ¬ Tendsto (fun n : ℕ => takagiDyadicSlope n (takagiThirdCellIndex n)) atTop (𝓝 d) := by
  intro h
  obtain ⟨N, hN⟩ := eventually_atTop.1 (Metric.tendsto_nhds.1 h (1 / 4) (by norm_num))
  have hEven := hN (2 * N) (by omega)
  have hOdd := hN (2 * N + 1) (by omega)
  have hModEven : 2 * N % 2 = 0 := by omega
  have hModOdd : (2 * N + 1) % 2 ≠ 0 := by omega
  rw [Real.dist_eq, takagiDyadicSlope_third, if_pos hModEven] at hEven
  rw [Real.dist_eq, takagiDyadicSlope_third, if_neg hModOdd] at hOdd
  linarith only [(abs_lt.1 hEven).1, (abs_lt.1 hOdd).2]

/-- Math Workspace anchor: h-d18f7a1c66190cd0
-/
theorem not_differentiableAt_takagi_third : ¬ DifferentiableAt ℝ takagi (1 / 3) := by
  intro h
  obtain ⟨hLeft, hRight⟩ := tendsto_takagi_third_endpoints
  apply not_tendsto_takagiDyadicSlope_third (deriv takagi (1 / 3))
  exact tendsto_bracketing_secant_of_hasDerivAt h.hasDerivAt hLeft hRight
    (fun n => (one_third_mem_takagiThirdCell n).1) (fun n => (one_third_mem_takagiThirdCell n).2)

/-- The Takagi function has no finite derivative there on the unit interval.

Math Workspace anchor: h-d18f7a1c66190cd0
-/
theorem not_differentiableWithinAt_takagi_third : ¬ DifferentiableWithinAt ℝ takagi (Icc 0 1) (1 / 3) := by
  intro h
  exact not_differentiableAt_takagi_third (h.differentiableAt (Icc_mem_nhds (by norm_num) (by norm_num)))

end MathLibrary.Analysis
