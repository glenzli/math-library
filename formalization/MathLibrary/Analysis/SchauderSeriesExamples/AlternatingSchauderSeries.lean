import MathLibrary.Analysis.FaberSchauderHolder.DyadicHolderCoefficients
import Mathlib.Analysis.PSeries

namespace MathLibrary.Analysis

open Filter Set
open scoped Topology

/-- The alternating coefficients with inverse-square layer heights. -/
noncomputable def alternatingSchauderCoeff (j k : ℕ) : ℝ :=
  (-1 : ℝ)^k / ((j : ℝ) + 1)^2

/-- The actual hat series with alternating inverse-square coefficients and
zero affine term. -/
noncomputable def alternatingSchauderSeries : ℝ → ℝ :=
  dyadicSeries 0 0 alternatingSchauderCoeff

private theorem abs_alternatingSchauderCoeff (j k : ℕ) :
    |alternatingSchauderCoeff j k| = 1 / ((j : ℝ) + 1)^2 := by
  rw [alternatingSchauderCoeff, abs_div, abs_pow, abs_neg, abs_one, one_pow,
    abs_of_nonneg (sq_nonneg _)]

theorem dyadicMaxCoeff_alternatingSchauderCoeff (j : ℕ) :
    dyadicMaxCoeff alternatingSchauderCoeff j = 1 / ((j : ℝ) + 1)^2 := by
  obtain ⟨k, _, hEq⟩ := exists_dyadicMaxCoeff alternatingSchauderCoeff j
  rw [hEq, abs_alternatingSchauderCoeff]

/-- The alternating series converges uniformly and its midpoint defects
are precisely its prescribed coefficients.

Math Workspace anchor: h-07368fd36a2a773c
-/
theorem alternatingSchauderSeries_converges :
    ContinuousOn alternatingSchauderSeries (Icc 0 1) ∧
      TendstoUniformlyOn (dyadicPartial 0 0 alternatingSchauderCoeff)
        alternatingSchauderSeries atTop (Icc 0 1) ∧
      alternatingSchauderSeries 0 = 0 ∧ alternatingSchauderSeries 1 = 0 ∧
      ∀ j k, k < 2^j → dyadicMidpointCoeff alternatingSchauderSeries j k = alternatingSchauderCoeff j k := by
  apply dyadicSeries_of_summable
  have h : Summable (fun j : ℕ => 1 / ((j : ℝ)^2)) :=
    Real.summable_one_div_nat_pow.mpr (by norm_num)
  have hShift : Summable (fun j : ℕ => 1 / ((j : ℝ) + 1)^2) := by
    simpa only [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).2 h
  apply hShift.congr
  intro j
  exact (dyadicMaxCoeff_alternatingSchauderCoeff j).symm

/-- This continuous series satisfies no positive-exponent Hölder bound.

Math Workspace anchor: h-07368fd36a2a773c
-/
theorem alternatingSchauderSeries_not_holder {α : ℝ} (hα : 0 < α) :
    ¬ ∃ K : ℝ, ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1,
      |alternatingSchauderSeries x - alternatingSchauderSeries y| ≤ K * |x - y|^α := by
  rintro ⟨K, hHolder⟩
  have hRecover := alternatingSchauderSeries_converges.2.2.2.2
  let R : ℝ := (2 : ℝ)^α
  have hR : 1 < R := Real.one_lt_rpow (by norm_num) hα
  have hRatio (j : ℕ) : (2 : ℝ)^(-α * ((j : ℝ) + 1)) = (R^(j + 1))⁻¹ := by
    rw [show (j : ℝ) + 1 = ((j + 1 : ℕ) : ℝ) by simp, neg_mul,
      Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
      Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2)]
  have hBound (j : ℕ) : 1 ≤ K * (((j : ℝ) + 1)^2 / R^(j + 1)) := by
    have h := dyadicMaxCoeff_le_of_holder hHolder j
    obtain ⟨k, hk, hMax⟩ := exists_dyadicMaxCoeff (dyadicMidpointCoeff alternatingSchauderSeries) j
    rw [hMax, hRecover j k hk, abs_alternatingSchauderCoeff, hRatio] at h
    have hProd := (div_le_iff₀ (by positivity : 0 < ((j : ℝ) + 1)^2)).mp h
    rw [show K * (((j : ℝ) + 1)^2 / R^(j + 1)) =
      K * (R^(j + 1))⁻¹ * ((j : ℝ) + 1)^2 by rw [div_eq_mul_inv]; ring]
    exact hProd
  have hLimit : Tendsto (fun j : ℕ => ((j : ℝ) + 1)^2 / R^(j + 1)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one] using
      (tendsto_pow_const_div_const_pow_of_one_lt 2 hR).comp (tendsto_add_atTop_nat 1)
  have hKLimit : Tendsto (fun j : ℕ => K * (((j : ℝ) + 1)^2 / R^(j + 1))) atTop (𝓝 0) := by
    have hConst : Tendsto (fun _ : ℕ => K) atTop (𝓝 K) := tendsto_const_nhds
    simpa only [mul_zero] using hConst.mul hLimit
  have hBad : (1 : ℝ) ≤ 0 := ge_of_tendsto hKLimit (Eventually.of_forall hBound)
  norm_num at hBad

end MathLibrary.Analysis
