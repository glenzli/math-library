import MathLibrary.Analysis.UniformMonotoneConvergence.PowerIntervalConvergence
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.UnitInterval

/-!
# Powers on the unit interval
-/

open Filter
open scoped Topology

namespace MathLibrary.FunctionalAnalysis

/-- The power functions in exercise 1.2, in the continuous-map supremum norm.

Math Workspace anchor: h-8449d742c69056e5
-/
noncomputable def intervalPower (m : ℕ) : C(unitInterval, ℝ) :=
  ⟨fun t => (t : ℝ) ^ m, continuous_subtype_val.pow m⟩

/-- The pointwise limit is the discontinuous step at the right endpoint.

Math Workspace anchor: h-8449d742c69056e5
-/
theorem intervalPower_pointwise_and_discontinuous :
    (∀ t : unitInterval, Tendsto (fun m : ℕ => intervalPower (m + 1) t) atTop
      (𝓝 (Analysis.powerEndpointLimit (t : ℝ)))) ∧
      ¬ ContinuousWithinAt Analysis.powerEndpointLimit unitInterval 1 := by
  refine ⟨fun t => (Analysis.power_unitInterval_counterexample.1 t t.property).comp
    (tendsto_add_atTop_nat 1), ?_⟩
  intro hone
  apply Analysis.power_unitInterval_counterexample.2.1
  intro x _
  by_cases hx : x = 1
  · simpa only [hx] using hone
  · have heq : (fun _ : ℝ => (0 : ℝ)) =ᶠ[𝓝 x] Analysis.powerEndpointLimit := by
      filter_upwards [(isOpen_ne (x := (1 : ℝ))).mem_nhds hx] with y hy
      simp [Analysis.powerEndpointLimit, hy]
    exact (continuousAt_const.congr heq).continuousWithinAt

/-- Completing the square in the pointwise absolute difference of the two powers.

Math Workspace anchor: h-9514d18a10e44299
-/
theorem intervalPower_double_gap_formula (m : ℕ) (t : unitInterval) :
    |(intervalPower m - intervalPower (2 * m)) t| =
      1 / 4 - ((t : ℝ) ^ m - 1 / 2) ^ 2 := by
  change |(t : ℝ) ^ m - (t : ℝ) ^ (2 * m)| = _
  have hnonneg : 0 ≤ (t : ℝ) ^ m := pow_nonneg t.property.1 _
  have hle : (t : ℝ) ^ m ≤ 1 := by
    simpa only [one_pow] using pow_le_pow_left₀ t.property.1 t.property.2 m
  rw [two_mul, pow_add,
    abs_of_nonneg (sub_nonneg.mpr (mul_le_of_le_one_right hnonneg hle))]
  ring

/-- The point `2 ^ (-1 / m)` in the unit interval attains the half-power value.

Math Workspace anchor: h-9514d18a10e44299
-/
theorem exists_intervalPower_half (m : ℕ) (hm : 0 < m) :
    ∃ t : unitInterval, (t : ℝ) = (2 : ℝ) ^ (-(m : ℝ)⁻¹) ∧
      (t : ℝ) ^ m = 1 / 2 := by
  let t : unitInterval :=
    ⟨(2 : ℝ) ^ (-(m : ℝ)⁻¹), Real.rpow_nonneg (by norm_num) _,
      Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (neg_nonpos.mpr (by positivity))⟩
  refine ⟨t, rfl, ?_⟩
  change ((2 : ℝ) ^ (-(m : ℝ)⁻¹)) ^ m = _
  rw [← Real.rpow_mul_natCast (by norm_num), neg_mul, inv_mul_cancel₀ (by positivity),
    Real.rpow_neg_one, one_div]

/-- The norm of the dyadic difference of two powers is exactly one quarter.

Math Workspace anchor: h-9514d18a10e44299
-/
theorem intervalPower_double_gap (m : ℕ) (hm : 0 < m) :
    ‖intervalPower m - intervalPower (2 * m)‖ = 1 / 4 := by
  apply le_antisymm
  · refine (ContinuousMap.norm_le _ (by norm_num : 0 ≤ (1 / 4 : ℝ))).2 fun t => ?_
    rw [Real.norm_eq_abs, intervalPower_double_gap_formula]
    linarith [sq_nonneg ((t : ℝ) ^ m - 1 / 2)]
  · obtain ⟨t, _, ht⟩ := exists_intervalPower_half m hm
    have h := ContinuousMap.norm_coe_le_norm (intervalPower m - intervalPower (2 * m)) t
    rwa [Real.norm_eq_abs, intervalPower_double_gap_formula, ht, sub_self,
      zero_pow (by decide : (2 : ℕ) ≠ 0), sub_zero] at h

/-- The quarter gap gives a direct Cauchy obstruction in the supremum norm.

Math Workspace anchor: h-9514d18a10e44299
-/
theorem intervalPower_not_cauchy : ¬ CauchySeq (fun m : ℕ => intervalPower (m + 1)) := by
  intro h
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp h (1 / 4) (by norm_num)
  have hN2m : N ≤ 2 * (N + 1) - 1 := by omega
  have hsmall := hN N le_rfl (2 * (N + 1) - 1) hN2m
  change dist (intervalPower (N + 1)) (intervalPower (2 * (N + 1) - 1 + 1)) < _ at hsmall
  rw [show 2 * (N + 1) - 1 + 1 = 2 * (N + 1) by omega, dist_eq_norm,
    intervalPower_double_gap (N + 1) (by omega)] at hsmall
  exact (lt_irrefl _) hsmall

end MathLibrary.FunctionalAnalysis
