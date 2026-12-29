import MathLibrary.GeometricMeasureTheory.CantorBoxDimension.CantorBoxCoverNumbers
import MathLibrary.GeometricMeasureTheory.BoxCovers.BoxDimension
import Mathlib.Analysis.SpecificLimits.Basic

namespace MathLibrary.GeometricMeasureTheory

open Set Filter Metric
open scoped Topology

private theorem exists_adjacent_cantor_levels {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    ∃ n : ℕ, (3⁻¹ : ℝ)^(n + 1) ≤ r ∧ r < (3⁻¹ : ℝ)^n := by
  have hTendsto : Tendsto (fun n : ℕ => (3⁻¹ : ℝ)^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  let P (m : ℕ) := (3⁻¹ : ℝ)^m ≤ r
  have hExists : ∃ m, P m :=
    ((hTendsto.eventually (Iio_mem_nhds hr.1)).mono fun _ hm => hm.le).exists
  let m := Nat.find hExists
  have hm : P m := Nat.find_spec hExists
  have hm0 : m ≠ 0 := by
    intro h
    have hOne : (1 : ℝ) ≤ r := by simpa only [P, h, pow_zero] using hm
    exact hr.2.not_ge hOne
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hm0
  have hSmaller : n < Nat.find hExists := by change n < m; omega
  exact ⟨n, by simpa only [P, hn] using hm, lt_of_not_ge (Nat.find_min hExists hSmaller)⟩

/-- An arbitrary small positive scale is bracketed by actual consecutive
construction scales, with corresponding bounds for the covering number.

Math Workspace anchor: h-24f0da9a13477939
-/
theorem cantor_diameterCoveringNumber_scale_bracket {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    ∃ n : ℕ, (3⁻¹ : ℝ)^(n + 1) ≤ r ∧ r < (3⁻¹ : ℝ)^n ∧
      2^n ≤ diameterCoveringNumber r cantorSet ∧
      diameterCoveringNumber r cantorSet ≤ 2^(n + 1) := by
  obtain ⟨n, hLo, hHi⟩ := exists_adjacent_cantor_levels hr
  have hCompact := isCompact_cantorSet.totallyBounded
  refine ⟨n, hLo, hHi, ?_, ?_⟩
  · rw [← cantor_diameterCoveringNumber_level n]
    exact diameterCoveringNumber_antitone_scale hr.1 hHi.le hCompact
  · rw [← cantor_diameterCoveringNumber_level (n + 1)]
    exact diameterCoveringNumber_antitone_scale (by positivity) hLo hCompact

private theorem cantor_reciprocal_level_rpow (n : ℕ) :
    (1 / (3⁻¹ : ℝ)^n)^cantorCriticalExponent = (2 : ℝ)^n := by
  rw [one_div, inv_pow, inv_inv, ← Real.rpow_natCast (3 : ℝ) n,
    ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3), mul_comm (n : ℝ),
    Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3), three_rpow_cantor_critical_exponent, Real.rpow_natCast]

/-- The exact level counts imply uniform inverse-power bounds for the full
continuum of small scales.

Math Workspace anchor: h-24f0da9a13477939
-/
theorem cantor_diameterCoveringNumber_power_bounds {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    (1 / r)^cantorCriticalExponent / 2 ≤ (diameterCoveringNumber r cantorSet : ℝ) ∧
      (diameterCoveringNumber r cantorSet : ℝ) ≤ 2 * (1 / r)^cantorCriticalExponent := by
  obtain ⟨n, hLo, hHi, hCountLo, hCountHi⟩ := cantor_diameterCoveringNumber_scale_bracket hr
  have hPowLo : (1 / (3⁻¹ : ℝ)^n)^cantorCriticalExponent ≤ (1 / r)^cantorCriticalExponent :=
    Real.rpow_le_rpow (by positivity) (one_div_le_one_div_of_le hr.1 hHi.le)
      cantor_critical_exponent_pos.le
  have hPowHi : (1 / r)^cantorCriticalExponent ≤ (1 / (3⁻¹ : ℝ)^(n + 1))^cantorCriticalExponent :=
    Real.rpow_le_rpow (div_nonneg zero_le_one hr.1.le) (one_div_le_one_div_of_le (by positivity) hLo)
      cantor_critical_exponent_pos.le
  rw [cantor_reciprocal_level_rpow] at hPowLo hPowHi
  have hCountLo' : (2 : ℝ)^n ≤ (diameterCoveringNumber r cantorSet : ℝ) := by
    exact_mod_cast hCountLo
  have hCountHi' : (diameterCoveringNumber r cantorSet : ℝ) ≤ (2 : ℝ)^(n + 1) := by
    exact_mod_cast hCountHi
  rw [pow_succ] at hPowHi hCountHi'
  constructor <;> linarith

/-- The logarithmic ratio differs from the critical exponent by at most
log two divided by the logarithm of the reciprocal scale.

Math Workspace anchor: h-24f0da9a13477939
-/
theorem cantor_boxCoveringExponent_error_bound {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    |boxCoveringExponent cantorSet r - cantorCriticalExponent| ≤ Real.log 2 / Real.log (1 / r) := by
  obtain ⟨hLo, hHi⟩ := cantor_diameterCoveringNumber_power_bounds hr
  have hX : 0 < 1 / r := div_pos zero_lt_one hr.1
  have hPower : 0 < (1 / r)^cantorCriticalExponent := Real.rpow_pos_of_pos hX _
  have hTwo : (0 : ℝ) < 2 := by norm_num
  have hCount : 0 < (diameterCoveringNumber r cantorSet : ℝ) :=
    (div_pos hPower hTwo).trans_le hLo
  have hLogLo := Real.log_le_log (div_pos hPower hTwo) hLo
  have hLogHi := Real.log_le_log hCount hHi
  rw [Real.log_div hPower.ne' hTwo.ne', Real.log_rpow hX] at hLogLo
  rw [Real.log_mul hTwo.ne' hPower.ne', Real.log_rpow hX] at hLogHi
  have hLog : 0 < Real.log (1 / r) :=
    Real.log_pos ((lt_div_iff₀ hr.1).2 (by simpa only [one_mul] using hr.2))
  change |Real.log (diameterCoveringNumber r cantorSet : ℝ) / Real.log (1 / r) -
    cantorCriticalExponent| ≤ _
  rw [show Real.log (diameterCoveringNumber r cantorSet : ℝ) / Real.log (1 / r) -
      cantorCriticalExponent =
      (Real.log (diameterCoveringNumber r cantorSet : ℝ) -
        cantorCriticalExponent * Real.log (1 / r)) / Real.log (1 / r) by
    rw [sub_div, mul_div_cancel_right₀ _ hLog.ne'], abs_div, abs_of_pos hLog]
  apply (div_le_div_iff_of_pos_right hLog).2
  rw [abs_le]
  constructor <;> linarith

/-- The ratio converges along all positive real scales tending to zero.

Math Workspace anchor: h-24f0da9a13477939
-/
theorem cantor_boxCoveringExponent_tendsto :
    Tendsto (boxCoveringExponent cantorSet) boxScaleFilter (𝓝 cantorCriticalExponent) := by
  have hFilter : boxScaleFilter = 𝓝[>] (0 : ℝ) :=
    nhdsWithin_Ioo_eq_nhdsGT zero_lt_one
  have hLogTendsto : Tendsto (fun r : ℝ => Real.log (1 / r)) boxScaleFilter atTop := by
    rw [hFilter]
    simpa only [Function.comp_def, one_div] using
      Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero
  have hBoundTendsto :
      Tendsto (fun r : ℝ => Real.log 2 / Real.log (1 / r)) boxScaleFilter (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero] using
      hLogTendsto.inv_tendsto_atTop.const_mul (Real.log 2)
  apply tendsto_iff_dist_tendsto_zero.2
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hBoundTendsto
  filter_upwards [show ∀ᶠ r in boxScaleFilter, r ∈ Ioo (0 : ℝ) 1 from self_mem_nhdsWithin] with r hr
  simpa only [Real.dist_eq] using cantor_boxCoveringExponent_error_bound hr

/-- The standard Cantor set has the asserted common lower and upper box
dimension.

Math Workspace anchor: h-24f0da9a13477939
-/
theorem hasBoxDimension_cantor : HasBoxDimension cantorSet (Real.log 2 / Real.log 3) := by
  haveI : NeBot boxScaleFilter := by
    change NeBot (𝓝[Ioo (0 : ℝ) 1] 0)
    rw [nhdsWithin_Ioo_eq_nhdsGT (by norm_num : (0 : ℝ) < 1)]
    infer_instance
  exact ⟨cantor_boxCoveringExponent_tendsto.liminf_eq, cantor_boxCoveringExponent_tendsto.limsup_eq⟩

end MathLibrary.GeometricMeasureTheory
