import MathLibrary.Analysis.IntervalQuantileBounds.IntervalQuantile
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Algebra.Order.Ring.Basic
import Mathlib.Tactic.Linarith

open Filter Set
open scoped Topology

namespace MathLibrary.Analysis

/-- The upward shift of a power distribution, clipped at probability one. -/
noncomputable def shiftedPowerCDF (k : ℕ) (δ x : ℝ) : ℝ := min 1 (x ^ k + δ)

/-- The clipped power distribution preserves order and continuity and has the
stated endpoint values on the unit interval. -/
theorem shiftedPowerCDF_interval_data {k : ℕ} {δ : ℝ} (hk : k ≠ 0) (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1) :
    MapsTo (shiftedPowerCDF k δ) (Icc (0 : ℝ) 1) (Icc 0 1) ∧
      MonotoneOn (shiftedPowerCDF k δ) (Icc (0 : ℝ) 1) ∧ Continuous (shiftedPowerCDF k δ) ∧
      shiftedPowerCDF k δ 0 = δ ∧ shiftedPowerCDF k δ 1 = 1 := by
  refine ⟨?_, ?_, continuous_const.min ((continuous_id.pow k).add continuous_const), ?_, ?_⟩
  · intro x hx
    exact ⟨le_min zero_le_one (add_nonneg (pow_nonneg hx.1 k) hδ), min_le_left _ _⟩
  · intro x hx y _ hxy
    exact min_le_min_left _ (by linarith [pow_le_pow_left₀ hx.1 hxy k])
  · simp [shiftedPowerCDF, zero_pow hk, min_eq_right hδ₁]
  · simp [shiftedPowerCDF, hδ]

/-- The forward uniform error is exactly the shift, attained at zero.

Math Workspace anchor: h-1f89cf4e61beca6f
-/
theorem shiftedPowerCDF_max_error {k : ℕ} {δ : ℝ} (hk : k ≠ 0) (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1) :
    IsGreatest ((fun x : ℝ => |shiftedPowerCDF k δ x - x ^ k|) '' Icc 0 1) δ := by
  have hZero := (shiftedPowerCDF_interval_data hk hδ hδ₁).2.2.2.1
  refine ⟨⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩, ?_⟩
  · change |shiftedPowerCDF k δ 0 - (0 : ℝ) ^ k| = δ
    simp [hZero, zero_pow hk, abs_of_nonneg hδ]
  · rintro y ⟨x, hx, rfl⟩
    change |shiftedPowerCDF k δ x - x ^ k| ≤ δ
    have hLower : x ^ k ≤ shiftedPowerCDF k δ x :=
      le_min (pow_le_one₀ hx.1 hx.2) (le_add_of_nonneg_right hδ)
    have hUpper : shiftedPowerCDF k δ x ≤ x ^ k + δ := min_le_right _ _
    rw [abs_of_nonneg (sub_nonneg.mpr hLower)]
    linarith

/-- The genuine infimum inverse of the power distribution is the real root. -/
theorem intervalQuantile_power_eq_rpow {k : ℕ} {p : ℝ} (hk : k ≠ 0) (hp : p ∈ Icc (0 : ℝ) 1) :
    intervalQuantile (fun x : ℝ => x ^ k) 0 1 p = p ^ ((k : ℝ)⁻¹) := by
  have hkR : 0 < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
  apply intervalQuantile_eq_of_strictMonoOn_of_value
  · intro x hx y _ hxy
    exact pow_lt_pow_left₀ hxy hx.1 hk
  · exact ⟨Real.rpow_nonneg hp.1 _, Real.rpow_le_one hp.1 hp.2 (inv_nonneg.mpr hkR.le)⟩
  · exact Real.rpow_inv_natCast_pow hp.1 hk

/-- The clipped distribution's infimum quantile is zero on the initial mass and
is the real root of the shifted probability above that mass.

Math Workspace anchor: h-1f89cf4e61beca6f
-/
theorem intervalQuantile_shiftedPowerCDF {k : ℕ} {δ p : ℝ}
    (hk : k ≠ 0) (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1) (hp : p ∈ Icc (0 : ℝ) 1) :
    intervalQuantile (shiftedPowerCDF k δ) 0 1 p = if p ≤ δ then 0 else (p - δ) ^ ((k : ℝ)⁻¹) := by
  have hkR : 0 < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
  by_cases h : p ≤ δ
  · rw [if_pos h]
    have hZero := (shiftedPowerCDF_interval_data hk hδ hδ₁).2.2.2.1
    have hLeast : IsLeast {x ∈ Icc (0 : ℝ) 1 | p ≤ shiftedPowerCDF k δ x} 0 := by
      refine ⟨⟨⟨le_rfl, zero_le_one⟩, ?_⟩, fun _ hx => hx.1.1⟩
      rw [hZero]
      exact h
    exact hLeast.csInf_eq
  · rw [if_neg h]
    let q := (p - δ) ^ ((k : ℝ)⁻¹)
    have hSub : 0 ≤ p - δ := sub_nonneg.mpr (le_of_not_ge h)
    have hq0 : 0 ≤ q := Real.rpow_nonneg hSub _
    have hq1 : q ≤ 1 := Real.rpow_le_one hSub (by linarith [hp.2]) (inv_nonneg.mpr hkR.le)
    have hqPow : q ^ k = p - δ := Real.rpow_inv_natCast_pow hSub hk
    have hqValue : shiftedPowerCDF k δ q = p := by
      rw [shiftedPowerCDF, hqPow, sub_add_cancel, min_eq_right hp.2]
    have hLeast : IsLeast {x ∈ Icc (0 : ℝ) 1 | p ≤ shiftedPowerCDF k δ x} q := by
      refine ⟨⟨⟨hq0, hq1⟩, hqValue.ge⟩, ?_⟩
      intro x hx
      have hxPow : p - δ ≤ x ^ k := sub_le_iff_le_add.mpr (hx.2.trans (min_le_right _ _))
      by_contra! hxq
      have hOrder := pow_lt_pow_left₀ hxq hx.1.1 hk
      exact (not_lt_of_ge hxPow) (hqPow ▸ hOrder)
    exact hLeast.csInf_eq

/-- The greatest quantile error on the open probability interval is the root of
 the shift. The level `p = δ` attains the bound.

Math Workspace anchor: h-1f89cf4e61beca6f
-/
theorem shiftedPowerCDF_max_quantile_error {k : ℕ} {δ : ℝ}
    (hk : 2 ≤ k) (hδ : 0 < δ) (hδ₁ : δ < 1) :
    IsGreatest ((fun p => |intervalQuantile (shiftedPowerCDF k δ) 0 1 p -
      intervalQuantile (fun x : ℝ => x ^ k) 0 1 p|) '' Ioo (0 : ℝ) 1) (δ ^ ((k : ℝ)⁻¹)) := by
  have hk0 : k ≠ 0 := by omega
  have hExp : 0 ≤ (k : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg k)
  have hδmem : δ ∈ Ioo (0 : ℝ) 1 := ⟨hδ, hδ₁⟩
  refine ⟨⟨δ, hδmem, ?_⟩, ?_⟩
  · change |intervalQuantile (shiftedPowerCDF k δ) 0 1 δ -
      intervalQuantile (fun x : ℝ => x ^ k) 0 1 δ| = δ ^ ((k : ℝ)⁻¹)
    rw [intervalQuantile_shiftedPowerCDF hk0 hδ.le hδ₁.le (Ioo_subset_Icc_self hδmem),
      if_pos le_rfl, intervalQuantile_power_eq_rpow hk0 (Ioo_subset_Icc_self hδmem),
      zero_sub, abs_neg, abs_of_nonneg (Real.rpow_nonneg hδ.le _)]
  · rintro e ⟨p, hp, rfl⟩
    change |intervalQuantile (shiftedPowerCDF k δ) 0 1 p -
      intervalQuantile (fun x : ℝ => x ^ k) 0 1 p| ≤ δ ^ ((k : ℝ)⁻¹)
    rw [intervalQuantile_shiftedPowerCDF hk0 hδ.le hδ₁.le (Ioo_subset_Icc_self hp),
      intervalQuantile_power_eq_rpow hk0 (Ioo_subset_Icc_self hp)]
    by_cases h : p ≤ δ
    · rw [if_pos h, zero_sub, abs_neg, abs_of_nonneg (Real.rpow_nonneg hp.1.le _)]
      exact Real.rpow_le_rpow hp.1.le h hExp
    · rw [if_neg h]
      have hSub : 0 ≤ p - δ := sub_nonneg.mpr (le_of_not_ge h)
      have hRoot₁ : 0 ≤ (p - δ) ^ ((k : ℝ)⁻¹) := Real.rpow_nonneg hSub _
      have hRoot₂ : 0 ≤ δ ^ ((k : ℝ)⁻¹) := Real.rpow_nonneg hδ.le _
      have hOrder : (p - δ) ^ ((k : ℝ)⁻¹) ≤ p ^ ((k : ℝ)⁻¹) :=
        Real.rpow_le_rpow hSub (sub_le_self _ hδ.le) hExp
      have hPower := pow_add_pow_le hRoot₁ hRoot₂ hk0
      rw [Real.rpow_inv_natCast_pow hSub hk0,
        Real.rpow_inv_natCast_pow hδ.le hk0, sub_add_cancel] at hPower
      have hRoot := Real.rpow_le_rpow hp.1.le hPower hExp
      rw [Real.pow_rpow_inv_natCast (add_nonneg hRoot₁ hRoot₂) hk0] at hRoot
      rw [abs_of_nonpos (sub_nonpos.mpr hOrder), neg_sub]
      exact sub_le_iff_le_add.mpr (by simpa only [add_comm] using hRoot)

/-- The ratio of the actual maximal quantile error to the shift diverges for `k ≥ 2`.

Math Workspace anchor: h-1f89cf4e61beca6f
-/
theorem shiftedPowerCDF_quantile_error_ratio_tendsto_atTop {k : ℕ} (hk : 2 ≤ k) :
    Tendsto (fun δ : ℝ =>
      sSup ((fun p => |intervalQuantile (shiftedPowerCDF k δ) 0 1 p -
        intervalQuantile (fun x : ℝ => x ^ k) 0 1 p|) '' Ioo (0 : ℝ) 1) / δ)
      (𝓝[>] (0 : ℝ)) atTop := by
  have hkR : (1 : ℝ) < (k : ℝ) := Nat.one_lt_cast.mpr (by omega)
  have hExp : (k : ℝ)⁻¹ - 1 < 0 := sub_neg.mpr (inv_lt_one_of_one_lt₀ hkR)
  refine (tendsto_congr' ?_).2 (tendsto_rpow_neg_nhdsGT_zero hExp)
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with δ hδ
  have hGreatest := (shiftedPowerCDF_max_quantile_error hk hδ.1 hδ.2).csSup_eq
  change sSup ((fun p => |intervalQuantile (shiftedPowerCDF k δ) 0 1 p -
    intervalQuantile (fun x : ℝ => x ^ k) 0 1 p|) '' Ioo (0 : ℝ) 1) / δ = δ ^ ((k : ℝ)⁻¹ - 1)
  rw [hGreatest, Real.rpow_sub hδ.1, Real.rpow_one]

end MathLibrary.Analysis
