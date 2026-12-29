import MathLibrary.GeometricMeasureTheory.SeparatedIntervalFlatNorm.SeparatedIntervalCurrent
import MathLibrary.GeometricMeasureTheory.SeparatedIntervalFlatNorm.SeparatedIntervalSmoothTest

/-! # The flat norm and unique zero coupling of the separated intervals -/

open MeasureTheory Set
open scoped ENNReal

namespace MathLibrary.GeometricMeasureTheory

private theorem unit_interval_integral_of_constant_values {f : ℝ → ℝ} {a c : ℝ}
    (h : ∀ x ∈ Icc a (a + 1), f x = c) :
    (∫ x in Icc a (a + 1), f x) = c := by
  calc
    _ = ∫ _ in Icc a (a + 1), c := setIntegral_congr_fun measurableSet_Icc h
    _ = _ := by
      rw [integral_const, measureReal_restrict_apply_univ, Real.volume_real_Icc_of_le (by linarith),
        smul_eq_mul]
      ring

/-- A smooth test takes both extreme values on the full supports,
giving a sharp lower bound for every real-line filling.

Math Workspace anchor: h-f67490b2eaa34a72
-/
theorem separated_interval_flat_norm_eq_three {a scale : ℝ} (hscale : 0 < scale)
    (hgap : 1 + 2 / scale < a) :
    realScaledFlatNorm scale (realSignedMeasureCurrent (separatedIntervalSource a)) = 3 := by
  have ha : 1 < a := by linarith [div_pos (by norm_num : (0 : ℝ) < 2) hscale]
  refine le_antisymm (separated_interval_flat_norm_le_three ha) ?_
  obtain ⟨f, hSmooth, hCompact, hUnit, hSlope, hPlus, hMinus⟩ :=
    exists_smooth_real_flat_test_for_separated_intervals hscale hgap
  let φ : RealLineCurrentTest := ⟨f, hSmooth, hCompact, subset_univ _⟩
  have hPositive : (∫ x in Icc (0 : ℝ) 1, f x) = 1 := by
    simpa only [zero_add] using
      (unit_interval_integral_of_constant_values (a := 0) (by simpa only [zero_add] using hPlus))
  have hNegative : (∫ x in Icc a (a + 1), f x) = -1 :=
    unit_interval_integral_of_constant_values hMinus
  have hPair : realSignedMeasureCurrent (separatedIntervalSource a) φ = 3 := by
    rw [separated_interval_source_current_apply ha]
    change 2 * (∫ x in Icc (0 : ℝ) 1, f x) - ∫ x in Icc a (a + 1), f x = 3
    rw [hPositive, hNegative]
    norm_num
  have hLower := ofReal_abs_real_current_apply_le_scaled_flat_norm hscale
    (realSignedMeasureCurrent (separatedIntervalSource a)) φ hUnit hSlope
  rw [hPair] at hLower
  norm_num at hLower
  exact hLower

/-- The zero plan is the only admissible partial coupling whose cost equals the actual flat norm.

Math Workspace anchor: h-265c0082b383a23f
-/
theorem separated_interval_only_zero_coupling_attains_flat_norm {a scale : ℝ} {π : Measure (ℝ × ℝ)}
    (hscale : 0 < scale) (hgap : 1 + 2 / scale < a) (hπ : IsSeparatedIntervalPartialCoupling a π) :
    ENNReal.ofReal (separatedIntervalCouplingCost scale a π) =
      realScaledFlatNorm scale (realSignedMeasureCurrent (separatedIntervalSource a)) ↔ π = 0 := by
  rw [separated_interval_flat_norm_eq_three hscale hgap, ENNReal.ofReal_eq_ofNat]
  exact separated_interval_cost_eq_three_iff hscale hgap hπ

end MathLibrary.GeometricMeasureTheory
