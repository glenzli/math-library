import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous

namespace MathLibrary.Analysis

open Set MeasureTheory
open scoped NNReal Interval

/-- The nonnegative inverse of cubic on the unit interval. -/
noncomputable def inverseCube (x : ℝ) : ℝ := x ^ (1 / 3 : ℝ)

theorem inverseCube_mapsTo_unit : MapsTo inverseCube (Icc 0 1) (Icc 0 1) :=
  fun _ hx => ⟨Real.rpow_nonneg hx.1 _, Real.rpow_le_one hx.1 hx.2 (by norm_num)⟩

theorem inverseCube_cubic {x : ℝ} (hx : 0 ≤ x) : inverseCube (x ^ 3) = x := by
  unfold inverseCube
  rw [← Real.rpow_natCast x 3, ← Real.rpow_mul hx]
  norm_num

theorem cubic_inverseCube {x : ℝ} (hx : 0 ≤ x) : inverseCube x ^ 3 = x := by
  rw [← Real.rpow_natCast (inverseCube x) 3]
  unfold inverseCube
  rw [← Real.rpow_mul hx]
  norm_num

theorem deriv_inverseCube_of_pos {x : ℝ} (hx : 0 < x) :
    deriv inverseCube x = 1 / (3 * x ^ (2 / 3 : ℝ)) := by
  unfold inverseCube
  rw [Real.deriv_rpow_const, show (1 / 3 : ℝ) - 1 = -(2 / 3) by norm_num, Real.rpow_neg hx.le]
  field_simp [(Real.rpow_pos_of_pos hx (2 / 3 : ℝ)).ne']

/-- Math Workspace anchor: h-d72f8af3be22eb39
-/
theorem integral_inverseCube_density (a b : ℝ) :
    (∫ x in a..b, (1 / 3 : ℝ) * x ^ (-(2 / 3) : ℝ)) = inverseCube b - inverseCube a := by
  rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by norm_num))]
  rw [show (-(2 / 3) : ℝ) + 1 = 1 / 3 by norm_num]
  unfold inverseCube
  ring

/-- Math Workspace anchor: h-d72f8af3be22eb39
-/
theorem absolutelyContinuousOnInterval_inverseCube : AbsolutelyContinuousOnInterval inverseCube 0 1 := by
  have hInt : IntervalIntegrable (fun x : ℝ => (1 / 3 : ℝ) * x ^ (-(2 / 3) : ℝ)) volume 0 1 :=
    (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1) (by norm_num)).const_mul _
  have hRep : (fun x : ℝ => ∫ t in 0..x, (1 / 3 : ℝ) * t ^ (-(2 / 3) : ℝ)) = inverseCube := by
    funext x
    rw [integral_inverseCube_density]
    unfold inverseCube
    rw [Real.zero_rpow (by norm_num : (1 / 3 : ℝ) ≠ 0), sub_zero]
  rw [← hRep]
  exact hInt.absolutelyContinuousOnInterval_intervalIntegral (by norm_num [uIcc_of_le])

/-- Math Workspace anchor: h-d72f8af3be22eb39
-/
theorem inverseCube_not_lipschitzOn_unit : ¬ ∃ K : ℝ≥0, LipschitzOnWith K inverseCube (Icc 0 1) := by
  rintro ⟨K, hK⟩
  let t : ℝ := ((K : ℝ) + 1)⁻¹
  have hK₀ : 0 ≤ (K : ℝ) := K.property
  have hBase : 0 < (K : ℝ) + 1 := by linarith
  have ht : 0 < t := inv_pos.mpr hBase
  have hUnit : t ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have htPow : 0 ≤ t ^ 3 := pow_nonneg ht.le _
  have hPow₁ : t ^ 3 ≤ 1 := by simpa using pow_le_pow_left₀ ht.le hUnit 3
  have hDist := hK.dist_le_mul (t ^ 3) ⟨htPow, hPow₁⟩ 0 ⟨by norm_num, by norm_num⟩
  have hZero : inverseCube 0 = 0 := Real.zero_rpow (by norm_num)
  rw [inverseCube_cubic ht.le, hZero, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero,
    abs_of_nonneg ht.le, abs_of_nonneg htPow] at hDist
  have hPow₂ : t ^ 3 ≤ t ^ 2 := by
    calc
      t ^ 3 = t ^ 2 * t := by ring
      _ ≤ t ^ 2 * 1 := mul_le_mul_of_nonneg_left hUnit (sq_nonneg _)
      _ = t ^ 2 := mul_one _
  have hBound : t ≤ (K : ℝ) * t ^ 2 := hDist.trans (mul_le_mul_of_nonneg_left hPow₂ hK₀)
  have hBound' : 1 * t ≤ ((K : ℝ) * t) * t := by simpa only [one_mul, pow_two, mul_assoc] using hBound
  have hOne : 1 ≤ (K : ℝ) * t := le_of_mul_le_mul_right hBound' ht
  have hExact : ((K : ℝ) + 1) * t = 1 := mul_inv_cancel₀ hBase.ne'
  nlinarith

end MathLibrary.Analysis
