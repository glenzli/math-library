import MathLibrary.Analysis.DyadicPoweredPeaks.TrianglePeakShape
import MathLibrary.Analysis.PiecewiseIntervalComposition.PiecewiseMonotoneComposition
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

namespace MathLibrary.Analysis

open Filter MeasureTheory Set
open scoped Interval

noncomputable def rpowTrianglePeak (a b H α x : ℝ) : ℝ := H * trianglePeak a b x ^ α

private theorem trianglePeak_left {a b x : ℝ} (hab : a < b) (hx : x ≤ (a + b) / 2) :
    trianglePeak a b x = max 0 ((x - a) / ((b - a) / 2)) := by
  rw [trianglePeak, min_eq_left ((div_le_div_iff_of_pos_right (by linarith)).2 (by linarith))]

private theorem trianglePeak_right {a b x : ℝ} (hab : a < b) (hx : (a + b) / 2 ≤ x) :
    trianglePeak a b x = max 0 ((b - x) / ((b - a) / 2)) := by
  rw [trianglePeak, min_eq_right ((div_le_div_iff_of_pos_right (by linarith)).2 (by linarith))]

private theorem trianglePeak_monotoneOn {a b c : ℝ} (hab : a < b) :
    MonotoneOn (trianglePeak a b) (Icc c ((a + b) / 2)) := by
  intro x hx y hy hxy
  rw [trianglePeak_left hab hx.2, trianglePeak_left hab hy.2]
  exact max_le_max le_rfl ((div_le_div_iff_of_pos_right (by linarith)).2 (by linarith))

private theorem trianglePeak_antitoneOn {a b d : ℝ} (hab : a < b) :
    AntitoneOn (trianglePeak a b) (Icc ((a + b) / 2) d) := by
  intro x hx y hy hxy
  rw [trianglePeak_right hab hx.1, trianglePeak_right hab hy.1]
  exact max_le_max le_rfl ((div_le_div_iff_of_pos_right (by linarith)).2 (by linarith))

private theorem trianglePeak_lipschitzWith {a b : ℝ} (hab : a < b) :
    LipschitzWith (Real.toNNReal (1 / ((b - a) / 2))) (trianglePeak a b) := by
  let w := (b - a) / 2
  have hw : 0 < w := by dsimp [w]; linarith
  have hL : LipschitzWith (Real.toNNReal (1 / w)) (fun x : ℝ => (x - a) / w) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (by positivity),
      show (x - a) / w - (y - a) / w = (x - y) / w by ring,
      abs_div, abs_of_pos hw]
    exact le_of_eq (by ring)
  have hR : LipschitzWith (Real.toNNReal (1 / w)) (fun x : ℝ => (b - x) / w) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (by positivity),
      show (b - x) / w - (b - y) / w = (y - x) / w by ring,
      abs_div, abs_sub_comm y x, abs_of_pos hw]
    exact le_of_eq (by ring)
  simpa only [max_self] using (hL.min hR).const_max 0

theorem rpowTrianglePeak_eq_zero_of_left {a b H α x : ℝ}
    (hab : a < b) (hα : 0 < α) (hx : x ≤ a) : rpowTrianglePeak a b H α x = 0 := by
  rw [rpowTrianglePeak, trianglePeak_eq_zero_of_le_left hab hx, Real.zero_rpow hα.ne', mul_zero]

theorem rpowTrianglePeak_eq_zero_of_right {a b H α x : ℝ}
    (hab : a < b) (hα : 0 < α) (hx : b ≤ x) : rpowTrianglePeak a b H α x = 0 := by
  rw [rpowTrianglePeak, trianglePeak_eq_zero_of_right_le hab hx, Real.zero_rpow hα.ne', mul_zero]

theorem rpowTrianglePeak_midpoint {a b H α : ℝ} (hab : a < b) :
    rpowTrianglePeak a b H α ((a + b) / 2) = H := by
  rw [rpowTrianglePeak, trianglePeak_midpoint hab, Real.one_rpow, mul_one]

/-- Positive real powers on the nonnegative unit interval have an integrable derivative. -/
theorem absolutelyContinuousOnInterval_pos_rpow_unit {α : ℝ} (hα : 0 < α) :
    AbsolutelyContinuousOnInterval (fun x : ℝ => x ^ α) 0 1 := by
  have hs : -1 < α - 1 := by linarith
  have hInt : IntervalIntegrable (fun t : ℝ => α * t ^ (α - 1)) volume 0 1 :=
    (intervalIntegral.intervalIntegrable_rpow' hs).const_mul α
  refine (absolutelyContinuousOnInterval_and_ae_hasDerivAt_of_integral_increment zero_le_one hInt ?_).1
  intro x _
  rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl hs), sub_add_cancel,
    Real.zero_rpow hα.ne', sub_zero]
  field_simp [hα.ne']

private theorem rpowTrianglePeak_ac_halves {a b c d H α : ℝ}
    (hc : c ≤ a) (hab : a < b) (hd : b ≤ d) (hα : 0 < α) :
    AbsolutelyContinuousOnInterval (rpowTrianglePeak a b H α) c ((a + b) / 2) ∧
    AbsolutelyContinuousOnInterval (rpowTrianglePeak a b H α) ((a + b) / 2) d := by
  let m := (a + b) / 2
  have hcm : c ≤ m := by dsimp [m]; linarith
  have hmd : m ≤ d := by dsimp [m]; linarith
  have hG := absolutelyContinuousOnInterval_pos_rpow_unit hα
  have hGL : AbsolutelyContinuousOnInterval (fun t : ℝ => t ^ α) (trianglePeak a b c) (trianglePeak a b m) := by
    rwa [trianglePeak_eq_zero_of_le_left hab hc, trianglePeak_midpoint hab]
  have hGR : AbsolutelyContinuousOnInterval (fun t : ℝ => t ^ α) (trianglePeak a b d) (trianglePeak a b m) := by
    rwa [trianglePeak_eq_zero_of_right_le hab hd, trianglePeak_midpoint hab]
  have hLeft := absolutelyContinuousOnInterval_comp_hasDerivAt_ae_of_monotone hcm
    (trianglePeak_lipschitzWith hab).lipschitzOnWith.absolutelyContinuousOnInterval
    (trianglePeak_monotoneOn hab (c := c)) hGL
  have hRight := absolutelyContinuousOnInterval_comp_of_antitone hmd
    (trianglePeak_lipschitzWith hab).lipschitzOnWith.absolutelyContinuousOnInterval
    (trianglePeak_antitoneOn hab (d := d)) hGR
  exact ⟨hLeft.1.const_mul H, hRight.const_mul H⟩

theorem absolutelyContinuousOnInterval_rpowTrianglePeak {a b c d H α : ℝ}
    (hc : c ≤ a) (hab : a < b) (hd : b ≤ d) (hα : 0 < α) :
    AbsolutelyContinuousOnInterval (rpowTrianglePeak a b H α) c d := by
  obtain ⟨hL, hR⟩ := rpowTrianglePeak_ac_halves (H := H) hc hab hd hα
  exact absolutelyContinuousOnInterval_of_adjacent (by linarith) (by linarith) hL hR

private theorem integral_abs_deriv_eq_of_monotoneOn {f : ℝ → ℝ} {u v : ℝ}
    (huv : u ≤ v) (hMono : MonotoneOn f (Icc u v)) :
    (∫ x in u..v, |deriv f x|) = ∫ x in u..v, deriv f x := by
  apply intervalIntegral.integral_congr_ae
  rw [uIoc_of_le huv]
  have hAtom : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ v := by simp [ae_iff]
  filter_upwards [hAtom] with x hx hI
  rw [abs_of_nonneg]
  rw [← derivWithin_of_mem_nhds (Icc_mem_nhds hI.1 (lt_of_le_of_ne hI.2 hx))]
  exact hMono.derivWithin_nonneg

private theorem integral_abs_deriv_eq_of_antitoneOn {f : ℝ → ℝ} {u v : ℝ}
    (huv : u ≤ v) (hAnti : AntitoneOn f (Icc u v)) :
    (∫ x in u..v, |deriv f x|) = ∫ x in u..v, -deriv f x := by
  apply intervalIntegral.integral_congr_ae
  rw [uIoc_of_le huv]
  have hAtom : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ v := by simp [ae_iff]
  filter_upwards [hAtom] with x hx hI
  rw [abs_of_nonpos]
  rw [← derivWithin_of_mem_nhds (Icc_mem_nhds hI.1 (lt_of_le_of_ne hI.2 hx))]
  exact hAnti.derivWithin_nonpos

theorem integral_abs_deriv_rpowTrianglePeak {a b c d H α : ℝ}
    (hc : c ≤ a) (hab : a < b) (hd : b ≤ d) (hH : 0 ≤ H) (hα : 0 < α) :
    (∫ x in c..d, |deriv (rpowTrianglePeak a b H α) x|) = 2 * H := by
  let m := (a + b) / 2
  have hcm : c ≤ m := by dsimp [m]; linarith
  have hmd : m ≤ d := by dsimp [m]; linarith
  have hMono : MonotoneOn (rpowTrianglePeak a b H α) (Icc c m) := by
    intro x hx y hy hxy
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (trianglePeak_nonneg a b x)
      (trianglePeak_monotoneOn hab hx hy hxy) hα.le) hH
  have hAnti : AntitoneOn (rpowTrianglePeak a b H α) (Icc m d) := by
    intro x hx y hy hxy
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (trianglePeak_nonneg a b y)
      (trianglePeak_antitoneOn hab hx hy hxy) hα.le) hH
  obtain ⟨hL, hR⟩ := rpowTrianglePeak_ac_halves (H := H) hc hab hd hα
  have hIntL := hL.intervalIntegrable_deriv.abs
  have hIntR := hR.intervalIntegrable_deriv.abs
  rw [← intervalIntegral.integral_add_adjacent_intervals hIntL hIntR,
    integral_abs_deriv_eq_of_monotoneOn hcm hMono, integral_abs_deriv_eq_of_antitoneOn hmd hAnti,
    intervalIntegral.integral_neg, hL.integral_deriv_eq_sub, hR.integral_deriv_eq_sub,
    rpowTrianglePeak_eq_zero_of_left hab hα hc, rpowTrianglePeak_eq_zero_of_right hab hα hd,
    rpowTrianglePeak_midpoint hab]
  ring

end MathLibrary.Analysis
