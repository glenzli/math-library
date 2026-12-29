import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # The one-dimensional weight in the Cartesian unit-ball moment -/

open MeasureTheory Set
open scoped Interval

namespace MathLibrary.GeometricMeasureTheory

private theorem bv_sqrt_pow_cross_section (m : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    (Real.sqrt u) ^ m = u ^ ((m : ℝ) / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hu]
  congr 1
  ring

private theorem bv_positive_ball_section_integral (m : ℕ) :
    (∫ t : ℝ in (0 : ℝ)..1, t * (Real.sqrt (1 - t ^ 2)) ^ m) =
      1 / ((m + 2 : ℕ) : ℝ) := by
  let d : ℝ := (m : ℝ) + 2
  let p : ℝ := d / 2
  let F (x : ℝ) : ℝ := -((1 - x ^ 2) ^ p) / d
  have hd : 0 < d := by dsimp [d]; positivity
  have hp : 1 ≤ p := by dsimp [p, d]; linarith only [Nat.cast_nonneg (α := ℝ) m]
  have hpExp : p - 1 = (m : ℝ) / 2 := by dsimp [p, d]; ring
  have hCont : Continuous (fun x : ℝ => x * (Real.sqrt (1 - x ^ 2)) ^ m) :=
    continuous_id.mul (((continuous_const.sub (continuous_id.pow 2)).sqrt).pow m)
  have hDerivative (x : ℝ) (hx : x ∈ [[(0 : ℝ), 1]]) :
      HasDerivAt F (x * (Real.sqrt (1 - x ^ 2)) ^ m) x := by
    rw [uIcc_of_le zero_le_one] at hx
    have hRad : 0 ≤ 1 - x ^ 2 := by
      have hSq := (sq_le_sq₀ hx.1 zero_le_one).2 hx.2
      linarith only [hSq]
    have hBase : HasDerivAt (fun t : ℝ => 1 - t ^ 2) (-(2 * x)) x := by
      simpa only [Nat.cast_ofNat, Nat.reduceSub, pow_one, zero_sub] using
        (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_pow 2 x)
    have hRaw : HasDerivAt F (-( -(2 * x) * p * (1 - x ^ 2) ^ (p - 1)) / d) x :=
      (hBase.rpow_const (Or.inr hp)).neg.div_const d
    have hValue : (-( -(2 * x) * p * (1 - x ^ 2) ^ (p - 1)) / d) =
        x * (Real.sqrt (1 - x ^ 2)) ^ m := by
      rw [bv_sqrt_pow_cross_section m hRad, hpExp]
      dsimp only [p]
      field_simp [hd.ne']
    exact hValue ▸ hRaw
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  calc
    _ = F 1 - F 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt hDerivative (hCont.intervalIntegrable _ _)
    _ = 1 / d := by
      dsimp only [F]
      norm_num [Real.zero_rpow hp0.ne', Real.one_rpow]
      ring
    _ = _ := by norm_num [d]

/-- The exact integral of the absolute first coordinate multiplied by the
unit-ball cross-section scaling factor. -/
theorem bv_ball_section_weight_integral (m : ℕ) :
    (∫ t in Ioo (-1 : ℝ) 1, |t| * (Real.sqrt (1 - t ^ 2)) ^ m) =
      2 / ((m + 2 : ℕ) : ℝ) := by
  let f (t : ℝ) := |t| * (Real.sqrt (1 - t ^ 2)) ^ m
  have hCont : Continuous f :=
    continuous_id.abs.mul (((continuous_const.sub (continuous_id.pow 2)).sqrt).pow m)
  have hEven (t : ℝ) : f (-t) = f t := by simp [f]
  have hNeg : (∫ t in (-1 : ℝ)..0, f t) = ∫ t in (0 : ℝ)..1, f t := by
    simpa only [hEven, neg_zero] using (intervalIntegral.integral_comp_neg (a := 0) (b := 1) f).symm
  have hPos : (∫ t in (0 : ℝ)..1, f t) = 1 / ((m + 2 : ℕ) : ℝ) := by
    calc
      _ = ∫ t in (0 : ℝ)..1, t * (Real.sqrt (1 - t ^ 2)) ^ m := by
        rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one]
        refine setIntegral_congr_fun measurableSet_Ioc (fun t ht => ?_)
        change |t| * (Real.sqrt (1 - t ^ 2)) ^ m = t * (Real.sqrt (1 - t ^ 2)) ^ m
        rw [abs_of_nonneg ht.1.le]
      _ = _ := bv_positive_ball_section_integral m
  change (∫ t in Ioo (-1 : ℝ) 1, f t) = _
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
    ← intervalIntegral.integral_add_adjacent_intervals (hCont.intervalIntegrable (-1) 0)
      (hCont.intervalIntegrable 0 1), hNeg, hPos]
  ring

end MathLibrary.GeometricMeasureTheory
