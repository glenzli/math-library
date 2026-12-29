import MathLibrary.GeometricMeasureTheory.ParabolaArc.ParabolaLocalMeasure
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

open MeasureTheory Set

namespace MathLibrary.GeometricMeasureTheory

noncomputable section

theorem continuous_parabolaSpeed : Continuous parabolaSpeed := by
  unfold parabolaSpeed
  exact Real.continuous_sqrt.comp (by fun_prop)

private theorem hasDerivAt_parabolaSpeed (t : ℝ) :
    HasDerivAt parabolaSpeed (4*t / parabolaSpeed t) t := by
  have h : HasDerivAt (fun x : ℝ => 1 + 4*x^2) (8*t) t := by
    convert (hasDerivAt_const t (1 : ℝ)).add (((hasDerivAt_id t).pow 2).const_mul 4) using 1
    simp only [id_eq]
    ring
  have hs : HasDerivAt parabolaSpeed (8*t / (2*parabolaSpeed t)) t :=
    h.sqrt (by positivity)
  have hcalc : 8*t / (2*parabolaSpeed t) = 4*t / parabolaSpeed t := by
    field_simp [(parabolaSpeed_pos t).ne']
    ring
  rwa [hcalc] at hs

/-- The elementary primitive given in the calculation of the parabola's length. -/
def parabolaPrimitive (t : ℝ) : ℝ :=
  t * parabolaSpeed t / 2 + Real.log (2*t + parabolaSpeed t) / 4

/-- The displayed primitive has derivative equal to the arc speed on the
nonnegative real axis.

Math Workspace anchor: h-32631a7bbb3306e5
-/
theorem hasDerivAt_parabolaPrimitive {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt parabolaPrimitive (parabolaSpeed t) t := by
  have hw := hasDerivAt_parabolaSpeed t
  have hFirst := ((hasDerivAt_id t).mul hw).div_const 2
  have ht2 : HasDerivAt (fun x : ℝ => 2*x) 2 t := by
    simpa only [id_eq, mul_one] using (hasDerivAt_id t).const_mul 2
  have hArg := ht2.add hw
  have hPos := parabolaSpeed_pos t
  have hArgPos : 0 < 2*t + parabolaSpeed t := by positivity
  have hSecond := (hArg.log hArgPos.ne').div_const 4
  have hderiv : HasDerivAt parabolaPrimitive
      ((1*parabolaSpeed t + t * (4*t / parabolaSpeed t)) / 2 +
        ((2 + 4*t / parabolaSpeed t) / (2*t + parabolaSpeed t)) / 4) t := by
    simpa only [parabolaPrimitive, id_eq] using hFirst.add hSecond
  have hquot : (2+4*t/parabolaSpeed t)/(2*t+parabolaSpeed t) = 2/parabolaSpeed t := by
    field_simp [hPos.ne', hArgPos.ne']
    ring
  have hwSq : parabolaSpeed t ^ 2 = 1 + 4*t^2 := by
    exact Real.sq_sqrt (by positivity)
  have hcalc :
      (1*parabolaSpeed t + t * (4*t / parabolaSpeed t)) / 2 + (2/parabolaSpeed t) / 4 =
        parabolaSpeed t := by
    field_simp [hPos.ne']
    nlinarith only [hwSq]
  rwa [hquot, hcalc] at hderiv

/-- The exact value of the speed integral along the unit-parameter parabola.

Math Workspace anchor: h-32631a7bbb3306e5
-/
theorem integral_parabolaSpeed_unit :
    (∫ t in (0 : ℝ)..1, parabolaSpeed t) =
      Real.sqrt 5 / 2 + Real.log (2 + Real.sqrt 5) / 4 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := parabolaPrimitive) (f' := parabolaSpeed) (fun t ht => ?_)
    (continuous_parabolaSpeed.intervalIntegrable _ _)]
  · norm_num [parabolaPrimitive, parabolaSpeed]
  · rw [uIcc_of_le (show (0 : ℝ) ≤ 1 by norm_num)] at ht
    exact hasDerivAt_parabolaPrimitive ht.1

end

end MathLibrary.GeometricMeasureTheory
