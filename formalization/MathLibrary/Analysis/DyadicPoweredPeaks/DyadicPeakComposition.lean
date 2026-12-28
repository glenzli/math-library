import MathLibrary.Analysis.DyadicPoweredPeaks.AdjacentPeakVariation
import MathLibrary.Analysis.DyadicPoweredPeaks.AbsolutelyContinuousDerivativeSeries
import MathLibrary.Analysis.DyadicPoweredPeaks.DyadicPeakGeometry
import MathLibrary.Analysis.DyadicPoweredPeaks.RpowTrianglePeak

namespace MathLibrary.Analysis

open Set MeasureTheory
open scoped Interval

/-- The composition of the textbook's dyadic peak train of heights `n⁻ᵖ` with `x ↦ x^α`
is absolutely continuous exactly when the powered peak heights are summable.

Math Workspace anchor: h-57e25d6bc835df98
-/
theorem absolutelyContinuousOnInterval_dyadicPeakTrain_rpow_iff
    (p : ℝ) {α : ℝ} (hα : 0 < α) :
    AbsolutelyContinuousOnInterval (fun x => dyadicPeakTrain p x ^ α) 0 1 ↔ 1 < p * α := by
  constructor
  · intro hAC
    have hSum := summable_peak_heights_of_absolutelyContinuousOnInterval
      (F := fun x => dyadicPeakTrain p x ^ α) (A := dyadicPeakHeight (p * α))
      dyadicPeak_interval_bounds (fun _ => rfl) dyadicPeak_mid_bounds
      (fun n => (dyadicPeakHeight_pos (p * α) n).le)
      (fun n => by simp only [dyadicPeakTrain_left, Real.zero_rpow hα.ne'])
      (fun n => by simp only [dyadicPeakTrain_midpoint, dyadicPeakHeight_rpow])
      (fun n => by simp only [dyadicPeakTrain_right, Real.zero_rpow hα.ne']) hAC
    exact (summable_dyadicPeakHeight_iff (p * α)).mp hSum
  · intro hP
    let u : ℕ → ℝ → ℝ := fun n => rpowTrianglePeak (dyadicPeakLeft n) (dyadicPeakRight n)
      (dyadicPeakHeight (p * α) n) α
    have hAC (n : ℕ) : AbsolutelyContinuousOnInterval (u n) 0 1 :=
      absolutelyContinuousOnInterval_rpowTrianglePeak (dyadicPeak_interval_bounds n).1
        (dyadicPeakLeft_lt_right n) (dyadicPeak_interval_bounds n).2.2 hα
    have hMass (n : ℕ) : (∫ x in (0 : ℝ)..1, |deriv (u n) x|) = 2 * dyadicPeakHeight (p * α) n :=
      integral_abs_deriv_rpowTrianglePeak (dyadicPeak_interval_bounds n).1
        (dyadicPeakLeft_lt_right n) (dyadicPeak_interval_bounds n).2.2 (dyadicPeakHeight_pos (p * α) n).le hα
    have hHeight : Summable (dyadicPeakHeight (p * α)) := (summable_dyadicPeakHeight_iff (p * α)).2 hP
    have hDeriv : Summable (fun n => ∫ x in (0 : ℝ)..1, |deriv (u n) x|) :=
      (hHeight.mul_left 2).congr (fun n => (hMass n).symm)
    have hInit : Summable (fun n => u n 0) := by
      simp only [u, rpowTrianglePeak_eq_zero_of_left (dyadicPeakLeft_lt_right _) hα
        (dyadicPeak_interval_bounds _).1, summable_zero]
    have hSum := (absolutelyContinuousOnInterval_tsum_of_summable_deriv_integrals
      zero_le_one hAC hDeriv hInit).1
    have hEq : (fun x => dyadicPeakTrain p x ^ α) = fun x => ∑' n, u n x :=
      funext fun x => dyadicPeakTrain_rpow_eq_tsum p hα x
    rwa [hEq]

/-- Before composition, the unpowered peak train itself is absolutely continuous when `p > 1`.

Math Workspace anchor: h-57e25d6bc835df98
-/
theorem absolutelyContinuousOnInterval_dyadicPeakTrain {p : ℝ} (hp : 1 < p) :
    AbsolutelyContinuousOnInterval (dyadicPeakTrain p) 0 1 := by
  have hp' : 1 < p * 1 := by simpa only [mul_one] using hp
  simpa only [Real.rpow_one] using
    (absolutelyContinuousOnInterval_dyadicPeakTrain_rpow_iff p zero_lt_one).2 hp'

end MathLibrary.Analysis
