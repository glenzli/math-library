import Mathlib.MeasureTheory.Measure.Hausdorff

namespace MathLibrary.GeometricMeasureTheory

open Set Metric MeasureTheory
open scoped ENNReal

/-- The two intervals in the exercise have positive separation and total length three.

Math Workspace anchor: h-91f8ade75318c0d1
-/
theorem hausdorff_one_of_two_separated_unit_example :
    μH[1] (Icc (0 : ℝ) 1 ∪ Icc 2 4) = 3 := by
  have hSep : Metric.AreSeparated (Icc (0 : ℝ) 1) (Icc 2 4) := by
    refine ⟨1, one_ne_zero, ?_⟩
    intro x hx y hy
    have hxy : x ≤ y := by linarith only [hx.2, hy.1]
    have hGap : (1 : ℝ) ≤ y - x := by linarith only [hx.2, hy.1]
    rw [edist_dist, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hxy), neg_sub]
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hGap
  have hAdd : μH[1] (Icc (0 : ℝ) 1 ∪ Icc 2 4) =
      μH[1] (Icc (0 : ℝ) 1) + μH[1] (Icc (2 : ℝ) 4) := by
    simp only [Measure.hausdorffMeasure, ← OuterMeasure.coe_mkMetric]
    exact (OuterMeasure.mkMetric'_isMetric _) _ _ hSep
  rw [hAdd, hausdorffMeasure_real, Real.volume_Icc, Real.volume_Icc]
  norm_num

end MathLibrary.GeometricMeasureTheory
