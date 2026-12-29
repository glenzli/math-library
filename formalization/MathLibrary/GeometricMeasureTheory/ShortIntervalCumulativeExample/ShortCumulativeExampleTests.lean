import MathLibrary.GeometricMeasureTheory.AtomicFlatUnitSegment.RealLineSegmentCurrent
import MathLibrary.GeometricMeasureTheory.SeparatedIntervalFlatNorm.SeparatedIntervalSmoothTest
import Mathlib.Analysis.Normed.Order.Lattice

/-! # The concrete short and long tests in example 35.3 -/

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff ENat Topology

namespace MathLibrary.GeometricMeasureTheory

/-- The exact Lipschitz function used for the short atomic example. -/
def shortCumulativeExampleTest (x : ℝ) : ℝ := min 1 |x - 1|

theorem short_cumulative_example_test_abs_le (x : ℝ) :
    |shortCumulativeExampleTest x| ≤ 1 := by
  have hNonneg : 0 ≤ shortCumulativeExampleTest x :=
    le_min zero_le_one (abs_nonneg _)
  rw [abs_of_nonneg hNonneg]
  exact min_le_left _ _

theorem short_cumulative_example_test_lipschitz :
    LipschitzWith 1 shortCumulativeExampleTest := by
  have hAbs : LipschitzWith 1 (fun x : ℝ => |x - 1|) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
    have hShift : x - 1 - (y - 1) = x - y := by ring
    simpa only [hShift] using norm_abs_sub_abs (x - 1) (y - 1)
  exact hAbs.const_min 1

theorem short_cumulative_example_test_atomic_value :
    (1 / 2 : ℝ) * shortCumulativeExampleTest 0 +
      (1 / 2 : ℝ) * shortCumulativeExampleTest 2 - shortCumulativeExampleTest 1 = 1 := by
  norm_num [shortCumulativeExampleTest, min_def]

/-- The actual Dirac currents at distance ten have a smooth compactly
supported test with exact opposite values and signed action two. -/
theorem exists_long_cumulative_example_smooth_test :
    ∃ φ : RealLineCurrentTest, (∀ x, |φ x| ≤ 1) ∧
      (∀ x, |deriv (φ : ℝ → ℝ) x| ≤ 1) ∧ φ 0 = 1 ∧ φ 10 = -1 ∧
      realSignedMeasureCurrent (realLineDiracSignedMeasure 0 - realLineDiracSignedMeasure 10) φ = 2 := by
  obtain ⟨f, hfSmooth, hfS, hfB, hfD, hLeft, hRight⟩ :=
    exists_smooth_real_flat_test_for_separated_intervals (a := 9) (scale := 1)
      (by norm_num) (by norm_num)
  let φ : RealLineCurrentTest := ⟨f, hfSmooth, hfS, subset_univ _⟩
  have h0 : φ 0 = 1 := hLeft 0 ⟨le_rfl, zero_le_one⟩
  have h10 : φ 10 = -1 := hRight 10 ⟨by norm_num, by norm_num⟩
  refine ⟨φ, hfB, hfD, h0, h10, ?_⟩
  rw [real_signed_measure_current_sub, ContinuousLinearMap.sub_apply]
  change realLinePointCurrent 0 φ - realLinePointCurrent 10 φ = 2
  rw [real_line_point_current_apply, real_line_point_current_apply, h0, h10]
  norm_num

end MathLibrary.GeometricMeasureTheory
