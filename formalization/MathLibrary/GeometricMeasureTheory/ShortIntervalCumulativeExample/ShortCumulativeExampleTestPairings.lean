import MathLibrary.GeometricMeasureTheory.ShortIntervalCumulativeExample.ShortCumulativeExampleTests
import MathLibrary.GeometricMeasureTheory.ShortIntervalCumulativeExample.ShortIntervalCumulativeExampleMeasures

/-! # The two tests evaluated against the actual signed measures -/

noncomputable section

namespace MathLibrary.GeometricMeasureTheory

/-- The original Lipschitz test has action one against the actual short
signed source, evaluated by its Jordan measures. -/
theorem short_cumulative_example_lipschitz_action :
    bvSignedTestIntegral shortCumulativeExampleSource shortCumulativeExampleTest = 1 := by
  rw [short_cumulative_example_test_integral]
  exact short_cumulative_example_test_atomic_value

/-- The long signed source has an actual smooth compactly supported test
of value two satisfying the amplitude and derivative bounds. -/
theorem exists_long_cumulative_example_signed_test :
    ∃ φ : RealLineCurrentTest, (∀ x, |φ x| ≤ 1) ∧
      (∀ x, |deriv (φ : ℝ → ℝ) x| ≤ 1) ∧ φ 0 = 1 ∧ φ 10 = -1 ∧
      bvSignedTestIntegral longCumulativeExampleSource (φ : ℝ → ℝ) = 2 := by
  obtain ⟨φ, hAmp, hD, h0, h10, _⟩ := exists_long_cumulative_example_smooth_test
  refine ⟨φ, hAmp, hD, h0, h10, ?_⟩
  rw [long_cumulative_example_test_integral]
  rw [h0, h10]
  norm_num

end MathLibrary.GeometricMeasureTheory
