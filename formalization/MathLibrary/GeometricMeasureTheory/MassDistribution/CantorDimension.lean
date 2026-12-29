import MathLibrary.GeometricMeasureTheory.MassDistribution.LineMassDistribution
import MathLibrary.GeometricMeasureTheory.CantorCover.CantorCoverBounds
import MathLibrary.GeometricMeasureTheory.CantorIntervalMass.CantorIntervalMass

namespace MathLibrary.GeometricMeasureTheory

open Set MeasureTheory
open scoped ENNReal

/-- For the actual ternary Cantor set and unnormalized diameter cost, the critical
measure lies between one half and one and the dimension is the critical exponent.

Math Workspace anchor: h-79feb3a07273ec5c
-/
theorem cantor_critical_measure_bounds_and_dimension :
    (1 / 2 : ℝ≥0∞) ≤ μH[cantorCriticalExponent] cantorSet ∧
    μH[cantorCriticalExponent] cantorSet ≤ 1 ∧
    dimH cantorSet = ENNReal.ofReal (Real.log 2 / Real.log 3) := by
  have hInterval (a b : ℝ) (hab : a ≤ b) (hSmall : b - a ≤ 1) :
      dyadicCantorProbability (Icc a b) ≤
        ENNReal.ofReal 2 * ENNReal.ofReal (b - a) ^ cantorCriticalExponent := by
    rw [ENNReal.ofReal_rpow_of_nonneg (sub_nonneg.mpr hab) cantor_critical_exponent_pos.le,
      ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
    exact dyadicCantorProbability_Icc_le_two_mul_rpow hab hSmall
  obtain ⟨hMeasure, hDim⟩ :=
    line_mass_distribution_measure_and_dim dyadicCantorProbability_cantorSet
      (A := 2) (t := cantorCriticalExponent) (r₀ := 1) (by norm_num)
      cantor_critical_exponent_pos zero_lt_one hInterval
  refine ⟨?_, cantor_hausdorff_measure_critical_le_one,
    le_antisymm dimH_cantor_le_critical hDim⟩
  simpa [one_div] using hMeasure

end MathLibrary.GeometricMeasureTheory
