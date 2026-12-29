import MathLibrary.GeometricMeasureTheory.MassDistribution.LineMassDistribution
import MathLibrary.GeometricMeasureTheory.CantorCover.CantorCoverBounds
import MathLibrary.GeometricMeasureTheory.CantorSharpMass.CantorSharpMass

namespace MathLibrary.GeometricMeasureTheory

open Set MeasureTheory
open scoped ENNReal

/-- The unnormalized Hausdorff measure of the actual Cantor set is one at the
critical exponent, using the sharp bound for the textbook probability.

Math Workspace anchor: h-3a073c88389c4b7d
-/
theorem hausdorffMeasure_cantor_critical_eq_one :
    μH[cantorCriticalExponent] cantorSet = 1 := by
  refine le_antisymm cantor_hausdorff_measure_critical_le_one ?_
  have hInterval (a b : ℝ) (hab : a ≤ b) (_ : b - a ≤ 1) :
      dyadicCantorProbability (Icc a b) ≤
        ENNReal.ofReal 1 * ENNReal.ofReal (b - a) ^ cantorCriticalExponent := by
    rw [ENNReal.ofReal_one, one_mul,
      ENNReal.ofReal_rpow_of_nonneg (sub_nonneg.mpr hab) cantor_critical_exponent_pos.le]
    exact dyadicCantorProbability_Icc_le_rpow hab
  have hLower := (line_mass_distribution_measure_and_dim dyadicCantorProbability_cantorSet
    (A := 1) (t := cantorCriticalExponent) (r₀ := 1) zero_lt_one
    cantor_critical_exponent_pos zero_lt_one hInterval).1
  rw [ENNReal.ofReal_one, inv_one] at hLower
  exact hLower

end MathLibrary.GeometricMeasureTheory
