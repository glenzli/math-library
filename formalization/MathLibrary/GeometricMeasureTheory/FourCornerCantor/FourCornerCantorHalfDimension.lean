import MathLibrary.GeometricMeasureTheory.FourCornerCantor.FourCornerCantorCode
import MathLibrary.GeometricMeasureTheory.FourCornerCantor.FourCornerCantorHalfCover

/-! # The half-dimensional measure of the actual base-four Cantor set -/

open MeasureTheory Metric Set
open scoped ENNReal

namespace MathLibrary.GeometricMeasureTheory

/-- The closed quarter-retention cylinders at each generation cover the
literal set of base-four digit sums. -/
theorem four_corner_cantor_half_level_cover (n : ℕ) :
    fourCornerCantorSet ⊆ ⋃ w : Fin n → Bool, retentionCantorInterval (1 / 4 : ℝ) (List.ofFn w) := by
  rw [four_corner_cantor_set_eq_retention, ← retentionCantorLevel_eq_iUnion]
  exact retentionCantorSet_subset_level (1 / 4 : ℝ) n

/-- The Hausdorff dimension of the genuine base-four Cantor set is one half.

Math Workspace anchor: h-56eee33f62531673
-/
theorem four_corner_cantor_dimH_eq_half :
    dimH fourCornerCantorSet = (1 / 2 : ℝ≥0∞) := by
  have hdim : dimH (retentionCantorSet (1 / 4 : ℝ)) =
      ENNReal.ofReal (retentionCantorExponent (1 / 4 : ℝ)) :=
    dimH_retentionCantorSet (by norm_num) (by norm_num)
  rw [four_corner_cantor_set_eq_retention, hdim, quarter_retention_exponent]
  rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2), ENNReal.ofReal_one]
  norm_num

/-- The actual base-four set has half-dimensional Hausdorff measure at least one sixth.

Math Workspace anchor: h-0210213bd0832043
-/
theorem four_corner_cantor_half_measure_lower :
    (1 / 6 : ℝ≥0∞) ≤ (Measure.hausdorffMeasure (1 / 2 : ℝ)) fourCornerCantorSet := by
  rw [four_corner_cantor_set_eq_retention]
  exact (show (1 / 6 : ℝ≥0∞) ≤ 1 / 2 by norm_num).trans quarter_retention_half_measure_lower

end MathLibrary.GeometricMeasureTheory
