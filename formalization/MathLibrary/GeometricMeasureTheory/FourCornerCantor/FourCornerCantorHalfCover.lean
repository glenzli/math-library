import MathLibrary.GeometricMeasureTheory.FourCornerCantor.FourCornerCantorMeasureLower

/-! # Half-dimensional covering cost of the quarter-retention Cantor set -/

open MeasureTheory Metric
open scoped ENNReal

namespace MathLibrary.GeometricMeasureTheory

/-- The closed cylinders at every generation give half-dimensional
covering cost one. -/
theorem four_corner_retention_half_cover_cost (n : ℕ) :
    (∑ w : Fin n → Bool,
        ediam (retentionCantorInterval (1 / 4 : ℝ) (List.ofFn w)) ^ (1 / 2 : ℝ)) = 1 := by
  have hScale := retention_rpow_exponent (a := (1 / 4 : ℝ)) (by norm_num) (by norm_num)
  rw [quarter_retention_exponent] at hScale
  rw [retentionCantor_level_cover_cost (by norm_num), hScale]
  norm_num

end MathLibrary.GeometricMeasureTheory
