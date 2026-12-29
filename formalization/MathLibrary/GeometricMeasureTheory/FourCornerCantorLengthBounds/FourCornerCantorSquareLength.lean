import MathLibrary.GeometricMeasureTheory.FourCornerCantorLengthBounds.FourCornerCantorSquareCover
import MathLibrary.GeometricMeasureTheory.FourCornerCantorLengthBounds.FourCornerCantorSquareMass

/-! # Actual one-dimensional Hausdorff length of the four-corner Cantor dust -/

open MeasureTheory
open scoped ENNReal

namespace MathLibrary.GeometricMeasureTheory

/-- The quantitative lower and upper bounds for the actual four-corner Cantor dust.

Math Workspace anchor: h-07d4186aff16ae55
-/
theorem four_corner_cantor_dust_hausdorffMeasure_one_bounds :
    (1 / 100 : ℝ≥0∞) ≤ (Measure.hausdorffMeasure 1) fourCornerCantorDust ∧
      (Measure.hausdorffMeasure 1) fourCornerCantorDust ≤ ENNReal.ofReal (Real.sqrt 2) := by
  exact ⟨(show (1 / 100 : ℝ≥0∞) ≤ 1 / 8 by norm_num).trans
      four_corner_cantor_dust_hausdorffMeasure_lower,
    four_corner_cantor_dust_hausdorffMeasure_one_le⟩

end MathLibrary.GeometricMeasureTheory
