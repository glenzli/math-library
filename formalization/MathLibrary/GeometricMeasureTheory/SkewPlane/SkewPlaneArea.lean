import MathLibrary.GeometricMeasureTheory.SkewPlane.SkewPlaneGram
import MathLibrary.GeometricMeasureTheory.LinearHausdorffArea.NormalizedLinearArea

namespace MathLibrary.GeometricMeasureTheory

open MathLibrary.Analysis MeasureTheory
open scoped ENNReal

/-- The textbook's unit-cube-normalized Hausdorff area of the actual skew
parallelogram over the closed parameter rectangle.

Math Workspace anchor: h-e703d96158efc5c9
-/
theorem skewPlane_normalized_area :
    normalizedHausdorffMeasure 2 (skewPlaneParametrization '' skewPlaneParameterRectangle) =
      ENNReal.ofReal (6 * Real.sqrt 35) := by
  have hArea := normalizedHausdorffMeasure_image_linear_full_rank
    skewPlaneParametrization skewPlane_injective skewPlaneParameterRectangle
  rw [hArea.2, skewPlane_gram_det_jacobian.2, skewPlaneParameterRectangle_volume,
    ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 6), ENNReal.ofReal_ofNat, mul_comm]

end MathLibrary.GeometricMeasureTheory
