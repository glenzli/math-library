import MathLibrary.GeometricMeasureTheory.CodimensionTwoGraphs.CodimensionTwoGraphGram
import MathLibrary.GeometricMeasureTheory.LinearHausdorffArea.NormalizedLinearArea

namespace MathLibrary.GeometricMeasureTheory

open MathLibrary.Analysis MeasureTheory
open scoped ENNReal

/-- The genuine graph over the closed Euclidean unit square, in the original
four-dimensional ambient space.

Math Workspace anchor: h-060fe7ddb05b4329
-/
def codimensionTwoGraphSet : Set (EuclideanSpace ℝ (Fin 4)) :=
  codimensionTwoGraph '' euclideanUnitCube 2

/-- The textbook's normalized two-dimensional Hausdorff area of the true graph
above the unit square is the square root of seventeen.

Math Workspace anchor: h-060fe7ddb05b4329
-/
theorem codimensionTwoGraph_normalized_area :
    normalizedHausdorffMeasure 2 codimensionTwoGraphSet = ENNReal.ofReal (Real.sqrt 17) := by
  have hInj : Function.Injective codimensionTwoGraph := by
    apply (rectangular_gram_jacobian_pos_iff codimensionTwoGraph).1
    rw [codimensionTwoGraph_det_jacobian.2]
    positivity
  have hArea := normalizedHausdorffMeasure_image_linear_full_rank codimensionTwoGraph hInj (euclideanUnitCube 2)
  rw [codimensionTwoGraphSet, hArea.2, codimensionTwoGraph_det_jacobian.2, euclideanUnitCube_volume, mul_one]

end MathLibrary.GeometricMeasureTheory
