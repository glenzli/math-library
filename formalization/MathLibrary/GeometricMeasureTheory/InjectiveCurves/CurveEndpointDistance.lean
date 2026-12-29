import MathLibrary.GeometricMeasureTheory.CurveVariation.CurveHausdorffImage
import Mathlib.Geometry.Euclidean.Volume.Measure

open MeasureTheory Set
open scoped ENNReal NNReal

namespace MathLibrary.GeometricMeasureTheory

/-- A continuous subarc projects by distance to its left endpoint onto every
value between zero and the distance to its right endpoint.

Math Workspace anchor: h-2937fa4732316d0d
-/
theorem Icc_zero_endpoint_distance_subset_dist_image {X : Type*} [MetricSpace X]
    (f : ℝ → X) {a b : ℝ} (hab : a ≤ b) (hf : ContinuousOn f (Icc a b)) :
    Icc 0 (dist (f b) (f a)) ⊆ (fun x => dist x (f a)) '' (f '' Icc a b) := by
  have hc : ContinuousOn (fun t => dist (f t) (f a)) (Icc a b) :=
    (LipschitzWith.dist_left (f a)).continuous.comp_continuousOn hf
  simpa only [dist_self, image_image, Function.comp_apply] using intermediate_value_Icc hab hc

/-- The actual metric length of the chord between the endpoints is bounded by
Hausdorff length of the subarc, without any injectivity assumption.

Math Workspace anchor: h-2937fa4732316d0d
-/
theorem edist_endpoints_le_hausdorffMeasure_image_Icc {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] (f : ℝ → X) {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) : edist (f b) (f a) ≤ μH[1] (f '' Icc a b) := by
  calc
    edist (f b) (f a) = μH[1] (Icc (0 : ℝ) (dist (f b) (f a))) := by
      rw [edist_dist, hausdorffMeasure_real, Real.volume_Icc, sub_zero]
    _ ≤ μH[1] ((fun x => dist x (f a)) '' (f '' Icc a b)) :=
      measure_mono (Icc_zero_endpoint_distance_subset_dist_image f hab hf)
    _ ≤ μH[1] (f '' Icc a b) := by
      simpa only [ENNReal.coe_one, ENNReal.one_rpow, one_mul] using
        (LipschitzWith.dist_left (f a)).hausdorffMeasure_image_le (d := 1) zero_le_one (f '' Icc a b)

/-- The measure form of the existing outer-measure comparison for the same
Hausdorff construction, using the canonical Borel structure. -/
theorem hausdorffMeasure_image_Icc_le_eVariationOn {X : Type*} [EMetricSpace X]
    [MeasurableSpace X] [BorelSpace X] (f : ℝ → X) {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) : μH[1] (f '' Icc a b) ≤ eVariationOn f (Icc a b) := by
  simpa only [Measure.hausdorffMeasure, ENNReal.rpow_one, ← OuterMeasure.coe_mkMetric, id_eq] using
    hausdorffOuterMeasure_image_Icc_le_eVariationOn f hab hf

end MathLibrary.GeometricMeasureTheory
