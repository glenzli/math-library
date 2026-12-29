import Mathlib.MeasureTheory.Measure.Hausdorff

open Metric MeasureTheory Set
open scoped ENNReal

namespace MathLibrary.GeometricMeasureTheory

/-- Hausdorff content with the actual diameter-power cost and no diameter cutoff.
-/
noncomputable def hausdorffContent {X : Type*} [EMetricSpace X] (s : ℝ) : OuterMeasure X :=
  OuterMeasure.mkMetric'.pre (fun U : Set X => ediam U ^ s) ⊤

/-- Without the cutoff the content is bounded by ordinary Hausdorff measure.
-/
theorem hausdorffContent_le_hausdorffMeasure {X : Type*} [EMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (s : ℝ) (E : Set X) : hausdorffContent s E ≤ μH[s] E := by
  rw [Measure.hausdorffMeasure, ← OuterMeasure.coe_mkMetric]
  exact (le_iSup₂_of_le (⊤ : ℝ≥0∞) (by simp : (0 : ℝ≥0∞) < ⊤) le_rfl :
    hausdorffContent s ≤ (OuterMeasure.mkMetric fun r : ℝ≥0∞ => r ^ s)) E

end MathLibrary.GeometricMeasureTheory
