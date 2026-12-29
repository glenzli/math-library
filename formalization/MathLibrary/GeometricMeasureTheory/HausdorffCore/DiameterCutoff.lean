import Mathlib.MeasureTheory.Measure.Hausdorff

namespace MathLibrary.GeometricMeasureTheory

open Metric MeasureTheory Set
open scoped ENNReal

local notation "pre" => OuterMeasure.mkMetric'.pre

/-- If every cross-distance exceeds the cutoff, each admissible set can meet at most one side. -/
theorem diameter_cutoff_union_of_separated {X : Type*} [EMetricSpace X]
    (cost : Set X → ℝ≥0∞) {r : ℝ≥0∞} {E F : Set X}
    (hFar : ∀ x ∈ E, ∀ y ∈ F, r < edist x y) :
    pre cost r (E ∪ F) = pre cost r E + pre cost r F := by
  refine OuterMeasure.boundedBy_union_of_top_of_nonempty_inter ?_
  rintro U ⟨x, hx, hxU⟩ ⟨y, hy, hyU⟩
  have hLarge := (hFar x hx y hy).trans_le (edist_le_ediam_of_mem hxU hyU)
  exact iInf_eq_top.2 fun hU => (hLarge.not_ge hU).elim

end MathLibrary.GeometricMeasureTheory
