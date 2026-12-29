import Mathlib.MeasureTheory.Measure.Hausdorff

open MeasureTheory Set
open scoped ENNReal

namespace MathLibrary.GeometricMeasureTheory

/-- A finite family of real closed segments meeting pairwise in at most one point
has one-dimensional Hausdorff measure equal to the sum of the endpoint distances.

Math Workspace anchor: h-184c346586d9a2bf
-/
theorem hausdorffMeasure_biUnion_segments {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] (J : Finset ι) (P Q : ι → E)
    (hinter : ∀ i ∈ J, ∀ j ∈ J, i ≠ j →
      (segment ℝ (P i) (Q i) ∩ segment ℝ (P j) (Q j)).Subsingleton) :
    μH[1] (⋃ i ∈ J, segment ℝ (P i) (Q i)) = ∑ i ∈ J, edist (P i) (Q i) := by
  letI : NoAtoms (μH[1] : Measure E) := Measure.noAtoms_hausdorff E zero_lt_one
  have hcompact (i : ι) : IsCompact (segment ℝ (P i) (Q i)) := by
    rw [segment_eq_image_lineMap]
    exact isCompact_Icc.image AffineMap.lineMap_continuous
  calc
    _ = ∑ i ∈ J, μH[1] (segment ℝ (P i) (Q i)) := by
      apply measure_biUnion_finset₀
      · intro i hi j hj hij
        exact (hinter i hi j hj hij).measure_zero μH[1]
      · exact fun i _ => (hcompact i).isClosed.measurableSet.nullMeasurableSet
    _ = _ := by simp only [MeasureTheory.hausdorffMeasure_segment]

end MathLibrary.GeometricMeasureTheory
