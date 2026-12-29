import MathLibrary.GeometricMeasureTheory.SmoothGraph.SmoothGraphRectifiability
import MathLibrary.GeometricMeasureTheory.LipschitzCurveArea.CurveAreaLineCoordinates

namespace MathLibrary.GeometricMeasureTheory

open MeasureTheory Metric Set
open scoped ENNReal

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Line" => EuclideanSpace ℝ (Fin 1)

/-- The Euclidean point with horizontal coordinate s and height h.

Math Workspace anchor: h-287260f56b12b052
-/
noncomputable def stackedSegmentPoint (h s : ℝ) : Plane :=
  EuclideanSpace.single 0 s + EuclideanSpace.single 1 h

/-- Math Workspace anchor: h-287260f56b12b052
-/
theorem stackedSegmentPoint_coordinates (h s : ℝ) :
    stackedSegmentPoint h s 0 = s ∧ stackedSegmentPoint h s 1 = h := by
  simp [stackedSegmentPoint]

/-- Math Workspace anchor: h-287260f56b12b052
-/
theorem isometry_stackedSegmentPoint (h : ℝ) : Isometry (stackedSegmentPoint h) := by
  apply Isometry.of_dist_eq
  intro s t
  rw [dist_eq_norm, stackedSegmentPoint, stackedSegmentPoint, add_sub_add_right_eq_sub,
    ← dist_eq_norm, PiLp.dist_single_same]

/-- Math Workspace anchor: h-287260f56b12b052
-/
theorem stackedSegmentPoint_dist_heights (h k s : ℝ) :
    dist (stackedSegmentPoint h s) (stackedSegmentPoint k s) = |h-k| := by
  rw [dist_eq_norm, stackedSegmentPoint, stackedSegmentPoint, add_sub_add_left_eq_sub,
    ← dist_eq_norm, PiLp.dist_single_same, Real.dist_eq]

/-- Index zero is the bottom segment, with positive index j at height 1/j.

Math Workspace anchor: h-287260f56b12b052
-/
noncomputable def stackedSegmentHeight (j : ℕ) : ℝ := if j = 0 then 0 else 1/(j : ℝ)

/-- Math Workspace anchor: h-287260f56b12b052
-/
def stackedHorizontalSegments : Set Plane :=
  ⋃ j : ℕ, stackedSegmentPoint (stackedSegmentHeight j) '' Icc (-1 : ℝ) 1

/-- This is the original bottom segment together with precisely the
positive reciprocal-height segments.

Math Workspace anchor: h-287260f56b12b052
-/
theorem stackedHorizontalSegments_eq_bottom_union :
    stackedHorizontalSegments =
      (stackedSegmentPoint 0 '' Icc (-1 : ℝ) 1) ∪
        ⋃ j : ℕ, stackedSegmentPoint (1/((j+1 : ℕ):ℝ)) '' Icc (-1 : ℝ) 1 := by
  ext z
  simp only [stackedHorizontalSegments, mem_iUnion, mem_union]
  constructor
  · rintro ⟨j, hz⟩
    rcases j with _ | j
    · exact Or.inl (by simpa [stackedSegmentHeight] using hz)
    · exact Or.inr ⟨j, by simpa [stackedSegmentHeight, Nat.succ_eq_add_one] using hz⟩
  · rintro (hz | ⟨j, hz⟩)
    · exact ⟨0, by simpa [stackedSegmentHeight] using hz⟩
    · exact ⟨j+1, by simpa [stackedSegmentHeight] using hz⟩

/-- Math Workspace anchor: h-287260f56b12b052
-/
theorem measurableSet_stackedHorizontalSegments : MeasurableSet stackedHorizontalSegments :=
  MeasurableSet.iUnion fun j => (isCompact_Icc.image (isometry_stackedSegmentPoint
    (stackedSegmentHeight j)).continuous).measurableSet

/-- Every constituent is an actual isometric line-segment chart, so the
union is countably one-rectifiable with an empty residual set.

Math Workspace anchor: h-287260f56b12b052
-/
theorem countablyEuclideanRectifiable_stackedHorizontalSegments :
    countablyEuclideanRectifiable 1 stackedHorizontalSegments := by
  let P : Set Line := euclideanLineCoordinate ⁻¹' Icc (-1 : ℝ) 1
  let g (j : ℕ) : Line → Plane := stackedSegmentPoint (stackedSegmentHeight j) ∘ euclideanLineCoordinate
  have hImage (j : ℕ) :
      g j '' P = stackedSegmentPoint (stackedSegmentHeight j) '' Icc (-1 : ℝ) 1 := by
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨euclideanLineCoordinate x, hx, rfl⟩
    · rintro ⟨s, hs, rfl⟩
      exact ⟨euclideanLineCoordinate.symm s, by simpa [P] using hs, by simp [g]⟩
  refine ⟨fun _ => P, g, fun _ => 1, ?_, ?_⟩
  · intro j
    exact ⟨euclideanLineCoordinate.continuous.measurable measurableSet_Icc,
      ((isometry_stackedSegmentPoint (stackedSegmentHeight j)).comp
        euclideanLineCoordinate.isometry).lipschitz.lipschitzOnWith⟩
  · simp_rw [hImage]
    rw [← stackedHorizontalSegments, diff_self, measure_empty]

end MathLibrary.GeometricMeasureTheory
