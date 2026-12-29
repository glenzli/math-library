import MathLibrary.GeometricMeasureTheory.HalfOpenGrids.HalfOpenGrid

namespace MathLibrary.GeometricMeasureTheory

open Set

/-- The empty set meets no grid cell.

Math Workspace anchor: h-584bdf1aea9cf261
-/
@[simp] theorem occupiedGridIndices_empty {d : ℕ} (δ : ℝ) :
    occupiedGridIndices δ (∅ : Set (EuclideanSpace ℝ (Fin d))) = ∅ := by
  ext k
  simp [occupiedGridIndices]

/-- There are zero occupied cells for the empty set.

Math Workspace anchor: h-584bdf1aea9cf261
-/
@[simp] theorem gridCoverCount_empty {d : ℕ} (δ : ℝ) :
    gridCoverCount δ (∅ : Set (EuclideanSpace ℝ (Fin d))) = 0 := by
  simp [gridCoverCount]

end MathLibrary.GeometricMeasureTheory
