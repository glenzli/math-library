import MathLibrary.GeometricMeasureTheory.SteinerSquareStar.SteinerSquareStar
import MathLibrary.GeometricMeasureTheory.SteinerSquareJunction.SteinerSquareJunctionAngles

namespace MathLibrary.GeometricMeasureTheory

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- The textbook's five-edge construction has two distinct junctions and is
strictly shorter than every four-edge network with a single common junction.
Its cost here is the sum of the five actual Euclidean edge lengths.

Math Workspace anchor: h-133be81ced2257ad
-/
theorem steiner_square_construction_strictly_shorter_than_star (x : Plane) :
    SteinerSquare.q ≠ SteinerSquare.s ∧
      SteinerSquare.constructionLength = Real.sqrt 2 + Real.sqrt 6 ∧
      SteinerSquare.constructionLength < steiner_square_star_length x := by
  refine ⟨?_, SteinerSquare.constructionLength_eq,
    SteinerSquare.constructionLength_lt_cross.trans_le (steiner_square_star_length_lower x)⟩
  intro h
  exact SteinerSquare.junction_displacements_ne_zero.1 (by rw [h, sub_self])

end MathLibrary.GeometricMeasureTheory
