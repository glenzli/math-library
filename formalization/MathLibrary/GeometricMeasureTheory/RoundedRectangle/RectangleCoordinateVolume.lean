import MathLibrary.GeometricMeasureTheory.RoundedRectangle.RoundedRectangleGeometry
import MathLibrary.GeometricMeasureTheory.OpenSetBrunnMinkowski.EuclideanMinkowskiCoordinates
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace MathLibrary.GeometricMeasureTheory

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- The measure of Cartesian coordinate strips under the standard
Euclidean coordinates is the product of their one-dimensional measures. -/
theorem volume_rectangle_coordinates (S T : Set ℝ) :
    (volume : Measure Plane) {x | x 0 ∈ S ∧ x 1 ∈ T} = volume S * volume T := by
  have h : (WithLp.ofLp : Plane → Fin 2 → ℝ) '' {x | x 0 ∈ S ∧ x 1 ∈ T} =
      univ.pi ![S, T] := by
    ext x
    constructor
    · rintro ⟨p, hp, rfl⟩
      apply mem_pi.2
      intro i _
      fin_cases i
      · exact hp.1
      · exact hp.2
    · intro hx
      exact ⟨WithLp.toLp 2 x, ⟨mem_pi.1 hx 0 (mem_univ _), mem_pi.1 hx 1 (mem_univ _)⟩, rfl⟩
  rw [← minkowski_euclidean_coordinates_volume, h, volume_pi_pi, Fin.prod_univ_two]
  rfl

end MathLibrary.GeometricMeasureTheory
