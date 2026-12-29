import MathLibrary.GeometricMeasureTheory.FourCornerCantorDust.FourCornerCantorDust
import MathLibrary.GeometricMeasureTheory.CantorProductDirections.CantorSquareGeometry
import MathLibrary.GeometricMeasureTheory.RieszProjection.PlanarScalarProjection
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Algebra.Order.Field.Pointwise

/-! # The actual orthogonal projection of the four-corner dust in slope 1/2 -/

open MeasureTheory Metric Set
open scoped Pointwise

noncomputable section

namespace MathLibrary.GeometricMeasureTheory

local notation "E" => EuclideanSpace ℝ (Fin 2)

private theorem sqrt_one_add_quarter :
    Real.sqrt (1 + (1 / 2 : ℝ) ^ 2) = Real.sqrt 5 / 2 := by
  rw [show 1 + (1 / 2 : ℝ) ^ 2 = 5 / 4 by norm_num,
    Real.sqrt_div (by norm_num : 0 ≤ (5 : ℝ))]
  rw [show Real.sqrt (4 : ℝ) = 2 by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]

/-- The actual unit direction for slope 1/2 has coordinates (2/√5, 1/√5). -/
theorem planeUnitDirection_arctan_half :
    planeUnitDirection (Real.arctan (1 / 2)) =
      euclideanPlaneOfPair (2 / Real.sqrt 5, 1 / Real.sqrt 5) := by
  apply PiLp.ext
  intro i
  fin_cases i
  · change Real.cos (Real.arctan (1 / 2)) = 2 / Real.sqrt 5
    rw [Real.cos_arctan, sqrt_one_add_quarter]
    field_simp [Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 5)]
  · change Real.sin (Real.arctan (1 / 2)) = 1 / Real.sqrt 5
    rw [Real.sin_arctan, sqrt_one_add_quarter]
    field_simp [Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 5)]

theorem planeScalarProjection_arctan_half (p : E) :
    planeScalarProjection (Real.arctan (1 / 2)) p =
      (2 / Real.sqrt 5) * (p 0 + (1 / 2) * p 1) := by
  rw [planeScalarProjection_eq_coordinates, Real.cos_arctan, Real.sin_arctan, sqrt_one_add_quarter]
  field_simp [Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 5)]

/-- In unit coordinates the projection is a dilation of the actual
half-scaled sum of the two Cantor coordinates. -/
theorem four_corner_half_projection_image_eq_smul :
    planeScalarProjection (Real.arctan (1 / 2)) '' fourCornerCantorDust =
      (2 / Real.sqrt 5 : ℝ) • (fourCornerCantorSet + (1 / 2 : ℝ) • fourCornerCantorSet) := by
  ext z
  constructor
  · rintro ⟨p, hp, rfl⟩
    rw [planeScalarProjection_arctan_half]
    exact smul_mem_smul_set (add_mem_add hp.1 (smul_mem_smul_set hp.2))
  · rintro ⟨_, ⟨x, hx, _, ⟨y, hy, rfl⟩, rfl⟩, rfl⟩
    refine ⟨euclideanPlaneOfPair (x, y), ⟨hx, hy⟩, ?_⟩
    rw [planeScalarProjection_arctan_half]
    rfl

end MathLibrary.GeometricMeasureTheory
