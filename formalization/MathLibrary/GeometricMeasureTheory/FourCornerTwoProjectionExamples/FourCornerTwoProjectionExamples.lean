import MathLibrary.GeometricMeasureTheory.FourCornerHalfSlopeProjection.FourCornerCantorDoubleSum
import MathLibrary.GeometricMeasureTheory.FourCornerPow4Projection.FourCornerPow4Projection
import MathLibrary.GeometricMeasureTheory.CantorProductDirections.CantorSquareGeometry
import Mathlib.Algebra.Order.Field.Pointwise

/-! # Two actual projections of the four-corner Cantor dust -/

open MeasureTheory Set
open scoped ENNReal Pointwise

namespace MathLibrary.GeometricMeasureTheory

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- The full scalar orthogonal projection at slope two is the ordinary
closed interval running from zero to three over square root five. -/
theorem four_corner_double_slope_projection_interval :
    planeScalarProjection (Real.arctan 2) '' fourCornerCantorDust =
      Icc 0 (3 / Real.sqrt 5) := by
  have hScalar (p : Plane) : planeScalarProjection (Real.arctan 2) p =
      (1 / Real.sqrt 5) * (p 0 + 2 * p 1) := by
    rw [planeScalarProjection_eq_coordinates, Real.cos_arctan, Real.sin_arctan,
      show 1 + (2 : ℝ) ^ 2 = 5 by norm_num]
    ring
  have hImage : planeScalarProjection (Real.arctan 2) '' fourCornerCantorDust =
      (1 / Real.sqrt 5 : ℝ) • (fourCornerCantorSet + (2 : ℝ) • fourCornerCantorSet) := by
    ext t
    constructor
    · rintro ⟨p, hp, rfl⟩
      rw [hScalar]
      exact smul_mem_smul_set (add_mem_add hp.1 (smul_mem_smul_set hp.2))
    · rintro ⟨_, ⟨x, hx, _, ⟨y, hy, rfl⟩, rfl⟩, rfl⟩
      refine ⟨euclideanPlaneOfPair (x, y), ⟨hx, hy⟩, ?_⟩
      rw [hScalar]
      rfl
  rw [hImage, four_corner_cantor_sum_double, LinearOrderedField.smul_Icc (by positivity), mul_zero]
  congr 1
  ring

/-- The Lebesgue length in the true unit direction of slope two. -/
theorem four_corner_double_slope_projection_length :
    (volume : Measure ℝ).real (planeScalarProjection (Real.arctan 2) '' fourCornerCantorDust) =
      3 / Real.sqrt 5 := by
  rw [four_corner_double_slope_projection_interval, Real.volume_real_Icc_of_le (by positivity),
    sub_zero]

/-- The two directions compared in the textbook. The sum at slope two
gives the entire interval, while the diagonal sum has a geometrically
decaying prefix cover and its genuine unit projection is Lebesgue null.

Math Workspace anchor: h-c0465eeb425a2089
-/
theorem four_corner_two_projection_examples :
    fourCornerCantorSet + (2 : ℝ) • fourCornerCantorSet = Icc 0 3 ∧
      planeScalarProjection (Real.arctan 2) '' fourCornerCantorDust =
        Icc 0 (3 / Real.sqrt 5) ∧
      (volume : Measure ℝ).real
        (planeScalarProjection (Real.arctan 2) '' fourCornerCantorDust) = 3 / Real.sqrt 5 ∧
      (∀ n : ℕ, (volume : Measure ℝ) (fourCornerCantorSet + fourCornerCantorSet) ≤
        ENNReal.ofReal (2 * (3 / 4 : ℝ) ^ n)) ∧
      (volume : Measure ℝ) (planeScalarProjection (Real.arctan 1) '' fourCornerCantorDust) = 0 := by
  refine ⟨four_corner_cantor_sum_double, four_corner_double_slope_projection_interval,
    four_corner_double_slope_projection_length, four_corner_cantor_add_self_volume_le, ?_⟩
  simpa only [pow_zero] using four_corner_pow4_projection_volume_zero 0

end MathLibrary.GeometricMeasureTheory
