import MathLibrary.GeometricMeasureTheory.FourCornerHalfSlopeProjection.FourCornerCantorDoubleSum
import MathLibrary.GeometricMeasureTheory.FourCornerHalfSlopeProjection.FourCornerHalfProjectionGeometry

/-! # Interval image and length for the four-corner set at slope 1/2 -/

open MeasureTheory Set
open scoped Pointwise

namespace MathLibrary.GeometricMeasureTheory

/-- Swapping the two summands and scaling the actual double sum gives
the interval for the half-scaled sum.

Math Workspace anchor: h-532cab1783ad7580
-/
theorem four_corner_cantor_sum_half :
    fourCornerCantorSet + (1 / 2 : ℝ) • fourCornerCantorSet = Icc 0 (3 / 2) := by
  let C := fourCornerCantorSet
  calc
    C + (1 / 2 : ℝ) • C = (1 / 2 : ℝ) • ((2 : ℝ) • (C + (1 / 2 : ℝ) • C)) := by
      rw [smul_smul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul]
    _ = (1 / 2 : ℝ) • (C + (2 : ℝ) • C) := by
      rw [smul_add, smul_smul, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_smul]
      rw [add_comm ((2 : ℝ) • C) C]
    _ = Icc 0 (3 / 2) := by
      rw [four_corner_cantor_sum_double, LinearOrderedField.smul_Icc (by norm_num)]
      norm_num

/-- The actual scalar orthogonal projection fills the normalized interval. -/
theorem four_corner_half_projection_interval :
    planeScalarProjection (Real.arctan (1 / 2)) '' fourCornerCantorDust =
      Icc 0 (3 / Real.sqrt 5) := by
  rw [four_corner_half_projection_image_eq_smul, four_corner_cantor_sum_half,
    LinearOrderedField.smul_Icc (by positivity), mul_zero]
  congr 1
  ring

/-- The Lebesgue length along the true unit direction is 3/√5.

Math Workspace anchor: h-1c3485d2921304d6
-/
theorem four_corner_half_projection_length :
    (volume : Measure ℝ).real (planeScalarProjection (Real.arctan (1 / 2)) '' fourCornerCantorDust) =
      3 / Real.sqrt 5 := by
  rw [four_corner_half_projection_interval, Real.volume_real_Icc_of_le (by positivity), sub_zero]

end MathLibrary.GeometricMeasureTheory
