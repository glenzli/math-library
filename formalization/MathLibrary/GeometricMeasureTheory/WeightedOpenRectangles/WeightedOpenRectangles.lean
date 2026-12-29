import MathLibrary.GeometricMeasureTheory.PlanarOpenMinkowski.PlanarOpenMinkowski

noncomputable section

open MeasureTheory Set
open scoped ENNReal Pointwise

namespace MathLibrary.GeometricMeasureTheory

local notation "Area" => (volume : Measure (ℝ × ℝ))

/-- The weighted sum of the horizontal and vertical rectangles is the
actual open rectangle with side lengths 2-t and 1+t.

Math Workspace anchor: h-9237a27aa0eb7b09
-/
theorem perpendicular_rectangles_weighted_sum {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    (1 - t) • planar_open_box 0 2 0 1 + t • planar_open_box 0 1 0 2 =
      planar_open_box 0 (2 - t) 0 (1 + t) := by
  have h : 0 < 1 - t := sub_pos.mpr ht1
  rw [planar_open_box_smul h, planar_open_box_smul ht0]
  simp only [mul_zero, mul_one]
  rw [planar_open_box_add (mul_pos h (by norm_num)) h ht0 (mul_pos ht0 (by norm_num))]
  congr 1 <;> ring

/-- The exact Lebesgue area of the true weighted Minkowski sum.

Math Workspace anchor: h-f5e0d402d06fabc5
-/
theorem perpendicular_rectangles_weighted_volume {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    (Area).real ((1 - t) • planar_open_box 0 2 0 1 + t • planar_open_box 0 1 0 2) =
      2 + t * (1 - t) := by
  rw [perpendicular_rectangles_weighted_sum ht0 ht1, measureReal_def, planar_open_box_measure,
    sub_zero, sub_zero, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith),
    ENNReal.toReal_ofReal (by linarith)]
  ring

theorem perpendicular_rectangles_brunn_minkowski_bound (t : ℝ) :
    ((1 - t) * Real.sqrt ((Area).real (planar_open_box 0 2 0 1)) +
      t * Real.sqrt ((Area).real (planar_open_box 0 1 0 2))) ^ 2 = 2 := by
  have h1 : (Area).real (planar_open_box 0 2 0 1) = 2 := by
    rw [measureReal_def, planar_open_box_measure]
    norm_num
  have h2 : (Area).real (planar_open_box 0 1 0 2) = 2 := by
    rw [measureReal_def, planar_open_box_measure]
    norm_num
  rw [h1, h2]
  calc
    _ = (Real.sqrt 2) ^ 2 := by ring
    _ = 2 := Real.sq_sqrt (by norm_num)

theorem perpendicular_rectangles_brunn_minkowski_strict {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    ((1 - t) * Real.sqrt ((Area).real (planar_open_box 0 2 0 1)) +
      t * Real.sqrt ((Area).real (planar_open_box 0 1 0 2))) ^ 2 <
      (Area).real ((1 - t) • planar_open_box 0 2 0 1 + t • planar_open_box 0 1 0 2) := by
  rw [perpendicular_rectangles_brunn_minkowski_bound, perpendicular_rectangles_weighted_volume ht0 ht1]
  linarith [mul_pos ht0 (sub_pos.mpr ht1)]

end MathLibrary.GeometricMeasureTheory
