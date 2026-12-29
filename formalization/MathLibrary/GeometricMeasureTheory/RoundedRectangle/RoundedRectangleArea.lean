import MathLibrary.GeometricMeasureTheory.RoundedRectangle.RectangleCoordinateVolume
import MathLibrary.GeometricMeasureTheory.RoundedRectangle.RoundedRectanglePartition
import MathLibrary.GeometricMeasureTheory.RoundedRectangle.RoundedRectangleQuarterArea
import MathLibrary.GeometricMeasureTheory.RoundedRectangle.RoundedRectangleComparison

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ENNReal Pointwise Topology

namespace MathLibrary.GeometricMeasureTheory

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

private def rounded_cell_area (a b ρ : ℝ) (ij : Fin 3 × Fin 3) : ℝ :=
  let q := Real.pi * ρ ^ 2 / 4
  (![![q, ρ * b, q], ![a * ρ, a * b, a * ρ], ![q, ρ * b, q]] : Fin 3 → Fin 3 → ℝ) ij.1 ij.2

private theorem rounded_cell_area_nonneg {a b ρ : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hρ : 0 ≤ ρ) (ij : Fin 3 × Fin 3) :
    0 ≤ rounded_cell_area a b ρ ij := by
  rcases ij with ⟨i, j⟩
  fin_cases i <;> fin_cases j <;> simp [rounded_cell_area] <;> positivity

private theorem sum_rounded_cell_area (a b ρ : ℝ) :
    (∑ ij : Fin 3 × Fin 3, rounded_cell_area a b ρ ij) =
      a * b + 2 * (a + b) * ρ + Real.pi * ρ ^ 2 := by
  rw [Fintype.sum_prod_type]
  simp [Fin.sum_univ_three, rounded_cell_area]
  ring

private theorem volume_rounded_rectangle_cell {a b ρ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hρ : 0 < ρ) (ij : Fin 3 × Fin 3) :
    (volume : Measure Plane) (rounded_rectangle_cell a b ρ ij) =
      ENNReal.ofReal (rounded_cell_area a b ρ ij) := by
  have hBox (U V : Set ℝ) : volume (rounded_coordinate_rectangle U V) = volume U * volume V :=
    volume_rectangle_coordinates U V
  have hClosed (t : ℝ) : volume (Icc 0 t) = ENNReal.ofReal t := by
    rw [Real.volume_Icc, sub_zero]
  have hLower : volume (Ioo (-ρ) 0) = ENNReal.ofReal ρ := by
    rw [Real.volume_Ioo, zero_sub, neg_neg]
  have hUpper (t : ℝ) : volume (Ioo t (t + ρ)) = ENNReal.ofReal ρ := by
    rw [Real.volume_Ioo, add_sub_cancel_left]
  have hCorner (right above : Bool) :
      volume (rounded_rectangle_cell a b ρ (if right then 2 else 0, if above then 2 else 0)) =
        ENNReal.ofReal (Real.pi * ρ ^ 2 / 4) := by
    rw [rounded_rectangle_cell_corner ha hb right above, volume_open_ball_quarter _ _ _ hρ]
  rcases ij with ⟨i, j⟩
  fin_cases i <;> fin_cases j
  · simpa [rounded_cell_area] using hCorner false false
  · change volume (rounded_rectangle_cell a b ρ (0, 1)) = ENNReal.ofReal (ρ * b)
    rw [rounded_rectangle_cell_left ha hb, hBox, hLower, hClosed, ENNReal.ofReal_mul hρ.le]
  · simpa [rounded_cell_area] using hCorner false true
  · change volume (rounded_rectangle_cell a b ρ (1, 0)) = ENNReal.ofReal (a * ρ)
    rw [rounded_rectangle_cell_bottom ha hb, hBox, hClosed, hLower, ENNReal.ofReal_mul ha.le]
  · change volume (rounded_rectangle_cell a b ρ (1, 1)) = ENNReal.ofReal (a * b)
    simp only [rounded_rectangle_cell_center ha hb hρ, hBox, hClosed, ENNReal.ofReal_mul ha.le]
  · change volume (rounded_rectangle_cell a b ρ (1, 2)) = ENNReal.ofReal (a * ρ)
    rw [rounded_rectangle_cell_top ha hb, hBox, hClosed, hUpper, ENNReal.ofReal_mul ha.le]
  · simpa [rounded_cell_area] using hCorner true false
  · change volume (rounded_rectangle_cell a b ρ (2, 1)) = ENNReal.ofReal (ρ * b)
    rw [rounded_rectangle_cell_right ha hb, hBox, hUpper, hClosed, ENNReal.ofReal_mul hρ.le]
  · simpa [rounded_cell_area] using hCorner true true

/-- The area of the actual open rectangle is the product of its positive side lengths. -/
theorem volume_rounded_open_rectangle {a b : ℝ} (ha : 0 < a) :
    (volume : Measure Plane) (rounded_open_rectangle a b) = ENNReal.ofReal (a * b) := by
  rw [rounded_open_rectangle, volume_rectangle_coordinates, Real.volume_Ioo, Real.volume_Ioo,
    sub_zero, sub_zero, ENNReal.ofReal_mul ha.le]

/-- The Minkowski sum of the open rectangle and a positive-radius Euclidean disk
has the exact area of its center, four strips, and four quarter disks.

Math Workspace anchor: h-0eea8b292c1204f9
Math Workspace anchor: h-f1b9c7c1f477c977
-/
theorem volume_rounded_rectangle_neighborhood {a b ρ : ℝ} (ha : 0 < a) (hb : 0 < b) (hρ : 0 < ρ) :
    (volume : Measure Plane) (rounded_open_rectangle a b + ball 0 ρ) =
      ENNReal.ofReal (a * b + 2 * (a + b) * ρ + Real.pi * ρ ^ 2) := by
  rw [rounded_rectangle_minkowski_eq_iUnion_cells, measure_iUnion
    (rounded_rectangle_cells_pairwise_disjoint ha.le hb.le) (measurableSet_rounded_rectangle_cell a b ρ),
    tsum_fintype]
  simp only [volume_rounded_rectangle_cell ha hb hρ]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun ij _ => rounded_cell_area_nonneg ha.le hb.le hρ.le ij),
    sum_rounded_cell_area]

/-- The area gain over the actual rectangle area, divided by the thickness,
converges from the right to the rectangle perimeter. -/
theorem rounded_rectangle_neighborhood_first_order {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Tendsto (fun ρ : ℝ => ((volume : Measure Plane).real (rounded_open_rectangle a b + ball 0 ρ) -
        (volume : Measure Plane).real (rounded_open_rectangle a b)) / ρ)
      (𝓝[>] (0 : ℝ)) (𝓝 (2 * (a + b))) := by
  have hArea : (volume : Measure Plane).real (rounded_open_rectangle a b) = a * b := by
    rw [measureReal_def, volume_rounded_open_rectangle ha, ENNReal.toReal_ofReal (by positivity)]
  simp only [hArea]
  apply rounded_rectangle_first_order_of_positive_area_formula
  intro ρ hρ
  rw [measureReal_def, volume_rounded_rectangle_neighborhood ha hb hρ, ENNReal.toReal_ofReal (by positivity)]

end MathLibrary.GeometricMeasureTheory
