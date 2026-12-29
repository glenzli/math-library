import MathLibrary.GeometricMeasureTheory.RoundedRectangle.RoundedRectangleClamp
import Mathlib.Topology.Algebra.Group.Pointwise

namespace MathLibrary.GeometricMeasureTheory

open Function MeasureTheory Metric Set
open scoped Pointwise

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- In each coordinate, index zero is strictly below the interval, one is
the closed interval itself and two is strictly above it. -/
def rounded_rectangle_axis_zone (a : ℝ) (i : Fin 3) : Set ℝ := ![Iio 0, Icc 0 a, Ioi a] i

@[simp] theorem rounded_rectangle_axis_zone_zero (a : ℝ) : rounded_rectangle_axis_zone a 0 = Iio 0 := rfl
@[simp] theorem rounded_rectangle_axis_zone_one (a : ℝ) : rounded_rectangle_axis_zone a 1 = Icc 0 a := rfl
@[simp] theorem rounded_rectangle_axis_zone_two (a : ℝ) : rounded_rectangle_axis_zone a 2 = Ioi a := rfl

/-- The physical part of the rounded neighborhood in the specified pair of
coordinate zones. The zone conditions assign each shared boundary exactly once. -/
def rounded_rectangle_cell (a b ρ : ℝ) (ij : Fin 3 × Fin 3) : Set Plane :=
  (rounded_open_rectangle a b + ball 0 ρ) ∩
    rounded_coordinate_rectangle (rounded_rectangle_axis_zone a ij.1) (rounded_rectangle_axis_zone b ij.2)

private theorem rounded_rectangle_axis_zone_covers (a x : ℝ) :
    ∃ i : Fin 3, x ∈ rounded_rectangle_axis_zone a i := by
  by_cases hLow : x < 0
  · exact ⟨0, hLow⟩
  by_cases hHigh : a < x
  · exact ⟨2, hHigh⟩
  · exact ⟨1, ⟨not_lt.mp hLow, not_lt.mp hHigh⟩⟩

private theorem rounded_rectangle_axis_zone_unique {a x : ℝ} (ha : 0 ≤ a) {i j : Fin 3}
    (hi : x ∈ rounded_rectangle_axis_zone a i) (hj : x ∈ rounded_rectangle_axis_zone a j) : i = j := by
  fin_cases i <;> fin_cases j <;> simp [rounded_rectangle_axis_zone] at hi hj ⊢ <;> linarith

/-- All nine cells cover the actual Minkowski sum, including every point on
the horizontal and vertical divisions.

Math Workspace anchor: h-f1b9c7c1f477c977
-/
theorem rounded_rectangle_minkowski_eq_iUnion_cells (a b ρ : ℝ) :
    rounded_open_rectangle a b + ball 0 ρ = ⋃ ij : Fin 3 × Fin 3, rounded_rectangle_cell a b ρ ij := by
  ext p
  constructor
  · intro hp
    obtain ⟨i, hi⟩ := rounded_rectangle_axis_zone_covers a (p 0)
    obtain ⟨j, hj⟩ := rounded_rectangle_axis_zone_covers b (p 1)
    exact mem_iUnion.mpr ⟨(i, j), hp, hi, hj⟩
  · intro hp
    obtain ⟨_, hCell⟩ := mem_iUnion.mp hp
    exact hCell.1

/-- The whole nine-cell decomposition is genuinely pairwise disjoint. -/
theorem rounded_rectangle_cells_pairwise_disjoint {a b ρ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Pairwise (Disjoint on rounded_rectangle_cell a b ρ) := by
  intro i j hij
  exact disjoint_left.mpr fun _ hx hy => hij (Prod.ext
    (rounded_rectangle_axis_zone_unique ha hx.2.1 hy.2.1)
    (rounded_rectangle_axis_zone_unique hb hx.2.2 hy.2.2))

private theorem measurableSet_rounded_rectangle_axis_zone (a : ℝ) (i : Fin 3) :
    MeasurableSet (rounded_rectangle_axis_zone a i) := by
  fin_cases i
  · exact measurableSet_Iio
  · exact measurableSet_Icc
  · exact measurableSet_Ioi

/-- Every physical cell is Borel, including the cells carrying closed sides. -/
theorem measurableSet_rounded_rectangle_cell (a b ρ : ℝ) (ij : Fin 3 × Fin 3) :
    MeasurableSet (rounded_rectangle_cell a b ρ ij) := by
  have hSum : IsOpen (rounded_open_rectangle a b + ball 0 ρ) := IsOpen.add_left isOpen_ball
  exact hSum.measurableSet.inter
    (((measurableSet_rounded_rectangle_axis_zone a ij.1).preimage (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0).measurable).inter
      ((measurableSet_rounded_rectangle_axis_zone b ij.2).preimage (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1).measurable))

private theorem rounded_rectangle_cell_mem_iff_clamp {a b ρ : ℝ} (ha : 0 < a) (hb : 0 < b)
    (ij : Fin 3 × Fin 3) (p : Plane) :
    p ∈ rounded_rectangle_cell a b ρ ij ↔
      p 0 ∈ rounded_rectangle_axis_zone a ij.1 ∧ p 1 ∈ rounded_rectangle_axis_zone b ij.2 ∧
      dist p (rounded_rectangle_clamp a b p) < ρ := by
  change (p ∈ rounded_open_rectangle a b + ball 0 ρ ∧
      p 0 ∈ rounded_rectangle_axis_zone a ij.1 ∧ p 1 ∈ rounded_rectangle_axis_zone b ij.2) ↔ _
  rw [rounded_rectangle_mem_minkowski_iff_clamp_dist ha hb]
  tauto

private theorem rectangle_point_eta (p : Plane) : rectangle_point (p 0) (p 1) = p := by
  ext i
  fin_cases i <;> rfl

private theorem rounded_dist_fixed_second (p : Plane) (u : ℝ) :
    dist p (rectangle_point u (p 1)) = |p 0 - u| := by
  apply (sq_eq_sq₀ dist_nonneg (abs_nonneg _)).mp
  simp [rounded_plane_dist_sq, sq_abs]

private theorem rounded_dist_fixed_first (p : Plane) (v : ℝ) :
    dist p (rectangle_point (p 0) v) = |p 1 - v| := by
  apply (sq_eq_sq₀ dist_nonneg (abs_nonneg _)).mp
  simp [rounded_plane_dist_sq, sq_abs]

/-- The center cell includes the entire closed rectangle. -/
theorem rounded_rectangle_cell_center {a b ρ : ℝ} (ha : 0 < a) (hb : 0 < b) (hρ : 0 < ρ) :
    rounded_rectangle_cell a b ρ (1, 1) = rounded_coordinate_rectangle (Icc 0 a) (Icc 0 b) := by
  ext p
  rw [rounded_rectangle_cell_mem_iff_clamp ha hb]
  change (p 0 ∈ Icc 0 a ∧ p 1 ∈ Icc 0 b ∧ dist p (rounded_rectangle_clamp a b p) < ρ) ↔
    (p 0 ∈ Icc 0 a ∧ p 1 ∈ Icc 0 b)
  constructor
  · rintro ⟨hx, hy, _⟩
    exact ⟨hx, hy⟩
  · rintro ⟨hx, hy⟩
    refine ⟨hx, hy, ?_⟩
    rw [rounded_rectangle_clamp, rounded_clamp_coordinate_mid hx, rounded_clamp_coordinate_mid hy,
      rectangle_point_eta, dist_self]
    exact hρ

/-- Left strip, with its full closed vertical side interval. -/
theorem rounded_rectangle_cell_left {a b ρ : ℝ} (ha : 0 < a) (hb : 0 < b) :
    rounded_rectangle_cell a b ρ (0, 1) = rounded_coordinate_rectangle (Ioo (-ρ) 0) (Icc 0 b) := by
  ext p
  rw [rounded_rectangle_cell_mem_iff_clamp ha hb]
  change (p 0 < 0 ∧ p 1 ∈ Icc 0 b ∧ dist p (rounded_rectangle_clamp a b p) < ρ) ↔
    (p 0 ∈ Ioo (-ρ) 0 ∧ p 1 ∈ Icc 0 b)
  have hDist (hx : p 0 < 0) (hy : p 1 ∈ Icc 0 b) : dist p (rounded_rectangle_clamp a b p) = -p 0 := by
    rw [rounded_rectangle_clamp, rounded_clamp_coordinate_low hx.le, rounded_clamp_coordinate_mid hy,
      rounded_dist_fixed_second, sub_zero, abs_of_nonpos hx.le]
  constructor
  · rintro ⟨hx, hy, h⟩
    rw [hDist hx hy] at h
    exact ⟨⟨by linarith, hx⟩, hy⟩
  · rintro ⟨⟨hl, hx⟩, hy⟩
    refine ⟨hx, hy, ?_⟩
    rw [hDist hx hy]
    linarith

/-- Right strip, with its full closed vertical side interval. -/
theorem rounded_rectangle_cell_right {a b ρ : ℝ} (ha : 0 < a) (hb : 0 < b) :
    rounded_rectangle_cell a b ρ (2, 1) = rounded_coordinate_rectangle (Ioo a (a + ρ)) (Icc 0 b) := by
  ext p
  rw [rounded_rectangle_cell_mem_iff_clamp ha hb]
  change (a < p 0 ∧ p 1 ∈ Icc 0 b ∧ dist p (rounded_rectangle_clamp a b p) < ρ) ↔
    (p 0 ∈ Ioo a (a + ρ) ∧ p 1 ∈ Icc 0 b)
  have hDist (hx : a < p 0) (hy : p 1 ∈ Icc 0 b) : dist p (rounded_rectangle_clamp a b p) = p 0 - a := by
    rw [rounded_rectangle_clamp, rounded_clamp_coordinate_high ha.le hx.le, rounded_clamp_coordinate_mid hy,
      rounded_dist_fixed_second, abs_of_nonneg (sub_nonneg.mpr hx.le)]
  constructor
  · rintro ⟨hx, hy, h⟩
    rw [hDist hx hy] at h
    exact ⟨⟨hx, by linarith⟩, hy⟩
  · rintro ⟨⟨hx, hu⟩, hy⟩
    refine ⟨hx, hy, ?_⟩
    rw [hDist hx hy]
    linarith

/-- Lower strip, with its full closed horizontal side interval. -/
theorem rounded_rectangle_cell_bottom {a b ρ : ℝ} (ha : 0 < a) (hb : 0 < b) :
    rounded_rectangle_cell a b ρ (1, 0) = rounded_coordinate_rectangle (Icc 0 a) (Ioo (-ρ) 0) := by
  ext p
  rw [rounded_rectangle_cell_mem_iff_clamp ha hb]
  change (p 0 ∈ Icc 0 a ∧ p 1 < 0 ∧ dist p (rounded_rectangle_clamp a b p) < ρ) ↔
    (p 0 ∈ Icc 0 a ∧ p 1 ∈ Ioo (-ρ) 0)
  have hDist (hx : p 0 ∈ Icc 0 a) (hy : p 1 < 0) : dist p (rounded_rectangle_clamp a b p) = -p 1 := by
    rw [rounded_rectangle_clamp, rounded_clamp_coordinate_mid hx, rounded_clamp_coordinate_low hy.le,
      rounded_dist_fixed_first, sub_zero, abs_of_nonpos hy.le]
  constructor
  · rintro ⟨hx, hy, h⟩
    rw [hDist hx hy] at h
    exact ⟨hx, ⟨by linarith, hy⟩⟩
  · rintro ⟨hx, ⟨hl, hy⟩⟩
    refine ⟨hx, hy, ?_⟩
    rw [hDist hx hy]
    linarith

/-- Upper strip, with its full closed horizontal side interval. -/
theorem rounded_rectangle_cell_top {a b ρ : ℝ} (ha : 0 < a) (hb : 0 < b) :
    rounded_rectangle_cell a b ρ (1, 2) = rounded_coordinate_rectangle (Icc 0 a) (Ioo b (b + ρ)) := by
  ext p
  rw [rounded_rectangle_cell_mem_iff_clamp ha hb]
  change (p 0 ∈ Icc 0 a ∧ b < p 1 ∧ dist p (rounded_rectangle_clamp a b p) < ρ) ↔
    (p 0 ∈ Icc 0 a ∧ p 1 ∈ Ioo b (b + ρ))
  have hDist (hx : p 0 ∈ Icc 0 a) (hy : b < p 1) : dist p (rounded_rectangle_clamp a b p) = p 1 - b := by
    rw [rounded_rectangle_clamp, rounded_clamp_coordinate_mid hx, rounded_clamp_coordinate_high hb.le hy.le,
      rounded_dist_fixed_first, abs_of_nonneg (sub_nonneg.mpr hy.le)]
  constructor
  · rintro ⟨hx, hy, h⟩
    rw [hDist hx hy] at h
    exact ⟨hx, ⟨hy, by linarith⟩⟩
  · rintro ⟨hx, ⟨hy, hu⟩⟩
    refine ⟨hx, hy, ?_⟩
    rw [hDist hx hy]
    linarith

private theorem rounded_corner_clamp_coordinate {a x : ℝ} (ha : 0 ≤ a) (high : Bool)
    (hx : x ∈ rounded_rectangle_axis_zone a (if high then 2 else 0)) :
    rounded_clamp_coordinate a x = if high then a else 0 := by
  cases high
  · exact rounded_clamp_coordinate_low (show x < 0 from hx).le
  · exact rounded_clamp_coordinate_high ha (show a < x from hx).le

/-- Each corner cell is exactly the actual open ball restricted to the
appropriate strict quarter at that physical vertex. -/
theorem rounded_rectangle_cell_corner {a b ρ : ℝ} (ha : 0 < a) (hb : 0 < b) (right above : Bool) :
    rounded_rectangle_cell a b ρ (if right then 2 else 0, if above then 2 else 0) =
      open_ball_quarter (rectangle_point (if right then a else 0) (if above then b else 0)) right above ρ := by
  ext p
  let u := if right then a else 0
  let v := if above then b else 0
  rw [rounded_rectangle_cell_mem_iff_clamp ha hb]
  change (p 0 ∈ rounded_rectangle_axis_zone a (if right then 2 else 0) ∧
      p 1 ∈ rounded_rectangle_axis_zone b (if above then 2 else 0) ∧
      dist p (rounded_rectangle_clamp a b p) < ρ) ↔
    (dist p (rectangle_point u v) < ρ ∧
      (if right then rectangle_point u v 0 < p 0 else p 0 < rectangle_point u v 0) ∧
      (if above then rectangle_point u v 1 < p 1 else p 1 < rectangle_point u v 1))
  have hX : p 0 ∈ rounded_rectangle_axis_zone a (if right then 2 else 0) ↔
      (if right then u < p 0 else p 0 < u) := by cases right <;> rfl
  have hY : p 1 ∈ rounded_rectangle_axis_zone b (if above then 2 else 0) ↔
      (if above then v < p 1 else p 1 < v) := by cases above <;> rfl
  rw [rectangle_point_zero, rectangle_point_one, ← hX, ← hY]
  have hClamp (hx : p 0 ∈ rounded_rectangle_axis_zone a (if right then 2 else 0))
      (hy : p 1 ∈ rounded_rectangle_axis_zone b (if above then 2 else 0)) :
      rounded_rectangle_clamp a b p = rectangle_point u v := by
    rw [rounded_rectangle_clamp, rounded_corner_clamp_coordinate ha.le right hx,
      rounded_corner_clamp_coordinate hb.le above hy]
  constructor
  · rintro ⟨hx, hy, hDist⟩
    rw [hClamp hx hy] at hDist
    exact ⟨hDist, hx, hy⟩
  · rintro ⟨hDist, hx, hy⟩
    refine ⟨hx, hy, ?_⟩
    rw [hClamp hx hy]
    exact hDist

end MathLibrary.GeometricMeasureTheory
