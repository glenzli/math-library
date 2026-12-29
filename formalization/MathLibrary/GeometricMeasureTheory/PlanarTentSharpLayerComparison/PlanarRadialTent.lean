import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-! # The actual radial tent and its open superlevel disks -/

open Metric Set

noncomputable section

namespace MathLibrary.GeometricMeasureTheory

private abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- The positive part of the genuine affine radial height on the Euclidean plane. -/
def planarRadialTent (R : ℝ) (x : Plane) : ℝ := max (1 - ‖x‖ / R) 0

theorem continuous_planar_radial_tent (R : ℝ) : Continuous (planarRadialTent R) :=
  (continuous_const.sub (continuous_norm.div_const R)).max continuous_const

theorem planar_radial_tent_nonneg (R : ℝ) (x : Plane) : 0 ≤ planarRadialTent R x :=
  le_max_right _ _

theorem planar_radial_tent_eq_zero_of_le_norm {R : ℝ} (hR : 0 < R) {x : Plane}
    (hx : R ≤ ‖x‖) : planarRadialTent R x = 0 := by
  apply max_eq_right
  rw [sub_nonpos, le_div_iff₀ hR, one_mul]
  exact hx

theorem planar_radial_tent_of_norm_le {R : ℝ} (hR : 0 < R) {x : Plane}
    (hx : ‖x‖ ≤ R) : planarRadialTent R x = 1 - ‖x‖ / R := by
  apply max_eq_left
  rw [sub_nonneg, div_le_iff₀ hR, one_mul]
  exact hx

/-- For every positive threshold the strict superlevel is the stated open disk.
A nonpositive disk radius makes this an empty set. -/
theorem planar_radial_tent_superlevel {R t : ℝ} (hR : 0 < R) (ht : 0 < t) :
    {x : Plane | t < planarRadialTent R x} = ball 0 (R * (1 - t)) := by
  ext x
  simp only [mem_setOf_eq, planarRadialTent, lt_max_iff, show ¬t < 0 from ht.not_gt,
    or_false, mem_ball, dist_zero_right]
  rw [mul_comm R (1 - t), ← div_lt_iff₀ hR]
  constructor <;> intro h <;> linarith only [h]

theorem planar_radial_tent_superlevel_eq_empty_of_one_le {R t : ℝ} (hR : 0 < R) (ht : 1 ≤ t) :
    {x : Plane | t < planarRadialTent R x} = ∅ := by
  rw [planar_radial_tent_superlevel hR (zero_lt_one.trans_le ht)]
  exact Metric.ball_eq_empty.mpr (mul_nonpos_of_nonneg_of_nonpos hR.le (sub_nonpos.mpr ht))

end MathLibrary.GeometricMeasureTheory
