import MathLibrary.GeometricMeasureTheory.RoundedRectangle.RoundedRectangleGeometry
import Mathlib.Algebra.Group.Action.Pointwise.Set.Basic

namespace MathLibrary.GeometricMeasureTheory

open Set Metric
open scoped Pointwise

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- The physical Cartesian product of two coordinate sets in the Euclidean plane. -/
def rounded_coordinate_rectangle (U V : Set ℝ) : Set Plane := {p | p 0 ∈ U ∧ p 1 ∈ V}

/-- Clamp one real coordinate to the interval from zero to its side length. -/
def rounded_clamp_coordinate (a x : ℝ) : ℝ := max 0 (min a x)

theorem rounded_clamp_coordinate_low {a x : ℝ} (hx : x ≤ 0) : rounded_clamp_coordinate a x = 0 :=
  max_eq_left ((min_le_right a x).trans hx)

theorem rounded_clamp_coordinate_mid {a x : ℝ} (hx : x ∈ Icc 0 a) : rounded_clamp_coordinate a x = x := by
  rw [rounded_clamp_coordinate, min_eq_right hx.2, max_eq_right hx.1]

theorem rounded_clamp_coordinate_high {a x : ℝ} (ha : 0 ≤ a) (hx : a ≤ x) : rounded_clamp_coordinate a x = a := by
  rw [rounded_clamp_coordinate, min_eq_left hx, max_eq_right ha]

/-- The actual nearest-point candidate in the closed rectangle. -/
def rounded_rectangle_clamp (a b : ℝ) (p : Plane) : Plane :=
  rectangle_point (rounded_clamp_coordinate a (p 0)) (rounded_clamp_coordinate b (p 1))

theorem rounded_rectangle_clamp_mem {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (p : Plane) :
    rounded_rectangle_clamp a b p ∈ rounded_coordinate_rectangle (Icc 0 a) (Icc 0 b) := by
  change max 0 (min a (p 0)) ∈ Icc 0 a ∧ max 0 (min b (p 1)) ∈ Icc 0 b
  exact ⟨⟨le_max_left _ _, max_le ha (min_le_left _ _)⟩, ⟨le_max_left _ _, max_le hb (min_le_left _ _)⟩⟩

theorem rounded_plane_dist_sq (p q : Plane) :
    dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
  rw [dist_eq_norm, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  rfl

private theorem real_rounded_clamp_nearest {a x q : ℝ} (ha : 0 ≤ a) (hq : q ∈ Icc 0 a) :
    |x - rounded_clamp_coordinate a x| ≤ |x - q| := by
  by_cases hLow : x < 0
  · rw [rounded_clamp_coordinate_low hLow.le, sub_zero, abs_of_nonpos hLow.le,
      abs_of_nonpos (sub_nonpos.mpr (hLow.le.trans hq.1))]
    linarith [hq.1]
  by_cases hHigh : a < x
  · rw [rounded_clamp_coordinate_high ha hHigh.le, abs_of_nonneg (sub_nonneg.mpr hHigh.le),
      abs_of_nonneg (sub_nonneg.mpr (hq.2.trans hHigh.le))]
    linarith [hq.2]
  · rw [rounded_clamp_coordinate_mid ⟨not_lt.mp hLow, not_lt.mp hHigh⟩, sub_self, abs_zero]
    exact abs_nonneg _

/-- The coordinate clamp minimizes the actual Euclidean distance over the
whole closed rectangle. -/
theorem rounded_rectangle_clamp_dist_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (p : Plane)
    {q : Plane} (hq : q ∈ rounded_coordinate_rectangle (Icc 0 a) (Icc 0 b)) :
    dist p (rounded_rectangle_clamp a b p) ≤ dist p q := by
  have hx := (sq_le_sq₀ (abs_nonneg (p 0 - rounded_clamp_coordinate a (p 0))) (abs_nonneg (p 0 - q 0))).mpr
    (real_rounded_clamp_nearest ha hq.1)
  have hy := (sq_le_sq₀ (abs_nonneg (p 1 - rounded_clamp_coordinate b (p 1))) (abs_nonneg (p 1 - q 1))).mpr
    (real_rounded_clamp_nearest hb hq.2)
  rw [sq_abs, sq_abs] at hx hy
  apply (sq_le_sq₀ dist_nonneg dist_nonneg).mp
  rw [rounded_plane_dist_sq, rounded_plane_dist_sq]
  exact add_le_add hx hy

private theorem rounded_mix_midpoint_mem {a x t : ℝ} (ha : 0 < a) (hx : x ∈ Icc 0 a)
    (ht : 0 < t) (ht₁ : t < 1) : (1 - t) * x + t * (a / 2) ∈ Ioo 0 a := by
  have hRest := sub_nonneg.mpr ht₁.le
  refine ⟨add_pos_of_nonneg_of_pos (mul_nonneg hRest hx.1) (mul_pos ht (by linarith)), ?_⟩
  calc
    _ < (1 - t) * a + t * a := add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left hx.2 hRest)
      (mul_lt_mul_of_pos_left (by linarith) ht)
    _ = _ := by ring

/-- Every point of the closed rectangle is approximable by actual points of
its open interior. The approximant moves slightly toward the midpoint. -/
theorem rounded_rectangle_exists_open_point_near {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {q : Plane} (hq : q ∈ rounded_coordinate_rectangle (Icc 0 a) (Icc 0 b)) {ε : ℝ} (hε : 0 < ε) :
    ∃ y ∈ rounded_open_rectangle a b, dist y q < ε := by
  let m := rectangle_point (a / 2) (b / 2)
  let R := ‖m - q‖
  let t := min (1 / 2 : ℝ) (ε / (2 * (R + 1)))
  have hR : 0 ≤ R := norm_nonneg _
  have hDen : 0 < 2 * (R + 1) := by positivity
  have ht : 0 < t := lt_min (by norm_num) (div_pos hε hDen)
  have ht₁ : t < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have htR : t * R < ε := calc
    _ < t * (2 * (R + 1)) := mul_lt_mul_of_pos_left (by linarith) ht
    _ ≤ ε := (le_div_iff₀ hDen).mp (min_le_right _ _)
  let y := (1 - t) • q + t • m
  refine ⟨y, ?_, ?_⟩
  · change (1 - t) * q 0 + t * (a / 2) ∈ Ioo 0 a ∧ (1 - t) * q 1 + t * (b / 2) ∈ Ioo 0 b
    exact ⟨rounded_mix_midpoint_mem ha hq.1 ht ht₁, rounded_mix_midpoint_mem hb hq.2 ht ht₁⟩
  · have hTranslate : y - q = t • (m - q) := by
      ext i
      change (1 - t) * q i + t * m i - q i = t * (m i - q i)
      ring
    rw [dist_eq_norm, hTranslate, norm_smul, Real.norm_eq_abs, abs_of_pos ht]
    exact htR

/-- The true Minkowski sum of the open rectangle and the strict ball is
exactly the points at distance less than the radius from the closed clamp
point.

Math Workspace anchor: h-0eea8b292c1204f9
-/
theorem rounded_rectangle_mem_minkowski_iff_clamp_dist {a b ρ : ℝ} (ha : 0 < a) (hb : 0 < b)
    {p : Plane} : p ∈ rounded_open_rectangle a b + ball 0 ρ ↔
      dist p (rounded_rectangle_clamp a b p) < ρ := by
  constructor
  · rintro ⟨q, hq, v, hv, rfl⟩
    refine (rounded_rectangle_clamp_dist_le ha.le hb.le (q + v)
      (q := q) ⟨Ioo_subset_Icc_self hq.1, Ioo_subset_Icc_self hq.2⟩).trans_lt ?_
    simpa only [mem_ball, dist_zero_right, dist_eq_norm, sub_zero, add_sub_cancel_left] using hv
  · intro hp
    let c := rounded_rectangle_clamp a b p
    have hc : c ∈ rounded_coordinate_rectangle (Icc 0 a) (Icc 0 b) := rounded_rectangle_clamp_mem ha.le hb.le p
    obtain ⟨q, hq, hClose⟩ := rounded_rectangle_exists_open_point_near ha hb hc (sub_pos.mpr hp)
    refine ⟨q, hq, p - q, ?_, (add_comm q (p - q)).trans (sub_add_cancel p q)⟩
    rw [mem_ball, dist_zero_right, ← dist_eq_norm]
    refine (dist_triangle p c q).trans_lt ?_
    rw [dist_comm c q]
    linarith

end MathLibrary.GeometricMeasureTheory
