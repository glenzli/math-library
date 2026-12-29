import MathLibrary.GeometricMeasureTheory.SteinerSquareJunction.SteinerSquareCoordinates
import MathLibrary.GeometricMeasureTheory.RoundedRectangle.RoundedRectangleClamp
import Mathlib.Analysis.Convex.StrictConvexBetween
import Mathlib.Analysis.InnerProductSpace.Convex

namespace MathLibrary.GeometricMeasureTheory

open Metric Set
open scoped Convex

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- The actual four straight-edge cost with a common junction `x`. The
four terms are grouped into the opposing pairs. -/
noncomputable def steiner_square_star_length (x : Plane) : ℝ :=
  (dist (SteinerSquare.vertices 0) x + dist x (SteinerSquare.vertices 2)) +
    (dist (SteinerSquare.vertices 1) x + dist x (SteinerSquare.vertices 3))

private theorem steiner_square_opposite_dist_x : dist SteinerSquare.p₁ SteinerSquare.p₃ = 2 := by
  apply (sq_eq_sq₀ dist_nonneg (by norm_num : (0 : ℝ) ≤ 2)).mp
  rw [rounded_plane_dist_sq]
  norm_num

private theorem steiner_square_opposite_dist_y : dist SteinerSquare.p₂ SteinerSquare.p₄ = 2 := by
  apply (sq_eq_sq₀ dist_nonneg (by norm_num : (0 : ℝ) ≤ 2)).mp
  rw [rounded_plane_dist_sq]
  norm_num

private theorem steiner_square_opposite_bounds (x : Plane) :
    2 ≤ dist SteinerSquare.p₁ x + dist x SteinerSquare.p₃ ∧
      2 ≤ dist SteinerSquare.p₂ x + dist x SteinerSquare.p₄ := by
  exact ⟨steiner_square_opposite_dist_x ▸ dist_triangle SteinerSquare.p₁ x SteinerSquare.p₃,
    steiner_square_opposite_dist_y ▸ dist_triangle SteinerSquare.p₂ x SteinerSquare.p₄⟩

/-- Both physical diagonal pairs force at least two units of length. -/
theorem steiner_square_star_length_lower (x : Plane) : 4 ≤ steiner_square_star_length x := by
  obtain ⟨hX, hY⟩ := steiner_square_opposite_bounds x
  simpa only [steiner_square_star_length, SteinerSquare.vertices_zero, SteinerSquare.vertices_one,
    SteinerSquare.vertices_two, SteinerSquare.vertices_three, show (2 : ℝ) + 2 = 4 by norm_num] using
    add_le_add hX hY

/-- Equality in the two opposing distance sums is equivalent to belonging to
both actual closed diagonal segments.

Math Workspace anchor: h-133be81ced2257ad
-/
theorem steiner_square_star_length_eq_four_iff_diagonals (x : Plane) :
    steiner_square_star_length x = 4 ↔
      x ∈ segment ℝ SteinerSquare.p₁ SteinerSquare.p₃ ∧ x ∈ segment ℝ SteinerSquare.p₂ SteinerSquare.p₄ := by
  simp only [steiner_square_star_length, SteinerSquare.vertices_zero, SteinerSquare.vertices_one,
    SteinerSquare.vertices_two, SteinerSquare.vertices_three]
  obtain ⟨hX, hY⟩ := steiner_square_opposite_bounds x
  rw [mem_segment_iff_wbtw, mem_segment_iff_wbtw, ← dist_add_dist_eq_iff, ← dist_add_dist_eq_iff,
    steiner_square_opposite_dist_x, steiner_square_opposite_dist_y]
  constructor
  · intro h
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h₁, h₂⟩
    linarith

private theorem steiner_segment_coordinate_zero {p q x : Plane} {i : Fin 2}
    (hp : p i = 0) (hq : q i = 0) (hx : x ∈ segment ℝ p q) : x i = 0 := by
  rw [segment_eq_image_lineMap] at hx
  obtain ⟨t, _, htx⟩ := hx
  have h := congrArg (fun v : Plane => v i) htx
  rw [AffineMap.lineMap_apply_module] at h
  change (1 - t) * p i + t * q i = x i at h
  simpa only [hp, hq, mul_zero, add_zero] using h.symm

private theorem steiner_unit_dist_center (p : Plane) (hp : (p 0) ^ 2 + (p 1) ^ 2 = 1) :
    dist p 0 = 1 := by
  apply (sq_eq_sq₀ dist_nonneg zero_le_one).mp
  rw [rounded_plane_dist_sq]
  change (p 0 - 0) ^ 2 + (p 1 - 0) ^ 2 = 1 ^ 2
  simpa only [sub_zero, one_pow] using hp

/-- The centered four-edge star has cost exactly four. -/
theorem steiner_square_star_length_zero : steiner_square_star_length (0 : Plane) = 4 := by
  have h₁ := steiner_unit_dist_center SteinerSquare.p₁ (by change (1 : ℝ) ^ 2 + 0 ^ 2 = 1; norm_num)
  have h₂ := steiner_unit_dist_center SteinerSquare.p₂ (by change (0 : ℝ) ^ 2 + 1 ^ 2 = 1; norm_num)
  have h₃ := steiner_unit_dist_center SteinerSquare.p₃ (by norm_num)
  have h₄ := steiner_unit_dist_center SteinerSquare.p₄ (by norm_num)
  rw [steiner_square_star_length, SteinerSquare.vertices_zero, SteinerSquare.vertices_one,
    SteinerSquare.vertices_two, SteinerSquare.vertices_three,
    dist_comm (0 : Plane) SteinerSquare.p₃, dist_comm (0 : Plane) SteinerSquare.p₄, h₁, h₂, h₃, h₄]
  norm_num

/-- The two actual closed diagonals intersect only at their common center. -/
theorem steiner_square_diagonals_intersection :
    segment ℝ SteinerSquare.p₁ SteinerSquare.p₃ ∩ segment ℝ SteinerSquare.p₂ SteinerSquare.p₄ =
      ({0} : Set Plane) := by
  ext x
  rw [mem_singleton_iff]
  constructor
  · rintro ⟨h₁, h₂⟩
    have hx := steiner_segment_coordinate_zero SteinerSquare.p₂_zero SteinerSquare.p₄_zero h₂
    have hy := steiner_segment_coordinate_zero SteinerSquare.p₁_one SteinerSquare.p₃_one h₁
    ext i
    fin_cases i
    · exact hx
    · exact hy
  · rintro rfl
    exact (steiner_square_star_length_eq_four_iff_diagonals 0).mp steiner_square_star_length_zero

/-- Among four straight edges meeting at one common junction, cost four is
attained if and only if that junction is the square's center.

Math Workspace anchor: h-638db5e3c4ffa7fd
-/
theorem steiner_square_star_length_eq_four_iff_center (x : Plane) :
    steiner_square_star_length x = 4 ↔ x = 0 := by
  rw [steiner_square_star_length_eq_four_iff_diagonals]
  change x ∈ segment ℝ SteinerSquare.p₁ SteinerSquare.p₃ ∩ segment ℝ SteinerSquare.p₂ SteinerSquare.p₄ ↔ _
  rw [steiner_square_diagonals_intersection, mem_singleton_iff]

end MathLibrary.GeometricMeasureTheory
