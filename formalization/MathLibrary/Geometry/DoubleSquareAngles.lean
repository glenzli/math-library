import MathLibrary.Geometry.WallSpectrum
import Mathlib.Geometry.Euclidean.Angle.Unoriented.RightAngle
import Mathlib.Geometry.Euclidean.Triangle
import Mathlib.Tactic

namespace MathLibrary.Geometry

open EuclideanGeometry
open scoped EuclideanGeometry

noncomputable section

/-- Unit square vertices in their cyclic order `A,B,C,D`. Each copy at the flip wall
has these planar coordinates. -/
def doubleSquareVertex : Fin 4 → EuclideanSpace ℝ (Fin 2)
  | 0 => WithLp.toLp 2 ![0, 0]
  | 1 => WithLp.toLp 2 ![1, 0]
  | 2 => WithLp.toLp 2 ![1, 1]
  | _ => WithLp.toLp 2 ![0, 1]

theorem double_square_side_length (i : Fin 4) :
    dist (doubleSquareVertex i) (doubleSquareVertex (i + 1)) = 1 := by
  fin_cases i
  all_goals
    first
    | change dist (doubleSquareVertex 0) (doubleSquareVertex 1) = 1
    | change dist (doubleSquareVertex 1) (doubleSquareVertex 2) = 1
    | change dist (doubleSquareVertex 2) (doubleSquareVertex 3) = 1
    | change dist (doubleSquareVertex 3) (doubleSquareVertex 0) = 1
    rw [EuclideanSpace.dist_eq]
    norm_num [doubleSquareVertex, Fin.sum_univ_two, Real.dist_eq]

/-- Successive vertices of a wall square form a right isosceles triangle.
This covers the four triangles obtained by splitting a face along either diagonal. -/
theorem double_square_triangle_angles (i : Fin 4) :
    ∠ (doubleSquareVertex i) (doubleSquareVertex (i + 1)) (doubleSquareVertex (i + 2)) =
      Real.pi / 2 ∧
    ∠ (doubleSquareVertex (i + 1)) (doubleSquareVertex i) (doubleSquareVertex (i + 2)) =
      Real.pi / 4 ∧
    ∠ (doubleSquareVertex i) (doubleSquareVertex (i + 2)) (doubleSquareVertex (i + 1)) =
      Real.pi / 4 := by
  let a := doubleSquareVertex i
  let b := doubleSquareVertex (i + 1)
  let c := doubleSquareVertex (i + 2)
  have hab : dist a b = 1 := double_square_side_length i
  have hbc : dist b c = 1 := by simpa [b, c, add_assoc] using double_square_side_length (i + 1)
  have hb : ∠ a b c = Real.pi / 2 := by
    apply (dist_sq_eq_dist_sq_add_dist_sq_iff_angle_eq_pi_div_two a b c).1
    simp only [← pow_two, hab, dist_comm c b, hbc]
    fin_cases i
    all_goals
      first
      | change dist (doubleSquareVertex 0) (doubleSquareVertex 2) ^ 2 = 1 ^ 2 + 1 ^ 2
      | change dist (doubleSquareVertex 1) (doubleSquareVertex 3) ^ 2 = 1 ^ 2 + 1 ^ 2
      | change dist (doubleSquareVertex 2) (doubleSquareVertex 0) ^ 2 = 1 ^ 2 + 1 ^ 2
      | change dist (doubleSquareVertex 3) (doubleSquareVertex 1) ^ 2 = 1 ^ 2 + 1 ^ 2
      rw [EuclideanSpace.dist_sq_eq]
      norm_num [doubleSquareVertex, Fin.sum_univ_two, Real.dist_eq]
  have heq : ∠ b a c = ∠ b c a := by
    apply angle_eq_angle_of_dist_eq
    rw [dist_comm b a, hab, hbc]
  have hne : b ≠ a := by
    intro h
    rw [h, dist_self] at hab
    norm_num at hab
  have hs := angle_add_angle_add_angle_eq_pi c hne
  rw [angle_comm c a b, hb] at hs
  rw [angle_comm a c b]
  exact ⟨hb, by linarith, by linarith⟩

/-- Either possible triangle adjacent to a unit boundary segment contributes an
opposite angle `π/4`, including when the two square copies use different diagonals. -/
theorem double_square_side_opposite_angles (i : Fin 4) :
    ∠ (doubleSquareVertex i) (doubleSquareVertex (i + 2)) (doubleSquareVertex (i + 1)) =
      Real.pi / 4 ∧
    ∠ (doubleSquareVertex i) (doubleSquareVertex (i + 3)) (doubleSquareVertex (i + 1)) =
      Real.pi / 4 := by
  refine ⟨(double_square_triangle_angles i).2.2, ?_⟩
  have hA : i + 3 + 1 = i := by fin_cases i <;> decide
  have hB : i + 3 + 2 = i + 1 := by fin_cases i <;> decide
  simpa only [hA, hB] using (double_square_triangle_angles (i + 3)).2.1

/-- Both angles opposite the cyclic diagonal are right angles. -/
theorem double_square_diagonal_opposite_angles (i : Fin 4) :
    ∠ (doubleSquareVertex i) (doubleSquareVertex (i + 1)) (doubleSquareVertex (i + 2)) =
      Real.pi / 2 ∧
    ∠ (doubleSquareVertex i) (doubleSquareVertex (i + 3)) (doubleSquareVertex (i + 2)) =
      Real.pi / 2 := by
  refine ⟨(double_square_triangle_angles i).1, ?_⟩
  have hA : i + 2 + 1 = i + 3 := by fin_cases i <;> decide
  have hB : i + 2 + 2 = i := by fin_cases i <;> decide
  rw [angle_comm (doubleSquareVertex i)]
  simpa only [hA, hB] using (double_square_triangle_angles (i + 2)).1

/-- A side has cotangent weight one for independent choices of diagonal in the
two square copies. -/
theorem double_square_geometric_side_weight (i : Fin 4) (α β : ℝ)
    (hα : α = ∠ (doubleSquareVertex i) (doubleSquareVertex (i + 2)) (doubleSquareVertex (i + 1)) ∨
      α = ∠ (doubleSquareVertex i) (doubleSquareVertex (i + 3)) (doubleSquareVertex (i + 1)))
    (hβ : β = ∠ (doubleSquareVertex i) (doubleSquareVertex (i + 2)) (doubleSquareVertex (i + 1)) ∨
      β = ∠ (doubleSquareVertex i) (doubleSquareVertex (i + 3)) (doubleSquareVertex (i + 1))) :
    (Real.cos α / Real.sin α + Real.cos β / Real.sin β) / 2 = 1 := by
  obtain ⟨h₂, h₃⟩ := double_square_side_opposite_angles i
  have aValue : α = Real.pi / 4 := hα.elim (·.trans h₂) (·.trans h₃)
  have bValue : β = Real.pi / 4 := hβ.elim (·.trans h₂) (·.trans h₃)
  rw [aValue, bValue]
  exact square_side_weight

/-- Each copy of either diagonal contributes zero cotangent weight. -/
theorem double_square_geometric_diagonal_weight (i : Fin 4) :
    let α := ∠ (doubleSquareVertex i) (doubleSquareVertex (i + 1)) (doubleSquareVertex (i + 2))
    let β := ∠ (doubleSquareVertex i) (doubleSquareVertex (i + 3)) (doubleSquareVertex (i + 2))
    (Real.cos α / Real.sin α + Real.cos β / Real.sin β) / 2 = 0 := by
  obtain ⟨h₁, h₃⟩ := double_square_diagonal_opposite_angles i
  dsimp only
  rw [h₁, h₃]
  exact square_diagonal_weight

end
end MathLibrary.Geometry
