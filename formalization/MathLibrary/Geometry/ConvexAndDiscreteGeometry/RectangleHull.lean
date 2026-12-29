import Mathlib.Analysis.Convex.Combination
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace MathLibrary.Geometry.ConvexAndDiscreteGeometry

open Set
open scoped BigOperators

noncomputable section

/--
The four generating points of exercise 1.1, in the stated order.
Math Workspace anchor: h-08943b6023725eec
-/
def rectangleVertex : Fin 4 → ℝ × ℝ := ![(0, 0), (2, 0), (0, 1), (2, 1)]

/--
The four coefficients in the paired answer, indexed by the given vertex order.
Math Workspace anchor: h-08943b6023725eec
-/
def rectangleWeights (p : ℝ × ℝ) : Fin 4 → ℝ :=
  ![(1 - p.1 / 2) * (1 - p.2), (p.1 / 2) * (1 - p.2), (1 - p.1 / 2) * p.2, (p.1 / 2) * p.2]

/--
For every point of the rectangle, the specified coefficients give its convex combination.
Math Workspace anchor: h-08943b6023725eec
-/
theorem rectangle_weights_spec {p : ℝ × ℝ} (hp : p ∈ Icc 0 2 ×ˢ (Icc 0 1 : Set ℝ)) :
    (∀ i, 0 ≤ rectangleWeights p i) ∧ ∑ i, rectangleWeights p i = 1 ∧
      ∑ i, rectangleWeights p i • rectangleVertex i = p := by
  obtain ⟨⟨hx₀, hx₁⟩, ⟨hy₀, hy₁⟩⟩ := hp
  have hx : 0 ≤ 1 - p.1 / 2 := by linarith
  have hy : 0 ≤ 1 - p.2 := sub_nonneg.mpr hy₁
  refine ⟨?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> simp [rectangleWeights] <;> positivity
  · simp [rectangleWeights, Fin.sum_univ_succ]
    ring
  · ext <;> simp [rectangleWeights, rectangleVertex, Fin.sum_univ_succ, smul_eq_mul] <;> ring

/--
The convex hull of the four given points is exactly the closed rectangle of exercise 1.1.
Math Workspace anchor: h-08943b6023725eec
-/
theorem rectangle_hull : convexHull ℝ (range rectangleVertex) = Icc 0 2 ×ˢ (Icc 0 1 : Set ℝ) := by
  apply Subset.antisymm (convexHull_min ?_ ((convex_Icc _ _).prod (convex_Icc _ _))) ?_
  · rintro _ ⟨i, rfl⟩
    fin_cases i <;> norm_num [rectangleVertex]
  · intro p hp
    obtain ⟨hnonneg, hsum, hpoint⟩ := rectangle_weights_spec hp
    exact mem_convexHull_of_exists_fintype _ _ hnonneg hsum mem_range_self hpoint

end

end MathLibrary.Geometry.ConvexAndDiscreteGeometry
