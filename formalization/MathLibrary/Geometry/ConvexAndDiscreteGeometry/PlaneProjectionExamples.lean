import MathLibrary.Geometry.ConvexAndDiscreteGeometry.HalfspaceProjection
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace MathLibrary.Geometry.ConvexAndDiscreteGeometry

open Set
open scoped RealInnerProductSpace

noncomputable section

/--
A point in the standard Euclidean plane with the two indicated coordinates.
Math Workspace anchor: h-7307f22ed4986712
-/
def planePoint (u v : ℝ) : EuclideanSpace ℝ (Fin 2) := !₂[u, v]

/--
The Euclidean-plane inner product is the coordinate dot product.
Math Workspace anchor: h-7307f22ed4986712
-/
theorem inner_planePoint (u v x y : ℝ) : ⟪planePoint u v, planePoint x y⟫ = u * x + v * y := by
  simpa [planePoint, dotProduct, Fin.sum_univ_two, mul_comm] using
    (EuclideanSpace.inner_toLp_toLp (𝕜 := ℝ) (![u, v] : Fin 2 → ℝ) ![x, y])

/--
Subtracting plane points subtracts their coordinates.
Math Workspace anchor: h-7307f22ed4986712
-/
theorem planePoint_sub (u v x y : ℝ) : planePoint u v - planePoint x y = planePoint (u - x) (v - y) := by
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [planePoint]

/--
Scaling a plane point scales its coordinates.
Math Workspace anchor: h-7307f22ed4986712
-/
theorem planePoint_smul (r u v : ℝ) : r • planePoint u v = planePoint (r * u) (r * v) := by
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [planePoint, smul_eq_mul]

/--
Squared Euclidean norm is the sum of the two squared coordinates.
Math Workspace anchor: h-7307f22ed4986712
-/
theorem planePoint_norm_sq (u v : ℝ) : ‖planePoint u v‖ ^ 2 = u ^ 2 + v ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_planePoint]
  ring

/--
The Euclidean norm is the square root of the sum of coordinate squares.
Math Workspace anchor: h-7307f22ed4986712
-/
theorem planePoint_norm (u v : ℝ) : ‖planePoint u v‖ = Real.sqrt (u ^ 2 + v ^ 2) := by
  have h := Real.sqrt_sq (norm_nonneg (planePoint u v))
  rw [planePoint_norm_sq] at h
  exact h.symm

/--
A positive coordinate sum of squares gives a nonzero point.
Math Workspace anchor: h-7307f22ed4986712
-/
theorem planePoint_ne_zero {u v : ℝ} (h : 0 < u ^ 2 + v ^ 2) : planePoint u v ≠ 0 := by
  intro hz
  rw [← planePoint_norm_sq, hz, norm_zero] at h
  norm_num at h

/--
The opening halfplane has nearest point `(2,0)` and distance `√5` from `(3,2)`.
Math Workspace anchor: h-7307f22ed4986712
-/
theorem halfplane_opening_example :
    let a := planePoint 1 2
    let ha : a ≠ 0 := planePoint_ne_zero (by norm_num)
    let x := planePoint 3 2
    convexProjection (innerHalfspace_nonempty ha 2) (isClosed_innerHalfspace a 2)
      (convex_innerHalfspace a 2) x = planePoint 2 0 ∧
    Metric.infDist x (innerHalfspace a 2) = Real.sqrt 5 := by
  dsimp only
  constructor
  · rw [convexProjection_innerHalfspace (planePoint_ne_zero (by norm_num))]
    norm_num [inner_planePoint, planePoint_norm_sq, planePoint_sub, planePoint_smul, max_def]
  · rw [infDist_innerHalfspace (planePoint_ne_zero (by norm_num))]
    have h : (5 : ℝ) / Real.sqrt 5 = Real.sqrt 5 :=
      (div_eq_iff (Real.sqrt_pos.mpr (by norm_num)).ne').mpr (by nlinarith [Real.sq_sqrt (by norm_num : 0 ≤ (5 : ℝ))])
    norm_num [inner_planePoint, planePoint_norm, max_def, h]

/--
The three projections, their distances, and the midpoint separator of exercise 2.1.
Math Workspace anchor: h-b0230b455cff5429
-/
theorem halfplane_projection_exercise :
    let a := planePoint 2 (-1)
    let ha : a ≠ 0 := planePoint_ne_zero (by norm_num)
    let C := innerHalfspace a 1
    let P := convexProjection (innerHalfspace_nonempty ha 1) (isClosed_innerHalfspace a 1)
      (convex_innerHalfspace a 1)
    let x := planePoint 3 1
    let z := planePoint 1 1
    let w := planePoint 0 1
    let n := x - P x
    let m := AffineMap.lineMap (P x) x (1 / 2 : ℝ)
    P x = planePoint (7 / 5) (9 / 5) ∧ Metric.infDist x C = 4 / Real.sqrt 5 ∧
      P z = z ∧ Metric.infDist z C = 0 ∧ P w = w ∧ Metric.infDist w C = 0 ∧
      n = (4 / 5 : ℝ) • a ∧ ⟪a, m⟫ = 3 ∧ innerSupportValue C a = (1 : EReal) ∧
      StrictlySeparatesPoint C x a 3 ∧
      ∀ u v : ℝ, planePoint u v ∈ normalHyperplane n ⟪n, m⟫ ↔ 2 * u - v = 3 := by
  let a := planePoint 2 (-1)
  have ha : a ≠ 0 := planePoint_ne_zero (by norm_num)
  let C := innerHalfspace a 1
  let P := convexProjection (innerHalfspace_nonempty ha 1) (isClosed_innerHalfspace a 1)
    (convex_innerHalfspace a 1)
  let x := planePoint 3 1
  let z := planePoint 1 1
  let w := planePoint 0 1
  let n := x - P x
  let m := AffineMap.lineMap (P x) x (1 / 2 : ℝ)
  change P x = planePoint (7 / 5) (9 / 5) ∧ Metric.infDist x C = 4 / Real.sqrt 5 ∧
    P z = z ∧ Metric.infDist z C = 0 ∧ P w = w ∧ Metric.infDist w C = 0 ∧
    n = (4 / 5 : ℝ) • a ∧ ⟪a, m⟫ = 3 ∧ innerSupportValue C a = (1 : EReal) ∧
    StrictlySeparatesPoint C x a 3 ∧
    ∀ u v : ℝ, planePoint u v ∈ normalHyperplane n ⟪n, m⟫ ↔ 2 * u - v = 3
  have hp : P x = planePoint (7 / 5) (9 / 5) := by
    dsimp only [P]
    rw [convexProjection_innerHalfspace ha]
    norm_num [a, x, inner_planePoint, planePoint_norm_sq, planePoint_sub, planePoint_smul, max_def]
  have hd : Metric.infDist x C = 4 / Real.sqrt 5 := by
    rw [infDist_innerHalfspace ha]
    norm_num [a, x, inner_planePoint, planePoint_norm, max_def]
  have hz : z ∈ C := by norm_num [z, C, a, innerHalfspace, inner_planePoint]
  have hw : w ∈ C := by norm_num [w, C, a, innerHalfspace, inner_planePoint]
  have hn : n = (4 / 5 : ℝ) • a := by
    dsimp only [n]
    rw [hp]
    norm_num [x, a, planePoint_sub, planePoint_smul]
  have hm : ⟪a, m⟫ = 3 := by
    dsimp only [m]
    rw [hp, AffineMap.lineMap_apply_module, inner_add_right, real_inner_smul_right, real_inner_smul_right]
    norm_num [a, x, inner_planePoint]
  have hs := innerSupportValue_innerHalfspace ha 1
  refine ⟨hp, hd, convexProjection_of_mem _ _ _ hz, Metric.infDist_zero_of_mem hz,
    convexProjection_of_mem _ _ _ hw, Metric.infDist_zero_of_mem hw, hn, hm, hs, ?_, ?_⟩
  · refine ⟨ha, ?_, ?_⟩
    · rw [hs, EReal.coe_lt_coe_iff]
      norm_num
    · norm_num [a, x, inner_planePoint]
  · intro u v
    rw [mem_normalHyperplane, hn, real_inner_smul_left, real_inner_smul_left, hm]
    simp only [a, inner_planePoint]
    constructor <;> intro h <;> linarith

end

end MathLibrary.Geometry.ConvexAndDiscreteGeometry
