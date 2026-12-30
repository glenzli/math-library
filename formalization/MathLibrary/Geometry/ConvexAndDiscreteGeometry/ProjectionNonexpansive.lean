import MathLibrary.Geometry.ConvexAndDiscreteGeometry.PlaneProjectionExamples
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace MathLibrary.Geometry.ConvexAndDiscreteGeometry

open Set
open scoped RealInnerProductSpace

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]

/--
The nearest point projection onto a nonempty closed convex set is nonexpansive.
Math Workspace anchor: h-ef3c7b96b22d30e8
-/
theorem convexProjection_nonexpansive {C : Set E} (hne : C.Nonempty) (hclosed : IsClosed C)
    (hconvex : Convex ℝ C) (x z : E) :
    ‖convexProjection hne hclosed hconvex x - convexProjection hne hclosed hconvex z‖ ≤ ‖x - z‖ := by
  let p := convexProjection hne hclosed hconvex x
  let q := convexProjection hne hclosed hconvex z
  change ‖p - q‖ ≤ ‖x - z‖
  have hp := (isNearestPoint_iff_inner_nonpos hconvex).mp
    (convexProjection_isNearest hne hclosed hconvex x)
  have hq := (isNearestPoint_iff_inner_nonpos hconvex).mp
    (convexProjection_isNearest hne hclosed hconvex z)
  have hx : ⟪x - p, q - p⟫ ≤ 0 := hp.2 q hq.1
  have hz : ⟪z - q, p - q⟫ ≤ 0 := hq.2 p hp.1
  have hx' : 0 ≤ ⟪x - p, p - q⟫ := by
    rw [show q - p = -(p - q) by abel, inner_neg_right] at hx
    exact neg_nonpos.mp hx
  have hsq : ‖p - q‖ ^ 2 ≤ ⟪x - z, p - q⟫ := by
    have he : x - z = (x - p - (z - q)) + (p - q) := by abel
    rw [he, inner_add_left, inner_sub_left, real_inner_self_eq_norm_sq]
    linarith
  by_cases hpq : ‖p - q‖ = 0
  · simpa only [hpq] using norm_nonneg (x - z)
  · have hprod := hsq.trans (real_inner_le_norm (x - z) (p - q))
    rw [pow_two] at hprod
    exact le_of_mul_le_mul_right hprod (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hpq))

/--
Two distinct exterior points attain equality in the lower-halfplane example.
Math Workspace anchor: h-ef3c7b96b22d30e8
-/
theorem convexProjection_sharp_halfplane :
    let a := planePoint 0 1
    let ha : a ≠ 0 := planePoint_ne_zero (by norm_num)
    let C := innerHalfspace a 0
    let P := convexProjection (innerHalfspace_nonempty ha 0) (isClosed_innerHalfspace a 0)
      (convex_innerHalfspace a 0)
    let x := planePoint 0 1
    let z := planePoint 1 1
    x ∉ C ∧ z ∉ C ∧ x ≠ z ∧ P x = planePoint 0 0 ∧ P z = planePoint 1 0 ∧
      ‖P x - P z‖ = 1 ∧ ‖x - z‖ = 1 ∧ ∀ c : ℝ, c < 1 → c * ‖x - z‖ < ‖P x - P z‖ := by
  let a := planePoint 0 1
  have ha : a ≠ 0 := planePoint_ne_zero (by norm_num)
  let C := innerHalfspace a 0
  let P := convexProjection (innerHalfspace_nonempty ha 0) (isClosed_innerHalfspace a 0)
    (convex_innerHalfspace a 0)
  let x := planePoint 0 1
  let z := planePoint 1 1
  change x ∉ C ∧ z ∉ C ∧ x ≠ z ∧ P x = planePoint 0 0 ∧ P z = planePoint 1 0 ∧
    ‖P x - P z‖ = 1 ∧ ‖x - z‖ = 1 ∧ ∀ c : ℝ, c < 1 → c * ‖x - z‖ < ‖P x - P z‖
  have hx : x ∉ C := by
    change ¬ ⟪planePoint 0 1, planePoint 0 1⟫ ≤ 0
    rw [inner_planePoint]
    norm_num
  have hz : z ∉ C := by norm_num [C, a, z, innerHalfspace, inner_planePoint]
  have hp : P x = planePoint 0 0 := by
    dsimp only [P]
    rw [convexProjection_innerHalfspace ha]
    norm_num [a, x, inner_planePoint, planePoint_norm_sq, planePoint_sub, planePoint_smul, max_def]
    apply PiLp.ext
    intro i
    fin_cases i <;> simp [planePoint]
  have hq : P z = planePoint 1 0 := by
    dsimp only [P]
    rw [convexProjection_innerHalfspace ha]
    norm_num [a, z, inner_planePoint, planePoint_norm_sq, planePoint_sub, planePoint_smul, max_def]
  have hd : ‖x - z‖ = 1 := by norm_num [x, z, planePoint_sub, planePoint_norm]
  have hd' : ‖P x - P z‖ = 1 := by norm_num [hp, hq, planePoint_sub, planePoint_norm]
  have hne : x ≠ z := by
    intro he
    simp [he] at hd
  exact ⟨hx, hz, hne, hp, hq, hd', hd, fun c hc => by simpa only [hd, hd', mul_one] using hc⟩

end

end MathLibrary.Geometry.ConvexAndDiscreteGeometry
