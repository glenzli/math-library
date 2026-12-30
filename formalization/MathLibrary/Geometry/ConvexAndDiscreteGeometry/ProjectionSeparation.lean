import MathLibrary.Geometry.ConvexAndDiscreteGeometry.NearestPoint
import MathLibrary.Geometry.ConvexAndDiscreteGeometry.SupportFunctions
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace MathLibrary.Geometry.ConvexAndDiscreteGeometry

open Set
open scoped RealInnerProductSpace

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/--
The support value in a direction represented by a normal vector.
Math Workspace anchor: h-5a5c631e27bc49dc
-/
def innerSupportValue (C : Set E) (a : E) : EReal :=
  supportValue C (innerSL ℝ a).toLinearMap

/--
The affine subspace where the inner product with `a` has level `b`.
Math Workspace anchor: h-5a5c631e27bc49dc
-/
def normalHyperplane (a : E) (b : ℝ) : AffineSubspace ℝ E :=
  (affineSpan ℝ ({b} : Set ℝ)).comap (innerSL ℝ a).toLinearMap.toAffineMap

/--
The points of the normal hyperplane satisfy the specified linear equation.
Math Workspace anchor: h-5a5c631e27bc49dc
-/
theorem mem_normalHyperplane {a z : E} {b : ℝ} :
    z ∈ normalHyperplane a b ↔ ⟪a, z⟫ = b := by
  rw [normalHyperplane, AffineSubspace.mem_comap, AffineSubspace.mem_affineSpan_singleton]
  change (innerSL ℝ a) z = b ↔ ⟪a, z⟫ = b
  rw [innerSL_apply_apply]

/--
Every level of a nonzero normal vector contains a point.
Math Workspace anchor: h-5a5c631e27bc49dc
-/
theorem normalHyperplane_nonempty {a : E} (ha : a ≠ 0) (b : ℝ) :
    (normalHyperplane a b : Set E).Nonempty := by
  refine ⟨(b / ‖a‖ ^ 2) • a, mem_normalHyperplane.mpr ?_⟩
  rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
  exact div_mul_cancel₀ _ (pow_pos (norm_pos_iff.mpr ha) 2).ne'

/--
Oriented strict separation places the level strictly between the support value and the point.
Math Workspace anchor: h-5a5c631e27bc49dc
-/
def StrictlySeparatesPoint (C : Set E) (x a : E) (b : ℝ) : Prop :=
  a ≠ 0 ∧ innerSupportValue C a < (b : EReal) ∧ b < ⟪a, x⟫

/--
Strict separation provides one positive margin on both sides of the hyperplane.
Math Workspace anchor: h-5a5c631e27bc49dc
-/
theorem strictlySeparatesPoint_uniform_margin {C : Set E} (hC : C.Nonempty) {x a : E} {b : ℝ}
    (h : StrictlySeparatesPoint C x a b) :
    ∃ ε > 0, (∀ y ∈ C, ⟪a, y⟫ + ε ≤ b) ∧ b + ε ≤ ⟪a, x⟫ := by
  let m := (innerSupportValue C a).toReal
  have hm : (m : EReal) = innerSupportValue C a :=
    EReal.coe_toReal (h.2.1.trans (EReal.coe_lt_top b)).ne (supportValue_ne_bot hC _)
  have hmb := EReal.coe_lt_coe_iff.mp (hm.trans_lt h.2.1)
  let ε := min (b - m) (⟪a, x⟫ - b)
  refine ⟨ε, lt_min (sub_pos.mpr hmb) (sub_pos.mpr h.2.2), ?_, ?_⟩
  · intro y hy
    have hbound : ⟪a, y⟫ ≤ m :=
      EReal.coe_le_coe_iff.mp ((le_supportValue (innerSL ℝ a).toLinearMap hy).trans_eq hm.symm)
    linarith [min_le_left (b - m) (⟪a, x⟫ - b)]
  · linarith [min_le_right (b - m) (⟪a, x⟫ - b)]

/--
Every nonnegative multiple of the projection normal attains its support value at the foot.
Math Workspace anchor: h-c9a175b3ced9c96f
-/
theorem projection_normal_support [ProperSpace E] {C : Set E} (hne : C.Nonempty)
    (hclosed : IsClosed C) (hconvex : Convex ℝ C) (x : E) {t : ℝ} (ht : 0 ≤ t) :
    let p := convexProjection hne hclosed hconvex x
    innerSupportValue C (t • (x - p)) = ((⟪t • (x - p), p⟫ : ℝ) : EReal) := by
  let p := convexProjection hne hclosed hconvex x
  have hp := (isNearestPoint_iff_inner_nonpos hconvex).mp
    (convexProjection_isNearest hne hclosed hconvex x)
  refine supportValue_eq_of_isGreatest ⟨⟨p, hp.1, rfl⟩, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  change ⟪t • (x - p), y⟫ ≤ ⟪t • (x - p), p⟫
  rw [← sub_nonpos, ← inner_sub_right, real_inner_smul_left]
  exact mul_nonpos_of_nonneg_of_nonpos ht (hp.2 y hy)

/--
The projection normal yields the supporting hyperplane and the strict midpoint separator.
Math Workspace anchor: h-c9a175b3ced9c96f
-/
theorem projection_strict_separation [ProperSpace E] {C : Set E} (hne : C.Nonempty)
    (hclosed : IsClosed C) (hconvex : Convex ℝ C) {x : E} (hx : x ∉ C) :
    let p := convexProjection hne hclosed hconvex x
    let a := x - p
    let b := ⟪a, p⟫ + ‖a‖ ^ 2 / 2
    a ≠ 0 ∧ innerSupportValue C a = ((⟪a, p⟫ : ℝ) : EReal) ∧
      IsSupportingHyperplane C (innerSL ℝ a).toLinearMap ⟪a, p⟫ ∧
      StrictlySeparatesPoint C x a b ∧
      AffineMap.lineMap p x (1 / 2 : ℝ) ∈ normalHyperplane a b ∧
      (∀ y ∈ C, ⟪a, y⟫ + ‖a‖ ^ 2 / 2 ≤ b) ∧ b + ‖a‖ ^ 2 / 2 = ⟪a, x⟫ := by
  let p := convexProjection hne hclosed hconvex x
  let a := x - p
  let b := ⟪a, p⟫ + ‖a‖ ^ 2 / 2
  have hp := convexProjection_isNearest hne hclosed hconvex x
  have ha : a ≠ 0 := sub_ne_zero.mpr fun hxp => hx (hxp.symm ▸ hp.1)
  have hs : innerSupportValue C a = ((⟪a, p⟫ : ℝ) : EReal) := by
    simpa only [one_smul] using projection_normal_support hne hclosed hconvex x zero_le_one
  have hpos : 0 < ‖a‖ ^ 2 / 2 := div_pos (pow_pos (norm_pos_iff.mpr ha) 2) two_pos
  have hread : ⟪a, x⟫ - ⟪a, p⟫ = ‖a‖ ^ 2 := by
    rw [← inner_sub_right]
    exact real_inner_self_eq_norm_sq a
  have hf : (innerSL ℝ a).toLinearMap ≠ 0 := by
    intro hzero
    have hz := LinearMap.congr_fun hzero a
    change ⟪a, a⟫ = 0 at hz
    rw [real_inner_self_eq_norm_sq] at hz
    exact (pow_pos (norm_pos_iff.mpr ha) 2).ne' hz
  refine ⟨ha, hs, ⟨hf, hs, p, hp.1, rfl⟩, ⟨ha, ?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [hs, EReal.coe_lt_coe_iff]
    change ⟪a, p⟫ < ⟪a, p⟫ + ‖a‖ ^ 2 / 2
    linarith
  · change ⟪a, p⟫ + ‖a‖ ^ 2 / 2 < ⟪a, x⟫
    linarith
  · rw [mem_normalHyperplane, AffineMap.lineMap_apply_module', inner_add_right,
      real_inner_smul_right, real_inner_self_eq_norm_sq]
    change (1 / 2 : ℝ) * ‖a‖ ^ 2 + ⟪a, p⟫ = ⟪a, p⟫ + ‖a‖ ^ 2 / 2
    ring
  · intro y hy
    have hbound : ⟪a, y⟫ ≤ ⟪a, p⟫ := EReal.coe_le_coe_iff.mp
      ((le_supportValue (innerSL ℝ a).toLinearMap hy).trans_eq hs)
    change ⟪a, y⟫ + ‖a‖ ^ 2 / 2 ≤ ⟪a, p⟫ + ‖a‖ ^ 2 / 2
    linarith
  · change ⟪a, p⟫ + ‖a‖ ^ 2 / 2 + ‖a‖ ^ 2 / 2 = ⟪a, x⟫
    linarith

end

end MathLibrary.Geometry.ConvexAndDiscreteGeometry
