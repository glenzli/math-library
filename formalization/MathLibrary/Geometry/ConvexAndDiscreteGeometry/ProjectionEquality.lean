import MathLibrary.Geometry.ConvexAndDiscreteGeometry.ProjectionNonexpansive
import MathLibrary.Geometry.ConvexAndDiscreteGeometry.SupportingSeparation

namespace MathLibrary.Geometry.ConvexAndDiscreteGeometry

open Set
open scoped RealInnerProductSpace

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]

private theorem projection_residual_inner_nonneg {C : Set E} (hne : C.Nonempty)
    (hclosed : IsClosed C) (hconvex : Convex ℝ C) (z w : E) :
    let p := convexProjection hne hclosed hconvex z
    let q := convexProjection hne hclosed hconvex w
    0 ≤ ⟪(z - p) - (w - q), p - q⟫ := by
  let p := convexProjection hne hclosed hconvex z
  let q := convexProjection hne hclosed hconvex w
  have hp := (isNearestPoint_iff_inner_nonpos hconvex).mp
    (convexProjection_isNearest hne hclosed hconvex z)
  have hq := (isNearestPoint_iff_inner_nonpos hconvex).mp
    (convexProjection_isNearest hne hclosed hconvex w)
  have hfirst := hp.2 q hq.1
  rw [show q - p = -(p - q) by abel, inner_neg_right] at hfirst
  change 0 ≤ ⟪(z - p) - (w - q), p - q⟫
  rw [inner_sub_left]
  exact sub_nonneg.mpr ((hq.2 p hp.1).trans (neg_nonpos.mp hfirst))

/--
The sum of the squared differences of the projections and of the residuals is
bounded by the squared distance between the given points.
Math Workspace anchor: h-3659caf8212d9145
-/
theorem convexProjection_residual_norm_sq_le {C : Set E} (hne : C.Nonempty)
    (hclosed : IsClosed C) (hconvex : Convex ℝ C) (z w : E) :
    let p := convexProjection hne hclosed hconvex z
    let q := convexProjection hne hclosed hconvex w
    ‖p - q‖ ^ 2 + ‖(z - p) - (w - q)‖ ^ 2 ≤ ‖z - w‖ ^ 2 := by
  let p := convexProjection hne hclosed hconvex z
  let q := convexProjection hne hclosed hconvex w
  change ‖p - q‖ ^ 2 + ‖(z - p) - (w - q)‖ ^ 2 ≤ ‖z - w‖ ^ 2
  rw [show z - w = ((z - p) - (w - q)) + (p - q) by abel, norm_add_sq_real]
  linarith [projection_residual_inner_nonneg hne hclosed hconvex z w]

/--
Projection preserves the distance between two points exactly when their residuals coincide.
Math Workspace anchor: h-3659caf8212d9145
-/
theorem convexProjection_norm_eq_iff_residual_eq {C : Set E} (hne : C.Nonempty)
    (hclosed : IsClosed C) (hconvex : Convex ℝ C) (z w : E) :
    let p := convexProjection hne hclosed hconvex z
    let q := convexProjection hne hclosed hconvex w
    ‖p - q‖ = ‖z - w‖ ↔ z - p = w - q := by
  let p := convexProjection hne hclosed hconvex z
  let q := convexProjection hne hclosed hconvex w
  change ‖p - q‖ = ‖z - w‖ ↔ z - p = w - q
  constructor
  · intro heq
    have hbound := convexProjection_residual_norm_sq_le hne hclosed hconvex z w
    change ‖p - q‖ ^ 2 + ‖(z - p) - (w - q)‖ ^ 2 ≤ ‖z - w‖ ^ 2 at hbound
    rw [heq, add_le_iff_nonpos_right] at hbound
    exact sub_eq_zero.mp (norm_eq_zero.mp (eq_zero_of_pow_eq_zero
      (le_antisymm hbound (sq_nonneg _))))
  · intro heq
    have hdiff : z - w = p - q := by
      calc
        _ = ((z - p) - (w - q)) + (p - q) := by abel
        _ = _ := by rw [heq, sub_self, zero_add]
    rw [hdiff]

/--
If every supporting hyperplane has at most one contact point, projection strictly
shortens the distance between distinct exterior points.
Math Workspace anchor: h-3659caf8212d9145
-/
theorem convexProjection_norm_lt_of_subsingleton_supportFace {C : Set E} (hne : C.Nonempty)
    (hclosed : IsClosed C) (hconvex : Convex ℝ C)
    (hface : ∀ u : E, ∀ a : ℝ, IsSupportingHyperplane C (innerSL ℝ u).toLinearMap a →
      (supportFace C u a).Subsingleton) {z w : E} (houtside : z ∉ C ∧ w ∉ C) (hzw : z ≠ w) :
    ‖convexProjection hne hclosed hconvex z - convexProjection hne hclosed hconvex w‖ < ‖z - w‖ := by
  let p := convexProjection hne hclosed hconvex z
  let q := convexProjection hne hclosed hconvex w
  let r := z - p
  change ‖p - q‖ < ‖z - w‖
  refine lt_of_le_of_ne (convexProjection_nonexpansive hne hclosed hconvex z w) ?_
  intro heq
  have hres : r = w - q := (convexProjection_norm_eq_iff_residual_eq hne hclosed hconvex z w).mp heq
  have hp := (isNearestPoint_iff_inner_nonpos hconvex).mp
    (convexProjection_isNearest hne hclosed hconvex z)
  have hq := (isNearestPoint_iff_inner_nonpos hconvex).mp
    (convexProjection_isNearest hne hclosed hconvex w)
  have hr : r ≠ 0 := sub_ne_zero.mpr fun hzp => houtside.1 (hzp.symm ▸ hp.1)
  have hside (x : E) (hx : x ∈ C) : ⟪r, x⟫ ≤ ⟪r, p⟫ := by
    rw [← sub_nonpos, ← inner_sub_right]
    exact hp.2 x hx
  have hlevel : ⟪r, q⟫ = ⟪r, p⟫ := by
    refine le_antisymm (hside q hq.1) ?_
    rw [← sub_nonpos, ← inner_sub_right, hres]
    exact hq.2 p hp.1
  have hs : SupportsAt C p r ⟪r, p⟫ := ⟨hp.1, hr, rfl, hside⟩
  obtain ⟨hhyperplane, hpface⟩ := supportsAt_iff_supportFace.mp hs
  have hqface := mem_supportFace.mpr ⟨hq.1, hlevel⟩
  have hpq : p = q := hface r _ hhyperplane hpface hqface
  apply hzw
  have hdiff := hres
  change z - p = w - q at hdiff
  rw [hpq] at hdiff
  exact sub_left_inj.mp hdiff

end

end MathLibrary.Geometry.ConvexAndDiscreteGeometry
