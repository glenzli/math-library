import MathLibrary.Geometry.ConvexAndDiscreteGeometry.ProjectionSeparation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace MathLibrary.Geometry.ConvexAndDiscreteGeometry

open Set
open scoped RealInnerProductSpace

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/--
The unit directions with finite support value.
Math Workspace anchor: h-e53cd960a7e98e14
-/
def finiteSupportUnitDirections (C : Set E) : Set E :=
  {a | ‖a‖ = 1 ∧ innerSupportValue C a < ⊤}

/--
The real difference between the point evaluation and the support value, used in finite directions.
Math Workspace anchor: h-e53cd960a7e98e14
-/
def supportGap (C : Set E) (x a : E) : ℝ := ⟪a, x⟫ - (innerSupportValue C a).toReal

/--
The largest unit-direction support gap equals the distance, attained only in the normalized
direction from the nearest point to the exterior point.
Math Workspace anchor: h-e53cd960a7e98e14
-/
theorem supportGap_maximizer [ProperSpace E] {C : Set E} (hne : C.Nonempty)
    (hclosed : IsClosed C) (hconvex : Convex ℝ C) {x : E} (hx : x ∉ C) :
    let p := convexProjection hne hclosed hconvex x
    let d := Metric.infDist x C
    let a₀ := d⁻¹ • (x - p)
    a₀ ∈ finiteSupportUnitDirections C ∧ supportGap C x a₀ = d ∧
      ∀ a ∈ finiteSupportUnitDirections C, supportGap C x a ≤ d ∧ (supportGap C x a = d ↔ a = a₀) := by
  let p := convexProjection hne hclosed hconvex x
  let d := Metric.infDist x C
  let a₀ := d⁻¹ • (x - p)
  have hp := convexProjection_isNearest hne hclosed hconvex x
  have hd : 0 < d := (hclosed.notMem_iff_infDist_pos hne).mp hx
  have hunit : ‖a₀‖ = 1 := by
    rw [show a₀ = d⁻¹ • (x - p) from rfl, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hd), hp.2]
    exact inv_mul_cancel₀ hd.ne'
  have hs : innerSupportValue C a₀ = ((⟪a₀, p⟫ : ℝ) : EReal) :=
    projection_normal_support hne hclosed hconvex x (inv_nonneg.mpr hd.le)
  have hinner₀ : ⟪a₀, x - p⟫ = d := by
    change ⟪d⁻¹ • (x - p), x - p⟫ = d
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq, hp.2]
    calc
      _ = (d⁻¹ * d) * d := by ring
      _ = _ := by rw [inv_mul_cancel₀ hd.ne', one_mul]
  have hgap₀ : supportGap C x a₀ = d := by
    rw [supportGap, hs, EReal.toReal_coe, ← inner_sub_right]
    exact hinner₀
  refine ⟨⟨hunit, hs.trans_lt (EReal.coe_lt_top _)⟩, hgap₀, ?_⟩
  rintro a ⟨hau, haf⟩
  have hcoe : ((innerSupportValue C a).toReal : EReal) = innerSupportValue C a :=
    EReal.coe_toReal haf.ne (supportValue_ne_bot hne _)
  have hupper : ⟪a, p⟫ ≤ (innerSupportValue C a).toReal :=
    EReal.coe_le_coe_iff.mp ((le_supportValue (innerSL ℝ a).toLinearMap hp.1).trans_eq hcoe.symm)
  have hgap_le_inner : supportGap C x a ≤ ⟪a, x - p⟫ := by
    rw [supportGap, inner_sub_right]
    exact sub_le_sub_left hupper _
  have hinner_le_d : ⟪a, x - p⟫ ≤ d := by
    have hn : ‖a‖ = 1 := hau
    have hnorm : ‖x - p‖ = d := hp.2
    simpa only [hn, hnorm, one_mul] using real_inner_le_norm a (x - p)
  refine ⟨hgap_le_inner.trans hinner_le_d, ?_⟩
  constructor
  · intro he
    have hh : ⟪a, x - p⟫ = d := by
      refine le_antisymm hinner_le_d ?_
      calc
        d = supportGap C x a := he.symm
        _ ≤ ⟪a, x - p⟫ := hgap_le_inner
    have hh₀ : ⟪a, a₀⟫ = 1 := by
      change ⟪a, d⁻¹ • (x - p)⟫ = 1
      rw [real_inner_smul_right, hh, inv_mul_cancel₀ hd.ne']
    have hz : ‖a - a₀‖ ^ 2 = 0 := by
      rw [norm_sub_sq_real, (show ‖a‖ = 1 from hau), hunit, hh₀]
      norm_num
    exact sub_eq_zero.mp (norm_eq_zero.mp (eq_zero_of_pow_eq_zero hz))
  · rintro rfl
    exact hgap₀

end

end MathLibrary.Geometry.ConvexAndDiscreteGeometry
