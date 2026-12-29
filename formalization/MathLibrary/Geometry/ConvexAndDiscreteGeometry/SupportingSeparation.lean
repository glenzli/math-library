import MathLibrary.Geometry.ConvexAndDiscreteGeometry.SupportingFaces

namespace MathLibrary.Geometry.ConvexAndDiscreteGeometry

open Set
open scoped RealInnerProductSpace

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/--
The point and the entire set lie in opposite open halfspaces at the specified level.
Math Workspace anchor: h-1e95d640f420e098
-/
def PointwiseStrictlySeparatesPoint (C : Set E) (z u : E) (a : ℝ) : Prop :=
  u ≠ 0 ∧ (∀ x ∈ C, ⟪u, x⟫ < a) ∧ a < ⟪u, z⟫

/--
A strict support bound implies the pointwise strict inequalities at the same level.
Math Workspace anchor: h-1e95d640f420e098
-/
theorem StrictlySeparatesPoint.pointwise {C : Set E} {z u : E} {a : ℝ}
    (h : StrictlySeparatesPoint C z u a) : PointwiseStrictlySeparatesPoint C z u a := by
  refine ⟨h.1, ?_, h.2.2⟩
  intro x hx
  exact EReal.coe_lt_coe_iff.mp ((le_supportValue (innerSL ℝ u).toLinearMap hx).trans_lt h.2.1)

/--
For a fixed normal, both versions of strict separation admit a separating level under the
same conditions.
Math Workspace anchor: h-1e95d640f420e098
-/
theorem exists_pointwiseStrictlySeparatesPoint_iff {C : Set E} {z u : E} :
    (∃ a, PointwiseStrictlySeparatesPoint C z u a) ↔ ∃ a, StrictlySeparatesPoint C z u a := by
  constructor
  · rintro ⟨a, hu, hside, hz⟩
    have hsupport : innerSupportValue C u ≤ (a : EReal) :=
      supportValue_le_coe_iff.mpr fun x hx => (hside x hx).le
    refine ⟨(a + ⟪u, z⟫) / 2, hu, hsupport.trans_lt (EReal.coe_lt_coe_iff.mpr ?_), ?_⟩ <;>
      linarith
  · rintro ⟨a, ha⟩
    exact ⟨a, ha.pointwise⟩

/--
An oriented hyperplane supports the set at the specified contact point.
Math Workspace anchor: h-52f6d56349339f7e
-/
def SupportsAt (C : Set E) (p u : E) (a : ℝ) : Prop :=
  p ∈ C ∧ u ≠ 0 ∧ ⟪u, p⟫ = a ∧ ∀ x ∈ C, ⟪u, x⟫ ≤ a

/--
Contact at a point is equivalent to support of the set and membership in the supporting face.
Math Workspace anchor: h-52f6d56349339f7e
-/
theorem supportsAt_iff_supportFace {C : Set E} {p u : E} {a : ℝ} :
    SupportsAt C p u a ↔
      IsSupportingHyperplane C (innerSL ℝ u).toLinearMap a ∧ p ∈ supportFace C u a := by
  constructor
  · rintro ⟨hp, hu, hlevel, hside⟩
    have hface := mem_supportFace.mpr ⟨hp, hlevel⟩
    exact ⟨isSupportingHyperplane_inner_iff.mpr ⟨hu, fun x hx => hside x hx, ⟨p, hface⟩⟩, hface⟩
  · rintro ⟨hsupport, hface⟩
    obtain ⟨hu, hside, _⟩ := isSupportingHyperplane_inner_iff.mp hsupport
    obtain ⟨hp, hlevel⟩ := mem_supportFace.mp hface
    exact ⟨hp, hu, hlevel, fun _ hx => hside hx⟩

/--
The support level at a contact point is the attained directional support value.
Math Workspace anchor: h-52f6d56349339f7e
-/
theorem SupportsAt.supportValue_eq {C : Set E} {p u : E} {a : ℝ}
    (h : SupportsAt C p u a) : innerSupportValue C u = (a : EReal) :=
  (supportsAt_iff_supportFace.mp h).1.2.1

/--
The direction from the projection to an exterior point is a unit support normal whose
evaluations at the point and at the projection differ by the distance.
Math Workspace anchor: h-dd86390d016a392e
-/
theorem projection_unit_normal [ProperSpace E] {C : Set E} (hne : C.Nonempty)
    (hclosed : IsClosed C) (hconvex : Convex ℝ C) {z : E} (hz : z ∉ C) :
    let p := convexProjection hne hclosed hconvex z
    let d := ‖z - p‖
    let u := d⁻¹ • (z - p)
    0 < d ∧ ‖u‖ = 1 ∧ SupportsAt C p u ⟪u, p⟫ ∧
      ⟪u, p⟫ = ⟪u, z⟫ - d ∧
      ∀ a : ℝ, ⟪u, p⟫ < a → a < ⟪u, z⟫ → PointwiseStrictlySeparatesPoint C z u a := by
  let p := convexProjection hne hclosed hconvex z
  let d := ‖z - p‖
  let u := d⁻¹ • (z - p)
  have hp := (isNearestPoint_iff_inner_nonpos hconvex).mp
    (convexProjection_isNearest hne hclosed hconvex z)
  have hzp : z ≠ p := fun heq => hz (heq.symm ▸ hp.1)
  have hd : 0 < d := norm_pos_iff.mpr (sub_ne_zero.mpr hzp)
  have hunit : ‖u‖ = 1 := by
    change ‖d⁻¹ • (z - p)‖ = 1
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hd)]
    exact inv_mul_cancel₀ hd.ne'
  have hu : u ≠ 0 := by
    intro heq
    simp [heq] at hunit
  have hside (x : E) (hx : x ∈ C) : ⟪u, x⟫ ≤ ⟪u, p⟫ := by
    rw [← sub_nonpos, ← inner_sub_right]
    change ⟪d⁻¹ • (z - p), x - p⟫ ≤ 0
    rw [real_inner_smul_left]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hd.le) (hp.2 x hx)
  have hwidth : ⟪u, z - p⟫ = d := by
    change ⟪d⁻¹ • (z - p), z - p⟫ = d
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq]
    change d⁻¹ * d ^ 2 = d
    rw [pow_two, ← mul_assoc, inv_mul_cancel₀ hd.ne', one_mul]
  rw [inner_sub_right] at hwidth
  exact ⟨hd, hunit, ⟨hp.1, hu, rfl, hside⟩, by linarith,
    fun _ hp' hz' => ⟨hu, fun x hx => (hside x hx).trans_lt hp', hz'⟩⟩

/--
The intersection of all halfspaces that support a nonempty closed convex set is the set itself.
Only halfspaces with an actual contact point enter the intersection.
Math Workspace anchor: h-0479dec99f7d38de
-/
theorem closedConvex_eq_iInter_supporting_halfspaces [ProperSpace E] {C : Set E}
    (hne : C.Nonempty) (hclosed : IsClosed C) (hconvex : Convex ℝ C) :
    C = ⋂ (u : E) (a : ℝ) (_ : ∃ p, SupportsAt C p u a), innerHalfspace u a := by
  ext z
  simp only [mem_iInter]
  constructor
  · intro hz u a hcontact
    obtain ⟨p, hp⟩ := hcontact
    exact hp.2.2.2 z hz
  · intro hall
    by_contra hz
    let p := convexProjection hne hclosed hconvex z
    let d := ‖z - p‖
    let u := d⁻¹ • (z - p)
    obtain ⟨hd, _, hsupport, hwidth, _⟩ := projection_unit_normal hne hclosed hconvex hz
    change 0 < d at hd
    change SupportsAt C p u ⟪u, p⟫ at hsupport
    change ⟪u, p⟫ = ⟪u, z⟫ - d at hwidth
    have hle : ⟪u, z⟫ ≤ ⟪u, p⟫ := hall u _ ⟨p, hsupport⟩
    linarith

end

end MathLibrary.Geometry.ConvexAndDiscreteGeometry
