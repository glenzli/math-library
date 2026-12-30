import MathLibrary.Geometry.ConvexAndDiscreteGeometry.HalfspaceProjection
import MathLibrary.Geometry.ConvexAndDiscreteGeometry.SupportGap
import Mathlib.Topology.Algebra.ConstMulAction
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Tactic.Linarith

namespace MathLibrary.Geometry.ConvexAndDiscreteGeometry

open Set
open scoped Pointwise RealInnerProductSpace

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/--
The real support function, obtained from the extended-real support value.
On nonempty compact sets this is the attained maximum of the inner product.
Math Workspace anchor: h-1ff3e4488a6b01b1
-/
def compactSupport (K : Set E) (u : E) : ℝ := (innerSupportValue K u).toReal

/--
An attained upper bound for the directional inner product is the support value.
Math Workspace anchor: h-1ff3e4488a6b01b1
-/
theorem compactSupport_eq_of_maximizer {K : Set E} {u p : E} (hp : p ∈ K)
    (hmax : ∀ x ∈ K, ⟪u, x⟫ ≤ ⟪u, p⟫) : compactSupport K u = ⟪u, p⟫ := by
  have hs : innerSupportValue K u = (⟪u, p⟫ : EReal) := by
    unfold innerSupportValue
    apply supportValue_eq_of_isGreatest
    refine ⟨⟨p, hp, rfl⟩, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact hmax x hx
  rw [compactSupport, hs, EReal.toReal_coe]

/--
On a nonempty compact set the support function is the maximum in every direction.
Math Workspace anchor: h-1ff3e4488a6b01b1
-/
theorem compactSupport_has_maximum {K : Set E} (hne : K.Nonempty) (hK : IsCompact K) (u : E) :
    ∃ p ∈ K, ⟪u, p⟫ = compactSupport K u ∧ ∀ x ∈ K, ⟪u, x⟫ ≤ ⟪u, p⟫ := by
  obtain ⟨p, hp, hs, hmax⟩ := supportValue_compact hne hK (f := (innerSL ℝ u).toLinearMap)
    (innerSL ℝ u).continuous
  change innerSupportValue K u = (⟪u, p⟫ : EReal) at hs
  refine ⟨p, hp, ?_, hmax⟩
  rw [compactSupport, hs, EReal.toReal_coe]

/--
Every directional reading of a point in a nonempty compact set is bounded by its support.
Math Workspace anchor: h-1ff3e4488a6b01b1
-/
theorem le_compactSupport_of_mem {K : Set E} (hK : IsCompact K) {u x : E} (hx : x ∈ K) :
    ⟪u, x⟫ ≤ compactSupport K u := by
  obtain ⟨p, _, hp, hmax⟩ := compactSupport_has_maximum ⟨x, hx⟩ hK u
  exact (hmax x hx).trans_eq hp

/--
The support value in the zero direction is zero.
Math Workspace anchor: h-1ff3e4488a6b01b1
-/
theorem compactSupport_zero {K : Set E} (hne : K.Nonempty) : compactSupport K (0 : E) = 0 := by
  obtain ⟨p, hp⟩ := hne
  calc
    compactSupport K (0 : E) = ⟪(0 : E), p⟫ := compactSupport_eq_of_maximizer hp (by simp)
    _ = 0 := inner_zero_left p

/--
The real support functions of nonempty compact sets add under Minkowski addition.
Math Workspace anchor: h-f840fdb67d425926
-/
theorem compactSupport_add {K L : Set E} (hneK : K.Nonempty) (hK : IsCompact K)
    (hneL : L.Nonempty) (hL : IsCompact L) (u : E) :
    compactSupport (K + L) u = compactSupport K u + compactSupport L u := by
  obtain ⟨p, hp, hpv, hpmax⟩ := compactSupport_has_maximum hneK hK u
  obtain ⟨q, hq, hqv, hqmax⟩ := compactSupport_has_maximum hneL hL u
  calc
    compactSupport (K + L) u = ⟪u, p + q⟫ := by
      apply compactSupport_eq_of_maximizer (Set.add_mem_add hp hq)
      rintro _ ⟨x, hx, y, hy, rfl⟩
      simp only [inner_add_right]
      exact add_le_add (hpmax x hx) (hqmax y hy)
    _ = compactSupport K u + compactSupport L u := by rw [inner_add_right, hpv, hqv]

/--
The real support function of a nonempty compact set is homogeneous under nonnegative dilation.
Math Workspace anchor: h-f840fdb67d425926
-/
theorem compactSupport_smul {K : Set E} (hne : K.Nonempty) (hK : IsCompact K) {r : ℝ}
    (hr : 0 ≤ r) (u : E) : compactSupport (r • K) u = r * compactSupport K u := by
  obtain ⟨p, hp, hpv, hpmax⟩ := compactSupport_has_maximum hne hK u
  calc
    compactSupport (r • K) u = ⟪u, r • p⟫ := by
      apply compactSupport_eq_of_maximizer (Set.smul_mem_smul_set hp)
      rintro _ ⟨x, hx, rfl⟩
      simp only [real_inner_smul_right]
      exact mul_le_mul_of_nonneg_left (hpmax x hx) hr
    _ = r * compactSupport K u := by rw [real_inner_smul_right, hpv]

/--
An exterior point of a nonempty compact convex set violates the support bound in some unit direction.
Math Workspace anchor: h-2eddb2060e31d33f
-/
theorem exists_unit_compactSupport_lt [ProperSpace E] {K : Set E} (hne : K.Nonempty)
    (hK : IsCompact K) (hconv : Convex ℝ K) {z : E} (hz : z ∉ K) :
    ∃ u : E, ‖u‖ = 1 ∧ compactSupport K u < ⟪u, z⟫ := by
  let p := convexProjection hne hK.isClosed hconv z
  let d := Metric.infDist z K
  let u := d⁻¹ • (z - p)
  obtain ⟨hu, hgap, _⟩ := supportGap_maximizer hne hK.isClosed hconv hz
  change u ∈ finiteSupportUnitDirections K at hu
  change ⟪u, z⟫ - compactSupport K u = d at hgap
  have hd : 0 < d := (hK.isClosed.notMem_iff_infDist_pos hne).mp hz
  exact ⟨u, hu.1, by linarith⟩

/--
Membership in a nonempty compact convex set is determined by all unit support bounds.
Math Workspace anchor: h-2eddb2060e31d33f
-/
theorem mem_compactConvex_iff_unit_support_bounds [ProperSpace E] {K : Set E} (hne : K.Nonempty)
    (hK : IsCompact K) (hconv : Convex ℝ K) {z : E} :
    z ∈ K ↔ ∀ u : E, ‖u‖ = 1 → ⟪u, z⟫ ≤ compactSupport K u := by
  refine ⟨fun hz _ _ => le_compactSupport_of_mem hK hz, ?_⟩
  intro h
  by_contra hz
  obtain ⟨u, hu, hsep⟩ := exists_unit_compactSupport_lt hne hK hconv hz
  exact hsep.not_ge (h u hu)

/--
A nonempty compact convex set is the intersection of its unit supporting halfspaces.
Math Workspace anchor: h-2eddb2060e31d33f
-/
theorem compactConvex_eq_iInter_unit_halfspaces [ProperSpace E] {K : Set E} (hne : K.Nonempty)
    (hK : IsCompact K) (hconv : Convex ℝ K) :
    K = ⋂ u : E, ⋂ _ : ‖u‖ = 1, innerHalfspace u (compactSupport K u) := by
  ext z
  simpa only [mem_iInter, innerHalfspace, mem_setOf_eq] using
    (mem_compactConvex_iff_unit_support_bounds hne hK hconv (z := z))

/--
Inclusion between nonempty compact convex sets is equivalent to pointwise comparison of their
support functions on the unit sphere.
Math Workspace anchor: h-2eddb2060e31d33f
-/
theorem compactConvex_subset_iff_unit_support_le [ProperSpace E] {K L : Set E}
    (hneK : K.Nonempty) (hK : IsCompact K) (hneL : L.Nonempty) (hL : IsCompact L) (hconvL : Convex ℝ L) :
    K ⊆ L ↔ ∀ u : E, ‖u‖ = 1 → compactSupport K u ≤ compactSupport L u := by
  constructor
  · intro h u _
    obtain ⟨p, hp, hv, _⟩ := compactSupport_has_maximum hneK hK u
    rw [← hv]
    exact le_compactSupport_of_mem hL (h hp)
  · intro h z hz
    exact (mem_compactConvex_iff_unit_support_bounds hneL hL hconvL).mpr
      (fun u hu => (le_compactSupport_of_mem hK hz).trans (h u hu))

/--
Equal unit-direction support functions determine equal nonempty compact convex sets.
Math Workspace anchor: h-2eddb2060e31d33f
-/
theorem compactConvex_eq_of_unit_support_eq [ProperSpace E] {K L : Set E}
    (hneK : K.Nonempty) (hK : IsCompact K) (hconvK : Convex ℝ K)
    (hneL : L.Nonempty) (hL : IsCompact L) (hconvL : Convex ℝ L)
    (h : ∀ u : E, ‖u‖ = 1 → compactSupport K u = compactSupport L u) : K = L :=
  subset_antisymm
    ((compactConvex_subset_iff_unit_support_le hneK hK hneL hL hconvL).mpr fun u hu => (h u hu).le)
    ((compactConvex_subset_iff_unit_support_le hneL hL hneK hK hconvK).mpr fun u hu => (h u hu).ge)

end

end MathLibrary.Geometry.ConvexAndDiscreteGeometry
