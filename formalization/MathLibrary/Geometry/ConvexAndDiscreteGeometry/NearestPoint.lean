import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace MathLibrary.Geometry.ConvexAndDiscreteGeometry

open Set
open scoped RealInnerProductSpace

noncomputable section

variable {E : Type*} [NormedAddCommGroup E]

/--
The distance in the book is the metric infimum distance written in norm coordinates.
Math Workspace anchor: h-1ffe315b4a8dad8d
-/
theorem infDist_eq_iInf_norm (x : E) (C : Set E) : Metric.infDist x C = ⨅ y : C, ‖x - ↑y‖ := by
  simp only [Metric.infDist_eq_iInf, dist_eq_norm]

/--
A point is nearest when it belongs to the set and attains its infimum distance.
Math Workspace anchor: h-1ffe315b4a8dad8d
-/
def IsNearestPoint (C : Set E) (x p : E) : Prop := p ∈ C ∧ ‖x - p‖ = Metric.infDist x C

/--
A nearest point has distance at most that of each other point in the set.
Math Workspace anchor: h-1ffe315b4a8dad8d
-/
theorem isNearestPoint_iff_norm_le {C : Set E} {x p : E} :
    IsNearestPoint C x p ↔ p ∈ C ∧ ∀ y ∈ C, ‖x - p‖ ≤ ‖x - y‖ := by
  constructor
  · rintro ⟨hp, hd⟩
    refine ⟨hp, fun y hy => ?_⟩
    simpa only [hd, dist_eq_norm] using Metric.infDist_le_dist_of_mem (x := x) hy
  · rintro ⟨hp, h⟩
    refine ⟨hp, le_antisymm ?_ ?_⟩
    · exact (Metric.le_infDist ⟨p, hp⟩).mpr fun y hy => by simpa only [dist_eq_norm] using h y hy
    · simpa only [dist_eq_norm] using Metric.infDist_le_dist_of_mem (x := x) hp

/--
The projection associated to the existence of a unique nearest point.
Math Workspace anchor: h-1ffe315b4a8dad8d
-/
def projectionOfUnique {C : Set E} {x : E} (h : ∃! p, IsNearestPoint C x p) : E :=
  Classical.choose h.exists

/--
The point selected by the projection is characterized by the nearest-point predicate.
Math Workspace anchor: h-1ffe315b4a8dad8d
-/
theorem projectionOfUnique_eq_iff {C : Set E} {x p : E} (h : ∃! q, IsNearestPoint C x q) :
    projectionOfUnique h = p ↔ IsNearestPoint C x p := by
  have hn : IsNearestPoint C x (projectionOfUnique h) := Classical.choose_spec h.exists
  exact ⟨fun he => he ▸ hn, fun hp => h.unique hn hp⟩

variable [InnerProductSpace ℝ E]

/--
The squared-distance identity along a convex combination.
Math Workspace anchor: h-e015f2e8193deb79
-/
theorem sqDistance_convexCombination (x y z : E) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    ‖x - (a • y + b • z)‖ ^ 2 = a * ‖x - y‖ ^ 2 + b * ‖x - z‖ ^ 2 - a * b * ‖y - z‖ ^ 2 := by
  have he : x - (a • y + b • z) = a • (x - y) + b • (x - z) := by
    rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, hab, one_smul]
  have hz : ‖y - z‖ ^ 2 = ‖x - y‖ ^ 2 - 2 * ⟪x - y, x - z⟫ + ‖x - z‖ ^ 2 := by
    rw [norm_sub_rev y z, show z - y = (x - y) - (x - z) by abel]
    exact norm_sub_sq_real _ _
  rw [he, norm_add_sq_real, real_inner_smul_left, real_inner_smul_right, norm_smul, norm_smul]
  simp only [Real.norm_eq_abs, abs_of_nonneg ha, abs_of_nonneg hb, hz]
  rw [show a = 1 - b by linarith]
  ring

/--
Squared distance from a fixed point is strictly convex.
Math Workspace anchor: h-e015f2e8193deb79
-/
theorem strictConvexOn_sqDistance (x : E) : StrictConvexOn ℝ univ (fun y => ‖x - y‖ ^ 2) := by
  refine ⟨convex_univ, ?_⟩
  intro y _ z _ hyz a b ha hb hab
  change ‖x - (a • y + b • z)‖ ^ 2 < a * ‖x - y‖ ^ 2 + b * ‖x - z‖ ^ 2
  rw [sqDistance_convexCombination x y z ha.le hb.le hab]
  exact sub_lt_self _ (mul_pos (mul_pos ha hb) (pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hyz)) 2))

omit [InnerProductSpace ℝ E] in
/--
Minimizing distance and minimizing its square give the same nearest points.
Math Workspace anchor: h-e015f2e8193deb79
-/
theorem isNearestPoint_iff_isMinOn_sqDistance {C : Set E} {x p : E} :
    IsNearestPoint C x p ↔ p ∈ C ∧ IsMinOn (fun y => ‖x - y‖ ^ 2) C p := by
  rw [isNearestPoint_iff_norm_le, isMinOn_iff]
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · intro h y hy
    exact pow_le_pow_left₀ (norm_nonneg _) (h y hy) 2
  · intro h y hy
    exact nonneg_le_nonneg_of_sq_le_sq (norm_nonneg _) (by simpa only [sq] using h y hy)

/--
A nonempty closed convex set in a proper real inner-product space has a unique nearest point.
Math Workspace anchor: h-e015f2e8193deb79
-/
theorem existsUnique_nearestPoint [ProperSpace E] {C : Set E} (hne : C.Nonempty)
    (hclosed : IsClosed C) (hconvex : Convex ℝ C) (x : E) : ∃! p, IsNearestPoint C x p := by
  obtain ⟨p, hp, hd⟩ := hclosed.exists_infDist_eq_dist hne x
  have hpnear : IsNearestPoint C x p := ⟨hp, by simpa only [dist_eq_norm] using hd.symm⟩
  refine ⟨p, hpnear, fun q hqnear => ?_⟩
  have hf := (strictConvexOn_sqDistance x).subset (subset_univ C) hconvex
  obtain ⟨hq, hqmin⟩ := isNearestPoint_iff_isMinOn_sqDistance.mp hqnear
  exact hf.eq_of_isMinOn hqmin (isNearestPoint_iff_isMinOn_sqDistance.mp hpnear).2 hq hp

/--
The projection onto a nonempty closed convex set.
Math Workspace anchor: h-e015f2e8193deb79
-/
def convexProjection [ProperSpace E] {C : Set E} (hne : C.Nonempty)
    (hclosed : IsClosed C) (hconvex : Convex ℝ C) (x : E) : E :=
  projectionOfUnique (existsUnique_nearestPoint hne hclosed hconvex x)

/--
The convex projection attains the nearest distance.
Math Workspace anchor: h-e015f2e8193deb79
-/
theorem convexProjection_isNearest [ProperSpace E] {C : Set E} (hne : C.Nonempty)
    (hclosed : IsClosed C) (hconvex : Convex ℝ C) (x : E) :
    IsNearestPoint C x (convexProjection hne hclosed hconvex x) :=
  (projectionOfUnique_eq_iff (existsUnique_nearestPoint hne hclosed hconvex x)).mp rfl

/--
The projection fixes any point that belongs to the set.
Math Workspace anchor: h-e015f2e8193deb79
-/
theorem convexProjection_of_mem [ProperSpace E] {C : Set E} (hne : C.Nonempty)
    (hclosed : IsClosed C) (hconvex : Convex ℝ C) {x : E} (hx : x ∈ C) :
    convexProjection hne hclosed hconvex x = x :=
  (projectionOfUnique_eq_iff (existsUnique_nearestPoint hne hclosed hconvex x)).mpr
    ⟨hx, by rw [sub_self, norm_zero, Metric.infDist_zero_of_mem hx]⟩

/--
The nearest-point condition is the nonpositive inner product along every feasible displacement.
Math Workspace anchor: h-f2453bd53bcb8055
-/
theorem isNearestPoint_iff_inner_nonpos {C : Set E} (hconvex : Convex ℝ C) {x p : E} :
    IsNearestPoint C x p ↔ p ∈ C ∧ ∀ y ∈ C, ⟪x - p, y - p⟫ ≤ 0 := by
  unfold IsNearestPoint
  exact and_congr_right fun hp => by
    rw [infDist_eq_iInf_norm, norm_eq_iInf_iff_real_inner_le_zero hconvex hp]

/--
A candidate equals the convex projection exactly when it satisfies the nearest-point condition.
Math Workspace anchor: h-f2453bd53bcb8055
-/
theorem convexProjection_eq_iff_inner_nonpos [ProperSpace E] {C : Set E} (hne : C.Nonempty)
    (hclosed : IsClosed C) (hconvex : Convex ℝ C) {x p : E} :
    convexProjection hne hclosed hconvex x = p ↔ p ∈ C ∧ ∀ y ∈ C, ⟪x - p, y - p⟫ ≤ 0 :=
  (projectionOfUnique_eq_iff (existsUnique_nearestPoint hne hclosed hconvex x)).trans
    (isNearestPoint_iff_inner_nonpos hconvex)

/--
A feasible competitor pays at least the square of its distance from the nearest point.
Math Workspace anchor: h-f2453bd53bcb8055
-/
theorem nearestPoint_sqDistance_gap {C : Set E} (hconvex : Convex ℝ C) {x p y : E}
    (hp : IsNearestPoint C x p) (hy : y ∈ C) :
    ‖x - p‖ ^ 2 + ‖y - p‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
  have hinner := ((isNearestPoint_iff_inner_nonpos hconvex).mp hp).2 y hy
  calc
    _ ≤ ‖x - p‖ ^ 2 - 2 * ⟪x - p, y - p⟫ + ‖y - p‖ ^ 2 := by linarith
    _ = ‖(x - p) - (y - p)‖ ^ 2 := (norm_sub_sq_real _ _).symm
    _ = _ := by rw [show (x - p) - (y - p) = x - y by abel]

end

end MathLibrary.Geometry.ConvexAndDiscreteGeometry
