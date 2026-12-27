import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Nearest point projection onto a closed convex Hilbert subset

The nearest point and its variational inequality are supplied by
Mathlib. Applying that inequality at two nearest points yields the
firm estimate, hence uniqueness and nonexpansiveness. Projecting a
given ambient extension then preserves its Lipschitz bound and its
prescribed values in the convex subset.
-/

namespace MathLibrary.Analysis.ClosedConvexHilbertProjection

open Set
open scoped InnerProductSpace NNReal

variable {E : Type*} [NormedAddCommGroup E]

/-- Membership in the target set together with attaining its actual metric distance. -/
def IsNearestPointIn (C : Set E) (u p : E) : Prop :=
  p ∈ C ∧ dist u p = Metric.infDist u C

section Real

variable [InnerProductSpace ℝ E] {C : Set E} {u v p q : E}

/-- The standard variational characterization in metric-distance form. -/
theorem isNearestPointIn_iff_inner_nonpos (hC : Convex ℝ C) (hp : p ∈ C) :
    IsNearestPointIn C u p ↔ ∀ z ∈ C, ⟪u - p, z - p⟫_ℝ ≤ 0 := by
  simp only [IsNearestPointIn, hp, true_and, Metric.infDist_eq_iInf, dist_eq_norm]
  exact norm_eq_iInf_iff_real_inner_le_zero hC hp

/-- The firm inequality for two genuine nearest points of the same set. -/
theorem IsNearestPointIn.norm_sub_sq_le_inner
    (hp : IsNearestPointIn C u p) (hC : Convex ℝ C) (hq : IsNearestPointIn C v q) :
    ‖p - q‖ ^ 2 ≤ ⟪u - v, p - q⟫_ℝ := by
  have hu := (isNearestPointIn_iff_inner_nonpos hC hp.1).mp hp q hq.1
  have hv := (isNearestPointIn_iff_inner_nonpos hC hq.1).mp hq p hp.1
  have hu' : 0 ≤ ⟪u - p, p - q⟫_ℝ := by
    simpa only [show q - p = -(p - q) by abel, inner_neg_right, neg_nonpos] using hu
  calc
    ‖p - q‖ ^ 2 = ⟪p - q, p - q⟫_ℝ := (real_inner_self_eq_norm_sq _).symm
    _ ≤ ⟪u - v, p - q⟫_ℝ := by
      rw [show u - v = (u - p) - (v - q) + (p - q) by abel, inner_add_left,
        inner_sub_left (𝕜 := ℝ) (u - p) (v - q) (p - q)]
      linarith only [hu', hv]

theorem IsNearestPointIn.dist_le
    (hp : IsNearestPointIn C u p) (hC : Convex ℝ C) (hq : IsNearestPointIn C v q) :
    dist p q ≤ dist u v := by
  rw [dist_eq_norm, dist_eq_norm]
  by_cases h : ‖p - q‖ = 0
  · rw [h]
    exact norm_nonneg _
  · have hpos : 0 < ‖p - q‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h)
    have hNorm := (hp.norm_sub_sq_le_inner hC hq).trans (real_inner_le_norm (u - v) (p - q))
    rw [pow_two] at hNorm
    exact le_of_mul_le_mul_right hNorm hpos

variable [CompleteSpace E]

/-- Every point has exactly one nearest point in a nonempty closed convex subset.

Math Workspace anchor: h-2a1e93bafe37135f 最近点投影与闭凸值域
-/
theorem existsUnique_closedConvex_nearestPoint (hne : C.Nonempty)
    (hClosed : IsClosed C) (hC : Convex ℝ C) (u : E) :
    ∃! p, IsNearestPointIn C u p := by
  obtain ⟨p, hp, hmin⟩ := exists_norm_eq_iInf_of_complete_convex hne hClosed.isComplete hC u
  have hNear : IsNearestPointIn C u p :=
    ⟨hp, by simpa only [Metric.infDist_eq_iInf, dist_eq_norm] using hmin⟩
  refine ⟨p, hNear, fun q hq => dist_eq_zero.mp ?_⟩
  exact le_antisymm ((hq.dist_le hC hNear).trans_eq (dist_self _)) dist_nonneg

/-- The nearest-point projection, with its codomain the closed convex subset itself. -/
noncomputable def closedConvexProjection (hne : C.Nonempty)
    (hClosed : IsClosed C) (hC : Convex ℝ C) (u : E) : C :=
  ⟨(existsUnique_closedConvex_nearestPoint hne hClosed hC u).exists.choose,
    (existsUnique_closedConvex_nearestPoint hne hClosed hC u).exists.choose_spec.1⟩

theorem closedConvexProjection_isNearestPoint (hne : C.Nonempty)
    (hClosed : IsClosed C) (hC : Convex ℝ C) (u : E) :
    IsNearestPointIn C u (closedConvexProjection hne hClosed hC u : E) :=
  (existsUnique_closedConvex_nearestPoint hne hClosed hC u).exists.choose_spec

theorem closedConvexProjection_eq_of_isNearestPoint (hne : C.Nonempty)
    (hClosed : IsClosed C) (hC : Convex ℝ C) (hp : IsNearestPointIn C u p) :
    (closedConvexProjection hne hClosed hC u : E) = p :=
  (existsUnique_closedConvex_nearestPoint hne hClosed hC u).unique
    (closedConvexProjection_isNearestPoint hne hClosed hC u) hp

theorem closedConvexProjection_eq_self (hne : C.Nonempty)
    (hClosed : IsClosed C) (hC : Convex ℝ C) (hu : u ∈ C) :
    (closedConvexProjection hne hClosed hC u : E) = u :=
  closedConvexProjection_eq_of_isNearestPoint hne hClosed hC
    ⟨hu, (dist_self u).trans (Metric.infDist_zero_of_mem hu).symm⟩

/--
Math Workspace anchor: h-2a1e93bafe37135f 最近点投影与闭凸值域
-/
theorem closedConvexProjection_lipschitz (hne : C.Nonempty)
    (hClosed : IsClosed C) (hC : Convex ℝ C) :
    LipschitzWith 1 (closedConvexProjection hne hClosed hC) := by
  apply LipschitzWith.of_dist_le_mul
  intro u v
  rw [NNReal.coe_one, one_mul, Subtype.dist_eq]
  exact (closedConvexProjection_isNearestPoint hne hClosed hC u).dist_le hC
    (closedConvexProjection_isNearestPoint hne hClosed hC v)

/-- Compose an existing ambient extension with the projection. The
range is the subtype C, and the map agrees with each old value there. -/
theorem closedConvexProjection_comp_extension
    {M : Type*} [PseudoMetricSpace M] {A : Set M} {f : A → C} {F : M → E} {L : ℝ≥0}
    (hne : C.Nonempty) (hClosed : IsClosed C) (hC : Convex ℝ C)
    (hF : LipschitzWith L F) (hAgree : ∀ a : A, F a = (f a : E)) :
    LipschitzWith L (closedConvexProjection hne hClosed hC ∘ F) ∧
      ∀ a : A, (closedConvexProjection hne hClosed hC ∘ F) a = f a := by
  refine ⟨by simpa only [one_mul] using (closedConvexProjection_lipschitz hne hClosed hC).comp hF,
    fun a => ?_⟩
  apply Subtype.ext
  change (closedConvexProjection hne hClosed hC (F a) : E) = (f a : E)
  rw [hAgree a, closedConvexProjection_eq_self hne hClosed hC (f a).property]

end Real

section Complex

attribute [local instance] InnerProductSpace.complexToReal

variable [InnerProductSpace ℂ E] [CompleteSpace E] {C : Set E}

/-- On a complex Hilbert space, use the real inner product given by the
real part. The convexity here uses real coefficients, and the metric
and closed subset are the original ones. -/
theorem exists_complex_closedConvexProjection (hne : C.Nonempty)
    (hClosed : IsClosed C) (hC : Convex ℝ C) :
    ∃ P : E → C, LipschitzWith 1 P ∧
      (∀ u, IsNearestPointIn C u (P u : E) ∧ ∀ p, IsNearestPointIn C u p → (P u : E) = p) ∧
      ∀ u ∈ C, (P u : E) = u := by
  refine ⟨closedConvexProjection hne hClosed hC, closedConvexProjection_lipschitz hne hClosed hC,
    fun u => ⟨closedConvexProjection_isNearestPoint hne hClosed hC u, fun _ hp => ?_⟩,
    fun _ hu => closedConvexProjection_eq_self hne hClosed hC hu⟩
  exact closedConvexProjection_eq_of_isNearestPoint hne hClosed hC hp

end Complex

end MathLibrary.Analysis.ClosedConvexHilbertProjection
