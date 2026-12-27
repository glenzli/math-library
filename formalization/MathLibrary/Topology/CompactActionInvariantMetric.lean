import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.Algebra.MulAction
import Mathlib.Topology.MetricSpace.Isometry

/-!
# Compatible invariant metric for a continuous compact group action
-/

open Set Topology TopologicalSpace Function

namespace MathLibrary.Topology.CompactActionInvariantMetric

variable {G X : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
  [MetricSpace X] [MulAction G X] [ContinuousSMul G X]

/-- The orbit function, in the actual compact-open space of continuous maps. -/
def orbitFunction (x : X) : C(G, X) :=
  ⟨fun g => g • x, continuous_id.smul continuous_const⟩

omit [CompactSpace G] in
theorem orbitFunction_embedding :
    IsEmbedding (orbitFunction (G := G) : X → C(G, X)) := by
  have hcont : Continuous (orbitFunction (G := G) : X → C(G, X)) :=
    ContinuousMap.continuous_of_continuous_uncurry _ (continuous_snd.smul continuous_fst)
  have hl : LeftInverse (fun f : C(G, X) => f (1 : G)) (orbitFunction (G := G)) :=
    fun x => one_smul G x
  exact hl.isEmbedding (continuous_eval_const (1 : G)) hcont

/-- Pullback of the actual uniform metric on continuous maps from the
compact domain, retaining the original topology on X. Opt-in, not an instance. -/
@[reducible] noncomputable def invariantMetric (G X : Type*) [Group G] [TopologicalSpace G]
    [CompactSpace G] [MetricSpace X] [MulAction G X] [ContinuousSMul G X] : MetricSpace X :=
  orbitFunction_embedding.comapMetricSpace (orbitFunction (G := G))

/-- Math Workspace anchor: h-8b79019dea05126a
The actual invariant metric has precisely the original topology. -/
theorem invariantMetric_topology :
    (invariantMetric G X).toUniformSpace.toTopologicalSpace =
      (inferInstance : MetricSpace X).toUniformSpace.toTopologicalSpace := rfl

/-- Math Workspace anchor: h-8b79019dea05126a
The distance of the metric is the supremum of the actual orbit distances. -/
theorem invariantMetric_dist_eq_iSup (x y : X) :
    (invariantMetric G X).toDist.dist x y = ⨆ g : G, dist (g • x) (g • y) := by
  change dist (orbitFunction (G := G) x) (orbitFunction (G := G) y) = _
  rw [ContinuousMap.dist_eq_iSup]
  rfl

/-- Math Workspace anchor: h-8b79019dea05126a
The supremum is attained, and is an upper bound on all transformed distances. -/
theorem invariantMetric_dist_max (x y : X) :
    ∃ g : G, (invariantMetric G X).toDist.dist x y = dist (g • x) (g • y) ∧
      ∀ h : G, dist (h • x) (h • y) ≤ (invariantMetric G X).toDist.dist x y := by
  have hc : Continuous (fun g : G => dist (g • x) (g • y)) :=
    (continuous_id.smul continuous_const).dist (continuous_id.smul continuous_const)
  obtain ⟨g, _, hg⟩ := (isCompact_univ : IsCompact (univ : Set G)).exists_isMaxOn
    (Set.univ_nonempty) hc.continuousOn
  change ∃ g : G, dist (orbitFunction (G := G) x) (orbitFunction (G := G) y) =
    dist (g • x) (g • y) ∧ ∀ h : G, dist (h • x) (h • y) ≤
      dist (orbitFunction (G := G) x) (orbitFunction (G := G) y)
  refine ⟨g, le_antisymm ?_ (ContinuousMap.dist_apply_le_dist (f := orbitFunction (G := G) x) (g := orbitFunction (G := G) y) g), ?_⟩
  · exact ContinuousMap.dist_le_iff_of_nonempty.mpr (fun h => hg (mem_univ h))
  · intro h
    exact ContinuousMap.dist_apply_le_dist (f := orbitFunction (G := G) x) (g := orbitFunction (G := G) y) h

/-- Math Workspace anchor: h-8b79019dea05126a
The introduced metric dominates the original distance. -/
theorem dist_le_invariantMetric (x y : X) :
    dist x y ≤ (invariantMetric G X).toDist.dist x y := by
  obtain ⟨g, hg, hmax⟩ := invariantMetric_dist_max (G := G) x y
  simpa only [one_smul] using hmax 1

/-- Math Workspace anchor: h-8b79019dea05126a
Every group element preserves the actual invariant distance. -/
theorem invariantMetric_smul (a : G) (x y : X) :
    (invariantMetric G X).toDist.dist (a • x) (a • y) =
      (invariantMetric G X).toDist.dist x y := by
  obtain ⟨g, hg, hmax⟩ := invariantMetric_dist_max (G := G) x y
  obtain ⟨k, hk, hmax'⟩ := invariantMetric_dist_max (G := G) (a • x) (a • y)
  apply le_antisymm
  · rw [hk]
    simpa only [← mul_smul] using hmax (k * a)
  · rw [hg]
    have h := hmax' (g * a⁻¹)
    simpa only [← mul_smul, mul_assoc, inv_mul_cancel, mul_one] using h

end MathLibrary.Topology.CompactActionInvariantMetric
