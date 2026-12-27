import MathLibrary.Topology.CompactActionInvariantMetric
import Mathlib.Topology.MetricSpace.Cauchy

/-!
# Completeness of the compatible compact-action invariant metric
-/

open Filter Topology TopologicalSpace
open MathLibrary.Topology.CompactActionInvariantMetric

namespace MathLibrary.Topology.CompactActionInvariantComplete

variable {G X : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
    [d : MetricSpace X] [MulAction G X] [ContinuousSMul G X]

/-- Math Workspace anchor: h-fed2659e114cbfe4
A sequence Cauchy for the invariant metric is Cauchy for the original metric,
by domination of distances. -/
theorem cauchySeq_of_invariantMetric {u : ℕ → X}
    (hu : @CauchySeq X ℕ (invariantMetric G X).toUniformSpace _ u) :
    @CauchySeq X ℕ d.toUniformSpace _ u := by
  apply (@Metric.cauchySeq_iff X ℕ d.toPseudoMetricSpace _ _ u).mpr
  intro ε hε
  obtain ⟨N, hN⟩ :=
    (@Metric.cauchySeq_iff X ℕ (invariantMetric G X).toPseudoMetricSpace _ _ u).mp hu ε hε
  exact ⟨N, fun m hm n hn => (dist_le_invariantMetric (G := G) (u m) (u n)).trans_lt
    (hN m hm n hn)⟩

/-- Math Workspace anchor: h-fed2659e114cbfe4
The specified invariant metric of the preceding theorem is complete
whenever the original metric is complete. -/
theorem invariantMetric_complete [CompleteSpace X] :
    @CompleteSpace X (invariantMetric G X).toUniformSpace := by
  apply @Metric.complete_of_cauchySeq_tendsto X (invariantMetric G X).toPseudoMetricSpace
  intro u hu
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_invariantMetric (G := G) hu)
  refine ⟨x, ?_⟩
  rw [invariantMetric_topology (G := G)]
  exact hx

end MathLibrary.Topology.CompactActionInvariantComplete
