import MathLibrary.Topology.FiberHausdorffMetric
import Mathlib.Topology.MetricSpace.Polish
import Mathlib.Topology.Sequences

open Set Topology TopologicalSpace Filter Metric Function

namespace MathLibrary.Topology.FiberHausdorffComplete

open FiberHausdorffMetric

variable {E B : Type*} [MetricSpace E] [TopologicalSpace B]

/-- Math Workspace anchor: h-126dfe24aff5b5f6
The actual range of the nonempty compact fiber embedding is closed in the
Hausdorff metric hyperspace. This part does not require completeness. -/
theorem fiber_range_closed (f : E → B) (hp : IsProperMap f) (hs : Surjective f)
    (ho : IsOpenMap f) : IsClosed (range (fiber f hp hs)) := by
  classical
  apply IsSeqClosed.isClosed
  intro K A hK hKA
  choose b hb using hK
  obtain ⟨a, ha⟩ := A.nonempty
  have hnear (n : ℕ) : ∃ x ∈ (K n : Set E), dist a x ≤ dist A (K n) := by
    obtain ⟨x,hx,hd⟩ := (K n).isCompact.exists_infDist_eq_dist (K n).nonempty a
    refine ⟨x,hx,?_⟩
    rw [← hd, NonemptyCompacts.dist_eq]
    exact infDist_le_hausdorffDist_of_mem ha
      (hausdorffEDist_ne_top_of_nonempty_of_bounded A.nonempty (K n).nonempty
        A.isCompact.isBounded (K n).isCompact.isBounded)
  choose a' ha' hdist using hnear
  have haT : Tendsto a' atTop (𝓝 a) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [Metric.tendsto_nhds.mp hKA ε hε] with n hn
    rw [dist_comm (a' n) a]
    exact (hdist n).trans_lt (by rwa [dist_comm] at hn)
  have hba (n : ℕ) : f (a' n) = b n := by
    have h := ha' n
    rw [← hb n, coe_fiber] at h
    exact h
  have hbT : Tendsto b atTop (𝓝 (f a)) := by
    exact (hp.continuous.continuousAt.tendsto.comp haT).congr hba
  have hF : Tendsto (fiber f hp hs ∘ b) atTop (𝓝 (fiber f hp hs (f a))) :=
    (fiber_embedding f hp hs ho).continuous.continuousAt.tendsto.comp hbT
  have hK' : Tendsto K atTop (𝓝 (fiber f hp hs (f a))) := hF.congr hb
  exact ⟨f a, tendsto_nhds_unique hK' hKA⟩

/-- The exact fiber metric from Theorem 156.1, not any replacement metric,
makes the actual fiber map into an isometry. -/
theorem fiber_isometry (f : E → B) (hp : IsProperMap f) (hs : Surjective f)
    (ho : IsOpenMap f) :
    letI := fiberMetric f hp hs ho
    Isometry (fiber f hp hs) := by
  letI := fiberMetric f hp hs ho
  apply Isometry.of_dist_eq
  intro b c
  rfl

/-- Math Workspace anchor: h-126dfe24aff5b5f6
If the original metric space is complete then its quotient base is complete
for the specific Hausdorff fiber metric. -/
theorem fiberMetric_complete [CompleteSpace E] (f : E → B) (hp : IsProperMap f)
    (hs : Surjective f) (ho : IsOpenMap f) :
    @CompleteSpace B (fiberMetric f hp hs ho).toUniformSpace := by
  letI := fiberMetric f hp hs ho
  exact (completeSpace_iff_isComplete_range (fiber_isometry f hp hs ho).isUniformInducing).mpr
    (fiber_range_closed f hp hs ho).isComplete

/-- Math Workspace anchor: h-126dfe24aff5b5f6
Complete source and the five original map assumptions give a complete true
metric compatible with the original base topology and precisely the fiber
Hausdorff distance. -/
theorem exists_complete_compatible_fiberMetric [CompleteSpace E]
    (f : E → B) (hc : Continuous f) (hcl : IsClosedMap f) (hs : Surjective f)
    (ho : IsOpenMap f) (hK : ∀ b : B, IsCompact (f ⁻¹' {b})) :
    ∃ m : MetricSpace B, m.toUniformSpace.toTopologicalSpace = (‹TopologicalSpace B›) ∧
      @CompleteSpace B m.toUniformSpace ∧
      ∀ b c, @dist B m.toDist b c = hausdorffDist (f ⁻¹' {b}) (f ⁻¹' {c}) := by
  have hp := isProperMap_iff_isClosedMap_and_compact_fibers.mpr ⟨hc,hcl,hK⟩
  exact ⟨fiberMetric f hp hs ho, fiberMetric_topology f hp hs ho,
    fiberMetric_complete f hp hs ho, fiberMetric_dist f hp hs ho⟩

/-- Math Workspace anchor: h-126dfe24aff5b5f6
If the original complete metric space is separable, the base with its
original topology is Polish, as in the immediate textbook consequence. -/
theorem polish_of_openPerfect [CompleteSpace E] [SeparableSpace E]
    (f : E → B) (hp : IsProperMap f) (hs : Surjective f) (ho : IsOpenMap f) :
    PolishSpace B := by
  letI := fiberMetric f hp hs ho
  letI : CompleteSpace B := fiberMetric_complete f hp hs ho
  letI : SeparableSpace B := hs.denseRange.separableSpace hp.continuous
  infer_instance

end MathLibrary.Topology.FiberHausdorffComplete
