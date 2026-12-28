import MathLibrary.Topology.CompactOpenSeriesMetric
import Mathlib.Topology.MetricSpace.Cauchy

/-!
# Completeness of the prescribed compact-open series metric

We keep the exact metric from the preceding theorem. Its individual term
bound transfers metric Cauchy sequences to Cauchy sequences for Mathlib's
actual uniformity of compact convergence. Completeness of that uniformity
gives a genuine continuous-map limit. The already proved topology equality
then gives convergence for the same explicit series metric, not a different
compatible complete metric.
-/

open Set Filter Topology Metric
open scoped Uniformity

namespace MathLibrary.Topology.CompactOpenSeriesCompleteness

open CompactOpenUniformNeighborhood CompactOpenSeriesMetric

variable {X Y : Type*} [TopologicalSpace X] [MetricSpace Y]

/-- Math Workspace anchor: h-f62ab2b2560c746d

 Every Cauchy sequence for the exact series metric has
Cauchy sup-distances on every actual compact subset of the source. -/
theorem cauchySeq_compactReadout (K : CompactExhaustion X) (F : ℕ → C(X,Y))
    (hF : @CauchySeq C(X,Y) ℕ (seriesMetric (Y := Y) K).toUniformSpace _ F)
    (L : Set X) (hL : IsCompact L) {ε : ℝ} (hε : 0 < ε) :
    ∃ N, ∀ i ≥ N, ∀ j ≥ N, compactReadout L (F i) (F j) < ε := by
  obtain ⟨n, hLK⟩ := K.exists_superset_of_isCompact hL
  have hδ : 0 < (1/2 : ℝ)^(n+1) * min 1 ε :=
    mul_pos (by positivity) (lt_min zero_lt_one hε)
  obtain ⟨N, hN⟩ :=
    (@Metric.cauchySeq_iff C(X,Y) ℕ (seriesMetric (Y := Y) K).toPseudoMetricSpace _ _ F).mp
      hF _ hδ
  exact ⟨N, fun i hi j hj =>
    compactReadout_lt_of_seriesDist_lt K n hL hLK (F i) (F j) (hN i hi j hj)⟩

theorem cauchySeq_of_seriesMetric (K : CompactExhaustion X) (F : ℕ → C(X,Y))
    (hF : @CauchySeq C(X,Y) ℕ (seriesMetric (Y := Y) K).toUniformSpace _ F) :
    @CauchySeq C(X,Y) ℕ ContinuousMap.compactConvergenceUniformSpace _ F := by
  have hb := (Metric.uniformity_basis_dist (α := Y)).compactConvergenceUniformity (α := X)
  apply hb.cauchySeq_iff.mpr
  intro p hp
  obtain ⟨N, hN⟩ := cauchySeq_compactReadout K F hF p.1 hp.1 hp.2
  refine ⟨N, fun i hi j hj => ?_⟩
  intro x hx
  exact (dist_le_compactReadout hp.1 hx (F i) (F j)).trans_lt (hN i hi j hj)

/-- Math Workspace anchor: h-f62ab2b2560c746d

 the actual dyadic series metric of the preceding theorem
is complete when the metric target is complete. -/
theorem seriesMetric_complete [LocallyCompactSpace X] [CompleteSpace Y]
    (K : CompactExhaustion X) :
    @CompleteSpace C(X,Y) (seriesMetric (Y := Y) K).toUniformSpace := by
  apply @Metric.complete_of_cauchySeq_tendsto C(X,Y) (seriesMetric (Y := Y) K).toPseudoMetricSpace
  intro F hF
  have hC := cauchySeq_of_seriesMetric K F hF
  obtain ⟨f, hf⟩ := cauchySeq_tendsto_of_complete hC
  exact ⟨f, hf⟩

end MathLibrary.Topology.CompactOpenSeriesCompleteness
