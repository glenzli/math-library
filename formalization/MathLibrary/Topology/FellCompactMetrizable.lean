import MathLibrary.Topology.FellOnePoint
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.MetricSpace.Closeds
import Mathlib.Topology.Metrizable.Urysohn
import Mathlib.Topology.Metrizable.Uniformity

/-!
# The Fell hyperspace of a nonempty proper metric space is compact metrizable
-/

open Set Topology TopologicalSpace Metric
open scoped OnePoint

namespace MathLibrary.Topology.FellCompactMetrizable

open FellOnePoint

/-- A countable basis of the one-point compactification uses the old countable
open basis together with complements of images of integer-radius closed balls. -/
private theorem secondCountable_onePoint {X : Type*} [MetricSpace X]
    [ProperSpace X] (o : X) : SecondCountableTopology (OnePoint X) := by
  classical
  let N (n : ℕ) : Set (OnePoint X) :=
    (((↑) : X → OnePoint X) '' closedBall o n)ᶜ
  let B : Set (Set (OnePoint X)) :=
    (fun s : Set X => ((↑) : X → OnePoint X) '' s) '' countableBasis X ∪ range N
  have hBcount : B.Countable :=
    ((countable_countableBasis X).image _).union (countable_range N)
  have hB : IsTopologicalBasis B := by
    apply isTopologicalBasis_of_isOpen_of_nhds
    · rintro _ (⟨s, hs, rfl⟩ | ⟨n, rfl⟩)
      · exact OnePoint.isOpen_image_coe.mpr (isOpen_of_mem_countableBasis hs)
      · exact OnePoint.isOpen_compl_image_coe.mpr
          ⟨isClosed_closedBall, isCompact_closedBall o n⟩
    · intro z U hz ho
      induction z using OnePoint.rec
      · obtain ⟨r, hr⟩ :=
          (((OnePoint.isOpen_iff_of_mem hz).mp ho).2.isBounded).subset_closedBall o
        obtain ⟨n, hn⟩ := exists_nat_ge r
        have hsub : (((↑) : X → OnePoint X) ⁻¹' U)ᶜ ⊆ closedBall o n :=
          hr.trans (closedBall_subset_closedBall hn)
        refine ⟨N n, Or.inr ⟨n, rfl⟩, OnePoint.infty_notMem_image_coe, ?_⟩
        intro y hy
        by_contra hnot
        have hne : y ≠ (∞ : OnePoint X) := fun h => hnot (h ▸ hz)
        obtain ⟨x, rfl⟩ := OnePoint.ne_infty_iff_exists.mp hne
        exact hy ⟨x, hsub hnot, rfl⟩
      · rename_i x
        obtain ⟨s, hs, hxs, hsU⟩ :=
          (isBasis_countableBasis X).isOpen_iff.mp
            (OnePoint.continuous_coe.isOpen_preimage U ho) x hz
        refine ⟨((↑) : X → OnePoint X) '' s, Or.inl ⟨s, hs, rfl⟩, ⟨x, hxs, rfl⟩, ?_⟩
        rintro y ⟨a, ha, rfl⟩
        exact hsU ha
  exact hB.secondCountableTopology hBcount

private theorem infinityCompacts_closed {X : Type*} [TopologicalSpace X] :
    IsClosed { C : NonemptyCompacts (OnePoint X) |
      (∞ : OnePoint X) ∈ (C : Set (OnePoint X)) } := by
  convert NonemptyCompacts.isClosed_inter_nonempty_of_isClosed
    (OnePoint.isClosed_infty (X := X)) using 1
  ext C
  simp

/-- Math Workspace anchor: h-e74d7031ded80ca7
For a nonempty proper metric space, the Fell hyperspace (including its empty
closed set), with the independently generated hit/miss topology, is compact,
Hausdorff and metrizable. -/
theorem fell_compact_t2_metrizable {X : Type*} [MetricSpace X] [ProperSpace X] [Nonempty X] :
    CompactSpace (Fell X) ∧ T2Space (Fell X) ∧ MetrizableSpace (Fell X) := by
  classical
  letI : SecondCountableTopology (OnePoint X) := secondCountable_onePoint (Classical.choice inferInstance)
  letI : MetricSpace (OnePoint X) := TopologicalSpace.metrizableSpaceMetric (OnePoint X)
  haveI : CompactSpace (InfinityCompacts X) :=
    isCompact_iff_compactSpace.mp (infinityCompacts_closed (X := X)).isCompact
  obtain ⟨e, -⟩ := exists_fell_onePoint_homeomorph (X := X)
  exact ⟨e.symm.compactSpace, e.isEmbedding.t2Space, e.isEmbedding.metrizableSpace⟩

end MathLibrary.Topology.FellCompactMetrizable
