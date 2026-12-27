import Mathlib.Topology.MetricSpace.Closeds
import Mathlib.Topology.Sets.VietorisTopology
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Separation.Regular
import Mathlib.Tactic.Push

/-!
# Closedness of the connected compact hyperspace

We use the existing Hausdorff metric on nonempty compact sets and its
Vietoris topology. The new result is the closedness of the continuum subspace.
-/

open Set Filter Topology TopologicalSpace

namespace MathLibrary.Topology.ConnectedHyperspace

variable {X : Type*} [MetricSpace X]

/-- Math Workspace anchor: h-065380f172e36383
The family of nonempty compact connected sets is closed in the Hausdorff
hyperspace. The proof in fact does not require compactness of the ambient space. -/
theorem isClosed_setOf_connected :
    IsClosed {K : NonemptyCompacts X | IsConnected (K : Set X)} := by
  classical
  rw [← isOpen_compl_iff]
  refine isOpen_iff_forall_mem_open.mpr ?_
  intro A hA
  have hnot : ¬ IsPreconnected (A : Set X) := by
    intro hp
    exact hA ⟨A.nonempty, hp⟩
  rw [isPreconnected_iff_subset_of_fully_disjoint_closed A.isCompact.isClosed] at hnot
  push Not at hnot
  obtain ⟨C, D, hC, hD, hcover, hCD, hnC, hnD⟩ := hnot
  obtain ⟨U, V, hU, hV, hCU, hDV, hUV⟩ := normal_separation hC hD hCD
  let W : Set (NonemptyCompacts X) :=
    ({K | (K : Set X) ⊆ U ∪ V} ∩ {K | ((K : Set X) ∩ U).Nonempty}) ∩
      {K | ((K : Set X) ∩ V).Nonempty}
  refine ⟨W, ?_, ?_, ?_⟩
  · intro B hB hb
    obtain ⟨⟨hcov, hhitU⟩, hhitV⟩ := hB
    obtain ⟨z, _, hz⟩ := hb.isPreconnected U V hU hV hcov hhitU hhitV
    exact (Set.disjoint_left.mp hUV) hz.1 hz.2
  · exact (NonemptyCompacts.isOpen_subsets_of_isOpen (hU.union hV) |>.inter
        (NonemptyCompacts.isOpen_inter_nonempty_of_isOpen hU)).inter
        (NonemptyCompacts.isOpen_inter_nonempty_of_isOpen hV)
  · refine ⟨⟨hcover.trans (Set.union_subset_union hCU hDV), ?_⟩, ?_⟩
    · obtain ⟨a, haA, haD⟩ := Set.not_subset.mp hnD
      exact ⟨a, haA, hCU ((hcover haA).resolve_right haD)⟩
    · obtain ⟨a, haA, haC⟩ := Set.not_subset.mp hnC
      exact ⟨a, haA, hDV ((hcover haA).resolve_left haC)⟩

/-- Math Workspace anchor: h-065380f172e36383
A Hausdorff-convergent sequence of nonempty compact connected sets has a connected limit. -/
theorem connected_of_tendsto (A : ℕ → NonemptyCompacts X) (K : NonemptyCompacts X)
    (hA : ∀ n, IsConnected (A n : Set X)) (hlim : Tendsto A atTop (𝓝 K)) :
    IsConnected (K : Set X) :=
  isClosed_setOf_connected.mem_of_tendsto hlim (Eventually.of_forall hA)

/-- Math Workspace anchor: h-065380f172e36383
For compact ambient metric spaces the connected compact hyperspace is compact. -/
theorem isCompact_setOf_connected [CompactSpace X] :
    IsCompact {K : NonemptyCompacts X | IsConnected (K : Set X)} :=
  isClosed_setOf_connected.isCompact

end MathLibrary.Topology.ConnectedHyperspace

