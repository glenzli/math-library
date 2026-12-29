import MathLibrary.NetworkFlow.FlowAttainment
import MathLibrary.NetworkFlow.ResidualAugmentation

/-! # Maximum real flows and minimum cuts -/

set_option autoImplicit false
set_option warningAsError true

namespace MathLibrary.NetworkFlow.Network

variable {V E : Type*} [Fintype E] [DecidableEq V] (G : Network V E)

/-- A maximum flow is feasible and dominates the values of all feasible flows. -/
def IsMaximumFlow (s t : V) (cap f : E → ℝ) : Prop :=
  G.FeasibleFlow s t cap f ∧ ∀ g, G.FeasibleFlow s t cap g → G.flow_value s g ≤ G.flow_value s f

/-- A minimum cut separates the terminals and minimizes outgoing capacity. -/
def IsMinimumCut (s t : V) (cap : E → ℝ) (S : Finset V) : Prop :=
  s ∈ S ∧ t ∉ S ∧
    ∀ U : Finset V, s ∈ U → t ∉ U → G.cut_capacity cap S ≤ G.cut_capacity cap U

/-- A maximum flow cannot reach the sink in its residual graph.

Math Workspace anchor: h-55e5018dd44e28fb -/
theorem sink_not_residual_reachable_of_maximum {s t : V} (hst : s ≠ t)
    {cap f : E → ℝ} (hf : G.IsMaximumFlow s t cap f) : ¬ G.ResidualReachable cap f s t := by
  intro walk
  obtain ⟨g, hg, improved⟩ := G.exists_improved_flow_of_residual_reachability hst hf.1 walk
  exact (not_lt_of_ge (hf.2 g hg)) improved

section ReachableCut

variable [Fintype V]

/-- The residual source set of a maximum flow is a minimum cut with the same value.

Math Workspace anchor: h-31d508f4384ead64 -/
theorem residual_source_set_of_maximum {s t : V} (hst : s ≠ t) {cap f : E → ℝ}
    (hf : G.IsMaximumFlow s t cap f) :
    G.IsMinimumCut s t cap (G.residual_source_set cap f s) ∧
      G.flow_value s f = G.cut_capacity cap (G.residual_source_set cap f s) := by
  have hs : s ∈ G.residual_source_set cap f s := G.mem_residual_source_set.mpr .refl
  have ht : t ∉ G.residual_source_set cap f s := fun member =>
    G.sink_not_residual_reachable_of_maximum hst hf (G.mem_residual_source_set.mp member)
  have equal := (G.flow_value_eq_cut_iff_residual_closed hf.1 hs ht).mpr
    (G.residual_source_set_closed cap f s)
  refine ⟨⟨hs, ht, fun U hsu htu => ?_⟩, equal⟩
  rw [← equal]
  exact G.flow_value_le_cut_capacity hf.1 hsu htu

/-- Maximum real flow and minimum cut are both attained and their values agree.

Math Workspace anchor: h-55e5018dd44e28fb -/
theorem max_flow_min_cut_real {s t : V} (hst : s ≠ t) (cap : E → ℝ) (hn : ∀ e, 0 ≤ cap e) :
    ∃ (f : E → ℝ) (S : Finset V), G.IsMaximumFlow s t cap f ∧ G.IsMinimumCut s t cap S ∧
      G.flow_value s f = G.cut_capacity cap S := by
  obtain ⟨f, hf⟩ := G.exists_maximum_flow s t cap hn
  exact ⟨f, G.residual_source_set cap f s, hf, G.residual_source_set_of_maximum hst hf⟩

/-- Every minimum cut contains the residual source set of any maximum flow.

Math Workspace anchor: h-31d508f4384ead64 -/
theorem residual_source_set_subset_minimum {s t : V} (hst : s ≠ t)
    {cap f : E → ℝ} (hf : G.IsMaximumFlow s t cap f) {U : Finset V}
    (hU : G.IsMinimumCut s t cap U) :
    G.residual_source_set cap f s ⊆ U := by
  obtain ⟨⟨hs, ht, minimal⟩, value_eq⟩ := G.residual_source_set_of_maximum hst hf
  have cuts_eq : G.cut_capacity cap (G.residual_source_set cap f s) = G.cut_capacity cap U :=
    le_antisymm (minimal U hU.1 hU.2.1) (hU.2.2 _ hs ht)
  have closed := (G.flow_value_eq_cut_iff_residual_closed hf.1 hU.1 hU.2.1).mp
    (value_eq.trans cuts_eq)
  intro v hv
  exact G.residual_reachable_mem_of_closed closed hU.1 (G.mem_residual_source_set.mp hv)

/-- The least minimum-cut source side is independent of the maximizing flow.

Math Workspace anchor: h-31d508f4384ead64 -/
theorem residual_source_set_eq_of_maxima {s t : V} (hst : s ≠ t)
    {cap f g : E → ℝ} (hf : G.IsMaximumFlow s t cap f) (hg : G.IsMaximumFlow s t cap g) :
    G.residual_source_set cap f s = G.residual_source_set cap g s := by
  exact Finset.Subset.antisymm
    (G.residual_source_set_subset_minimum hst hf (G.residual_source_set_of_maximum hst hg).1)
    (G.residual_source_set_subset_minimum hst hg (G.residual_source_set_of_maximum hst hf).1)

end ReachableCut

end MathLibrary.NetworkFlow.Network
