import MathLibrary.NetworkFlow.MaxFlowMinCut
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Minimum-cut source sides of a maximum flow -/

set_option autoImplicit false
set_option warningAsError true

namespace MathLibrary.NetworkFlow.Network

variable {V E : Type*} [Fintype V] (G : Network V E)

/-- Vertices that can reach the sink by residual steps, including the sink itself.

Math Workspace anchor: h-843949113c8f66fd -/
noncomputable def residual_sink_set (cap f : E → ℝ) (t : V) : Finset V := by
  classical
  exact Finset.univ.filter fun v => G.ResidualReachable cap f v t

/-- Math Workspace anchor: h-843949113c8f66fd -/
theorem mem_residual_sink_set {cap f : E → ℝ} {v t : V} :
    v ∈ G.residual_sink_set cap f t ↔ G.ResidualReachable cap f v t := by
  classical
  simp [residual_sink_set]

variable [Fintype E] [DecidableEq V]

/-- Math Workspace anchor: h-843949113c8f66fd -/
theorem residual_source_sink_disjoint {cap f : E → ℝ} {s t : V}
    (distinct : s ≠ t) (maximal : G.IsMaximumFlow s t cap f) :
    Disjoint (G.residual_source_set cap f s) (G.residual_sink_set cap f t) := by
  apply Finset.disjoint_left.mpr
  intro v fromSource toSink
  exact G.sink_not_residual_reachable_of_maximum distinct maximal
    ((G.mem_residual_source_set.mp fromSource).trans (G.mem_residual_sink_set.mp toSink))

private theorem minimum_iff_residual_closed_ends {cap f : E → ℝ} {s t : V}
    (distinct : s ≠ t) (maximal : G.IsMaximumFlow s t cap f) (U : Finset V) :
    G.IsMinimumCut s t cap U ↔ s ∈ U ∧ t ∉ U ∧ G.ResidualClosed cap f U := by
  have h := G.residual_source_set_of_maximum distinct maximal
  constructor
  · intro cut
    have same := le_antisymm (h.1.2.2 U cut.1 cut.2.1)
      (cut.2.2 _ h.1.1 h.1.2.1)
    exact ⟨cut.1, cut.2.1,
      (G.flow_value_eq_cut_iff_residual_closed maximal.1 cut.1 cut.2.1).mp (h.2.trans same)⟩
  · rintro ⟨contains, excludes, closed⟩
    have same := (G.flow_value_eq_cut_iff_residual_closed maximal.1 contains excludes).mpr closed
    exact ⟨contains, excludes, fun W hs ht => same ▸ G.flow_value_le_cut_capacity maximal.1 hs ht⟩

/-- Every minimum-cut source side contains the source-reachable set, avoids the sink-reaching
set, and is closed along the residual arrows. These three conditions also suffice.

Math Workspace anchor: h-843949113c8f66fd -/
theorem minimum_cut_source_side_iff {cap f : E → ℝ} {s t : V}
    (distinct : s ≠ t) (maximal : G.IsMaximumFlow s t cap f) (U : Finset V) :
    G.IsMinimumCut s t cap U ↔ G.residual_source_set cap f s ⊆ U ∧
      Disjoint U (G.residual_sink_set cap f t) ∧ G.ResidualClosed cap f U := by
  rw [G.minimum_iff_residual_closed_ends distinct maximal U]
  constructor
  · rintro ⟨contains, excludes, closed⟩
    refine ⟨fun v hv => G.residual_reachable_mem_of_closed closed contains
      (G.mem_residual_source_set.mp hv), Finset.disjoint_left.mpr ?_, closed⟩
    intro v inside reaches
    exact excludes (G.residual_reachable_mem_of_closed closed inside
      (G.mem_residual_sink_set.mp reaches))
  · rintro ⟨contains, avoids, closed⟩
    exact ⟨contains (G.mem_residual_source_set.mpr .refl),
      fun inside => Finset.disjoint_left.mp avoids inside (G.mem_residual_sink_set.mpr .refl), closed⟩

/-- The least and greatest minimum-cut source sides are the source-reachable set and
the complement of the sink-reaching set of the given maximum flow.

Math Workspace anchor: h-843949113c8f66fd -/
theorem minimum_cut_source_extremes {cap f : E → ℝ} {s t : V}
    (distinct : s ≠ t) (maximal : G.IsMaximumFlow s t cap f) :
    let lo := G.residual_source_set cap f s
    let hi := Finset.univ \ G.residual_sink_set cap f t
    G.IsMinimumCut s t cap lo ∧ G.IsMinimumCut s t cap hi ∧
      ∀ U, G.IsMinimumCut s t cap U → lo ⊆ U ∧ U ⊆ hi := by
  classical
  let lo := G.residual_source_set cap f s
  let hi := Finset.univ \ G.residual_sink_set cap f t
  have noPath := G.sink_not_residual_reachable_of_maximum distinct maximal
  have members (v : V) : v ∈ hi ↔ ¬ G.ResidualReachable cap f v t := by
    simp [hi, G.mem_residual_sink_set]
  have closed : G.ResidualClosed cap f hi := by
    intro v w hv arc
    exact (members w).mpr (fun path => (members v).mp hv (path.head arc))
  have maxSide : G.IsMinimumCut s t cap hi :=
    (G.minimum_iff_residual_closed_ends distinct maximal hi).mpr
      ⟨(members s).mpr noPath, fun h => (members t).mp h .refl, closed⟩
  refine ⟨(G.residual_source_set_of_maximum distinct maximal).1, maxSide, ?_⟩
  intro U minimal
  have bounds := (G.minimum_cut_source_side_iff distinct maximal U).mp minimal
  exact ⟨bounds.1, fun v hv => (members v).mpr (fun reaches =>
    Finset.disjoint_left.mp bounds.2.1 hv (G.mem_residual_sink_set.mpr reaches))⟩

end MathLibrary.NetworkFlow.Network

namespace MathLibrary.NetworkFlow.MinimumCutExample

open Network

/-- Vertices 0, 1, 2 and 3 form the chain. Vertex 4 is isolated.

Math Workspace anchor: h-843949113c8f66fd -/
def chain : Network (Fin 5) (Fin 3) where
  tail e := ⟨e.val, by omega⟩
  head e := ⟨e.val + 1, by omega⟩

/-- Math Workspace anchor: h-843949113c8f66fd -/
def units : Fin 3 → ℝ := fun _ => 1

/-- Math Workspace anchor: h-843949113c8f66fd -/
theorem chain_maximum : chain.IsMaximumFlow 0 3 units units := by
  have feasible : chain.FeasibleFlow 0 3 units units := by
    refine ⟨fun _ => ⟨zero_le_one, le_rfl⟩, ?_⟩
    intro v hs ht
    simp only [divergence, outflow, inflow, Fin.sum_univ_three]
    fin_cases v
    · exact (hs rfl).elim
    · norm_num [chain, units, Fin.ext_iff]
    · norm_num [chain, units, Fin.ext_iff]
    · exact (ht rfl).elim
    · norm_num [chain, units, Fin.ext_iff]
  have leaving : chain.leaving ({0} : Finset (Fin 5)) = {0} := by decide
  have cap : chain.cut_capacity units ({0} : Finset (Fin 5)) = 1 := by
    rw [cut_capacity, leaving]
    simp [units]
  have value : chain.flow_value 0 units = 1 := by
    norm_num [chain, units, flow_value, divergence, outflow, inflow, Fin.sum_univ_succ]
  refine ⟨feasible, fun g hg => ?_⟩
  have bound := chain.flow_value_le_cut_capacity hg (S := {0}) (by decide) (by decide)
  rwa [cap, ← value] at bound

private theorem chain_closed_iff (U : Finset (Fin 5)) :
    chain.ResidualClosed units units U ↔
      (1 ∈ U → 0 ∈ U) ∧ (2 ∈ U → 1 ∈ U) ∧ (3 ∈ U → 2 ∈ U) := by
  constructor
  · intro closed
    exact ⟨fun h => closed h (.backward 0 zero_lt_one),
      fun h => closed h (.backward 1 zero_lt_one), fun h => closed h (.backward 2 zero_lt_one)⟩
  · rintro ⟨a, b, t⟩ v w inside edge
    cases edge with
    | forward e positive => exact (lt_irrefl _ positive).elim
    | backward e positive =>
        fin_cases e
        · exact a inside
        · exact b inside
        · exact t inside

/-- The three chain prefixes, with either choice for inclusion of the isolated vertex.

Math Workspace anchor: h-843949113c8f66fd -/
def possible_sides : Finset (Finset (Fin 5)) :=
  {{0}, {0, 4}, {0, 1}, {0, 1, 4}, {0, 1, 2}, {0, 1, 2, 4}}

private theorem finset_ext_five (U W : Finset (Fin 5)) (hs : 0 ∈ U ↔ 0 ∈ W)
    (ha : 1 ∈ U ↔ 1 ∈ W) (hb : 2 ∈ U ↔ 2 ∈ W) (ht : 3 ∈ U ↔ 3 ∈ W)
    (hz : 4 ∈ U ↔ 4 ∈ W) : U = W := by
  ext v
  fin_cases v <;> assumption

/-- The chain with one isolated vertex has exactly the six stated minimum-cut source sides.

Math Workspace anchor: h-843949113c8f66fd -/
theorem chain_minimum_cut_sides (U : Finset (Fin 5)) :
    chain.IsMinimumCut 0 3 units U ↔ U ∈ possible_sides := by
  rw [chain.minimum_iff_residual_closed_ends (by decide) chain_maximum U, chain_closed_iff]
  simp only [possible_sides, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hs, ht, _, predecessors, _⟩
    by_cases ha : 1 ∈ U <;> by_cases hb : 2 ∈ U <;> by_cases hz : 4 ∈ U
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (finset_ext_five _ _ (by simp [hs]) (by simp [ha]) (by simp [hb])
          (by simp [ht]) (by simp [hz]))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        (finset_ext_five _ _ (by simp [hs]) (by simp [ha]) (by simp [hb])
          (by simp [ht]) (by simp [hz]))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inl
        (finset_ext_five _ _ (by simp [hs]) (by simp [ha]) (by simp [hb])
          (by simp [ht]) (by simp [hz])))))
    · exact Or.inr (Or.inr (Or.inl
        (finset_ext_five _ _ (by simp [hs]) (by simp [ha]) (by simp [hb])
          (by simp [ht]) (by simp [hz]))))
    · exact (ha (predecessors hb)).elim
    · exact (ha (predecessors hb)).elim
    · exact Or.inr (Or.inl
        (finset_ext_five _ _ (by simp [hs]) (by simp [ha]) (by simp [hb])
          (by simp [ht]) (by simp [hz])))
    · exact Or.inl (finset_ext_five _ _ (by simp [hs]) (by simp [ha]) (by simp [hb])
        (by simp [ht]) (by simp [hz]))
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;> decide

/-- Math Workspace anchor: h-843949113c8f66fd -/
theorem possible_sides_card : possible_sides.card = 6 := by decide

/-- Math Workspace anchor: h-843949113c8f66fd -/
theorem chain_cut_extremes :
    chain.residual_source_set units units 0 = {0} ∧
      Finset.univ \ chain.residual_sink_set units units 3 = {0, 1, 2, 4} := by
  obtain ⟨_, highMin, bounds⟩ := chain.minimum_cut_source_extremes (by decide) chain_maximum
  have left := (chain_minimum_cut_sides {0}).mpr (by decide)
  have right := (chain_minimum_cut_sides {0, 1, 2, 4}).mpr (by decide)
  refine ⟨Finset.Subset.antisymm (bounds _ left).1 ?_, Finset.Subset.antisymm ?_ (bounds _ right).2⟩
  · intro v hv
    obtain rfl := Finset.mem_singleton.mp hv
    exact chain.mem_residual_source_set.mpr .refl
  · have member := (chain_minimum_cut_sides _).mp highMin
    generalize Finset.univ \ chain.residual_sink_set units units 3 = high at member ⊢
    simp only [possible_sides, Finset.mem_insert, Finset.mem_singleton] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

end MathLibrary.NetworkFlow.MinimumCutExample
