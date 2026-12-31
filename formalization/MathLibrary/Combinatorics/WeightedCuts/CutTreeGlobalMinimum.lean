import MathLibrary.Combinatorics.WeightedCuts.TreeCutPath

/-! # The global minimum cut of a graph with a cut tree -/

set_option autoImplicit false
set_option warningAsError true

open Finset SimpleGraph

namespace MathLibrary.Combinatorics.WeightedCuts.CutTree

variable {V : Type*} [Fintype V] [DecidableEq V] {c : Capacity V} (T : CutTree c)

private noncomputable def edge_weights : Finset ℝ := by
  classical
  exact (univ.filter (fun e => e ∈ T.graph.edgeSet)).image T.weight

private theorem mem_edge_weights {w : ℝ} :
    w ∈ T.edge_weights ↔ ∃ e ∈ T.graph.edgeSet, T.weight e = w := by
  classical
  simp [edge_weights]

private theorem edge_weights_nonempty (hV : 2 ≤ Fintype.card V) : T.edge_weights.Nonempty := by
  letI : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp hV
  obtain ⟨a⟩ := T.is_tree.connected.nonempty
  obtain ⟨b, hab⟩ := T.is_tree.connected.preconnected.exists_adj_of_nontrivial a
  exact ⟨T.weight s(a, b), T.mem_edge_weights.mpr ⟨s(a, b), hab, rfl⟩⟩

/-- The minimum of the actual tree-edge weights. -/
noncomputable def min_edge_weight (hV : 2 ≤ Fintype.card V) : ℝ :=
  T.edge_weights.min' (T.edge_weights_nonempty hV)

private theorem min_edge_weight_le (hV : 2 ≤ Fintype.card V) {e : Sym2 V}
    (he : e ∈ T.graph.edgeSet) : T.min_edge_weight hV ≤ T.weight e :=
  min'_le _ _ (T.mem_edge_weights.mpr ⟨e, he, rfl⟩)

/-- Deleting an actual minimum-weight tree edge gives a nontrivial cut
attaining the minimum tree-edge weight.

Math Workspace anchor: h-c5b9bbb78f696d0f -/
theorem min_edge_weight_attained_by_cut (hV : 2 ≤ Fintype.card V) :
    ∃ (a b : V) (_ : T.graph.Adj a b),
      let X := deleted_side T.graph s(a, b) a
      X.Nonempty ∧ Xᶜ.Nonempty ∧ c.cut X = T.min_edge_weight hV := by
  obtain ⟨e, he, heq⟩ := T.mem_edge_weights.mp (min'_mem _ (T.edge_weights_nonempty hV))
  revert he heq
  refine Sym2.ind (f := fun e => e ∈ T.graph.edgeSet → T.weight e = T.min_edge_weight hV → _) ?_ e
  intro a b he heq
  have hab : T.graph.Adj a b := he
  let X := deleted_side T.graph s(a, b) a
  have ha : a ∈ X := (mem_deleted_side T.graph).mpr .rfl
  have hb : b ∉ X := fun h => delete_edge_not_reachable T.is_tree hab ((mem_deleted_side T.graph).mp h)
  exact ⟨a, b, hab, ⟨a, ha⟩, ⟨b, mem_compl.mpr hb⟩, (T.edge_cut hab).trans heq⟩

/-- The least nontrivial cut capacity is attained and equals the lightest tree edge.

Math Workspace anchor: h-c5b9bbb78f696d0f -/
theorem min_edge_weight_is_global_minimum (hV : 2 ≤ Fintype.card V) :
    IsLeast {w | ∃ X : Finset V, X.Nonempty ∧ Xᶜ.Nonempty ∧ c.cut X = w} (T.min_edge_weight hV) := by
  constructor
  · obtain ⟨a, b, _, hin, hout, heq⟩ := T.min_edge_weight_attained_by_cut hV
    exact ⟨deleted_side T.graph s(a, b) a, hin, hout, heq⟩
  · rintro w ⟨X, ⟨a, ha⟩, ⟨b, hb⟩, rfl⟩
    have hnot := mem_compl.mp hb
    have hab : a ≠ b := fun he => hnot (he ▸ ha)
    let p := T.tree_path a b
    obtain ⟨e, he, heq⟩ := T.path_bottleneck_attained p hab
    calc
      T.min_edge_weight hV ≤ T.weight e := T.min_edge_weight_le hV (p.edges_subset_edgeSet he)
      _ = T.path_bottleneck p hab := heq
      _ = c.min_cut hab := (T.min_cut_eq_path_bottleneck p (T.tree_path_is_path a b) hab).symm
      _ ≤ c.cut X := c.min_cut_le_cut hab ha hnot

/-- A heavier tree edge gives a minimum cut for its endpoints and a capacity
strictly greater than the global minimum.

Math Workspace anchor: h-c5b9bbb78f696d0f -/
theorem heavier_edge_cut_minimum_for_ends (hV : 2 ≤ Fintype.card V) {a b : V}
    (hab : T.graph.Adj a b) (hne : T.weight s(a, b) ≠ T.min_edge_weight hV) :
    let X := deleted_side T.graph s(a, b) a
    c.IsMinimumCut hab.ne X ∧ T.min_edge_weight hV < c.cut X := by
  let X := deleted_side T.graph s(a, b) a
  have ha : a ∈ X := (mem_deleted_side T.graph).mpr .rfl
  have hb : b ∉ X := fun h => delete_edge_not_reachable T.is_tree hab ((mem_deleted_side T.graph).mp h)
  have hlt := (T.min_edge_weight_le hV (e := s(a, b)) hab).lt_of_ne hne.symm
  exact ⟨⟨ha, hb, (T.edge_cut hab).trans (T.edge_min hab).symm⟩, hlt.trans_eq (T.edge_cut hab).symm⟩

end MathLibrary.Combinatorics.WeightedCuts.CutTree
