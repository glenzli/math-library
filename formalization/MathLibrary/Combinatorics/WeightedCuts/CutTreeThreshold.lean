import MathLibrary.Combinatorics.WeightedCuts.TreeCutPath
import Mathlib.Data.Fintype.BigOperators

/-! # Threshold components of cut trees -/

set_option autoImplicit false
set_option warningAsError true

open Finset SimpleGraph
open scoped BigOperators

namespace MathLibrary.Combinatorics.WeightedCuts

variable {V : Type*}

private def component_darts (G : SimpleGraph V) (C : G.ConnectedComponent) :
    C.toSimpleGraph.Dart ≃ {d : G.Dart // G.connectedComponentMk d.fst = C} where
  toFun d := ⟨⟨(d.fst.val, d.snd.val), d.adj⟩, d.fst.property⟩
  invFun d :=
    ⟨(⟨d.val.fst, d.property⟩, ⟨d.val.snd, (C.mem_supp_congr_adj d.val.adj).mp d.property⟩), d.val.adj⟩
  left_inv _ := Dart.ext _ _ rfl
  right_inv _ := Subtype.ext (Dart.ext _ _ rfl)

/-- Summing the tree counts over the connected components gives the finite forest count.

Math Workspace anchor: h-02e02a4e93b1b370 -/
theorem forest_components_add_edges [Fintype V] (G : SimpleGraph V) (hG : G.IsAcyclic) :
    Nat.card G.ConnectedComponent + Nat.card G.edgeSet = Fintype.card V := by
  classical
  letI : Fintype G.ConnectedComponent := Fintype.ofFinite _
  let darts : (Σ C : G.ConnectedComponent, C.toSimpleGraph.Dart) ≃ G.Dart :=
    (Equiv.sigmaCongrRight (component_darts G)).trans
      (Equiv.sigmaFiberEquiv (fun d : G.Dart => G.connectedComponentMk d.fst))
  have sum_darts : ∑ C : G.ConnectedComponent, Fintype.card C.toSimpleGraph.Dart = Fintype.card G.Dart := by
    simpa only [Fintype.card_sigma] using Fintype.card_congr darts
  have sum_vertices : ∑ C : G.ConnectedComponent, Fintype.card C = Fintype.card V := by
    simpa only [Fintype.card_sigma] using Fintype.card_congr (Equiv.sigmaFiberEquiv G.connectedComponentMk)
  have component_count (C : G.ConnectedComponent) :
      Fintype.card C.toSimpleGraph.Dart + 2 = 2 * Fintype.card C := by
    rw [C.toSimpleGraph.dart_card_eq_twice_card_edges,
      ← (hG.isTree_connectedComponent C).card_edgeFinset, Nat.mul_add, Nat.mul_one]
  have total :
      (∑ C : G.ConnectedComponent, (Fintype.card C.toSimpleGraph.Dart + 2)) =
      ∑ C : G.ConnectedComponent, 2 * Fintype.card C :=
    sum_congr rfl (fun C _ => component_count C)
  have constant : (∑ _ : G.ConnectedComponent, (2 : ℕ)) = 2 * Fintype.card G.ConnectedComponent := by
    simp [mul_comm]
  rw [sum_add_distrib, sum_darts, G.dart_card_eq_twice_card_edges, constant, ← mul_sum, sum_vertices] at total
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← G.edgeFinset_card]
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
  rw [Nat.mul_add, add_comm]
  exact total

namespace CutTree

variable [Fintype V] [DecidableEq V] {c : Capacity V} (T : CutTree c)

/-- Retain exactly the original tree edges whose weights meet the threshold. -/
def threshold_graph (τ : ℝ) : SimpleGraph V :=
  T.graph.deleteEdges {e | T.weight e < τ}

private theorem threshold_graph_le (τ : ℝ) : T.threshold_graph τ ≤ T.graph :=
  T.graph.deleteEdges_le _

/-- The membership test for retained undirected edges.

Math Workspace anchor: h-02e02a4e93b1b370 -/
theorem mem_threshold_graph_edges (τ : ℝ) {e : Sym2 V} :
    e ∈ (T.threshold_graph τ).edgeSet ↔ e ∈ T.graph.edgeSet ∧ τ ≤ T.weight e := by
  simp [threshold_graph, edgeSet_deleteEdges]

/-- An original tree path can be traversed in the retained subgraph exactly when
all its edges meet the threshold.

Math Workspace anchor: h-02e02a4e93b1b370 -/
theorem threshold_reachable_iff_path_weights (τ : ℝ) (u v : V) :
    (T.threshold_graph τ).Reachable u v ↔
      ∀ e ∈ (T.tree_path u v).edges, τ ≤ T.weight e := by
  constructor
  · rintro ⟨p⟩ e he
    let q := p.toPath
    have hPath : (q.val.mapLe (T.threshold_graph_le τ)).IsPath :=
      q.property.mapLe (T.threshold_graph_le τ)
    have path_eq : q.val.mapLe (T.threshold_graph_le τ) = T.tree_path u v :=
      (T.is_tree.existsUnique_path u v).unique hPath (T.tree_path_is_path u v)
    rw [← path_eq, Walk.edges_mapLe_eq_edges] at he
    exact ((T.mem_threshold_graph_edges τ).mp (q.val.edges_subset_edgeSet he)).2
  · intro h
    let p := T.tree_path u v
    exact ⟨p.transfer (T.threshold_graph τ) (fun e he =>
      (T.mem_threshold_graph_edges τ).mpr ⟨p.edges_subset_edgeSet he, h e he⟩)⟩

/-- For distinct vertices, component membership agrees with the cut-value threshold.

Math Workspace anchor: h-02e02a4e93b1b370 -/
theorem threshold_same_component_iff (τ : ℝ) {u v : V} (huv : u ≠ v) :
    (T.threshold_graph τ).connectedComponentMk u = (T.threshold_graph τ).connectedComponentMk v ↔
      τ ≤ c.min_cut huv := by
  rw [ConnectedComponent.eq, T.threshold_reachable_iff_path_weights,
    T.min_cut_eq_path_bottleneck _ (T.tree_path_is_path u v) huv]
  constructor
  · intro h
    obtain ⟨e, he, hmin⟩ := T.path_bottleneck_attained (T.tree_path u v) huv
    exact (h e he).trans_eq hmin
  · exact fun h _ he => h.trans (T.path_bottleneck_le_edge (T.tree_path u v) huv he)

/-- The minimum cut between vertices from different components is strictly below the threshold.

Math Workspace anchor: h-02e02a4e93b1b370 -/
theorem threshold_different_components_iff (τ : ℝ) {u v : V} (huv : u ≠ v) :
    (T.threshold_graph τ).connectedComponentMk u ≠ (T.threshold_graph τ).connectedComponentMk v ↔
      c.min_cut huv < τ := by
  rw [ne_eq, T.threshold_same_component_iff τ huv, not_le]

/-- The retained graph is a forest with one fewer component for each retained edge.

Math Workspace anchor: h-02e02a4e93b1b370 -/
theorem threshold_forest_component_count (τ : ℝ) :
    (T.threshold_graph τ).IsAcyclic ∧
      Nat.card (T.threshold_graph τ).ConnectedComponent =
        Fintype.card V - Nat.card (T.threshold_graph τ).edgeSet := by
  have forest := T.is_tree.isAcyclic.anti (T.threshold_graph_le τ)
  have count := forest_components_add_edges (T.threshold_graph τ) forest
  exact ⟨forest, by omega⟩

end CutTree
end MathLibrary.Combinatorics.WeightedCuts
