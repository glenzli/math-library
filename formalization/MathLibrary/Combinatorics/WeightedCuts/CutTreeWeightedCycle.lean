import MathLibrary.Combinatorics.WeightedCuts.TreeCutPath
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum

/-! # The weighted four-cycle and its explicit cut-tree certificate -/

set_option autoImplicit false
set_option warningAsError true

open Finset SimpleGraph
open scoped BigOperators

namespace MathLibrary.Combinatorics.WeightedCuts.WeightedCycle

-- Vertex indices are b, a, d, c, in the order along the proposed cut tree.
private def capacities : Fin 4 → Fin 4 → ℕ :=
  ![![0, 5, 0, 2], ![5, 0, 7, 0], ![0, 7, 0, 4], ![2, 0, 4, 0]]

private def tree_weights : Fin 4 → Fin 4 → ℕ :=
  ![![0, 7, 0, 0], ![7, 0, 9, 0], ![0, 9, 0, 6], ![0, 0, 6, 0]]

/-- The original cycle has successive edge capacities 5, 2, 4 and 7. -/
def capacity : Capacity (Fin 4) where
  weight a b := (capacities a b : ℝ)
  symm a b := congrArg (fun n : ℕ => (n : ℝ))
    ((show ∀ a b, capacities a b = capacities b a by decide) a b)
  nonneg a b := Nat.cast_nonneg _
  diagonal a := by rw [(show ∀ a, capacities a a = 0 by decide) a, Nat.cast_zero]

private def proposed_graph : SimpleGraph (Fin 4) := pathGraph 4

local instance : DecidableRel proposed_graph.Adj := fun a b =>
  decidable_of_iff _ (pathGraph_adj (u := a) (v := b)).symm

private theorem proposed_graph_tree : proposed_graph.IsTree := by
  rw [isTree_iff_connected_and_card]
  refine ⟨pathGraph_connected 3, ?_⟩
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  decide

private def cut_nat (X : Finset (Fin 4)) : ℕ :=
  ∑ a ∈ X, ∑ b ∈ Xᶜ, capacities a b

private theorem cut_nat_eq (X : Finset (Fin 4)) : capacity.cut X = (cut_nat X : ℝ) := by
  simp only [Capacity.cut, Capacity.between, capacity, cut_nat, Nat.cast_sum]

private def computed_side (a b : Fin 4) : Finset (Fin 4) :=
  univ.filter fun x => (proposed_graph.deleteEdges {s(a, b)}).Reachable a x

private theorem deleted_side_eq_computed (a b : Fin 4) :
    deleted_side proposed_graph s(a, b) a = computed_side a b := by
  ext x
  simp [computed_side, mem_deleted_side]

private theorem deleted_side_eq_computed_reverse (a b : Fin 4) :
    deleted_side proposed_graph s(a, b) b = computed_side b a := by
  have h : s(a, b) = s(b, a) := Sym2.eq_swap
  rw [h, deleted_side_eq_computed]

private theorem finite_certificate :
    ∀ a b, proposed_graph.Adj a b →
      a ∈ computed_side a b ∧ b ∉ computed_side a b ∧ cut_nat (computed_side a b) = tree_weights a b ∧
        ∀ X : Finset (Fin 4), a ∈ X → b ∉ X → tree_weights a b ≤ cut_nat X := by decide

private def weight : Sym2 (Fin 4) → ℝ :=
  Sym2.lift ⟨fun a b => (tree_weights a b : ℝ), fun a b => congrArg (fun n : ℕ => (n : ℝ))
    ((show ∀ a b, tree_weights a b = tree_weights b a by decide) a b)⟩

/-- The proposed tree has the original graph's actual minimum-cut certificate at every tree edge. 

Math Workspace anchor: h-f31a1bbf43d2b13b -/
def cut_tree : CutTree capacity where
  graph := proposed_graph
  is_tree := proposed_graph_tree
  weight := weight
  weight_nonneg e _ := by
    refine Sym2.ind (f := fun e => 0 ≤ weight e) ?_ e
    intro a b
    exact Nat.cast_nonneg (tree_weights a b)
  edge_cut {a b} hab := by
    change capacity.cut (deleted_side proposed_graph s(a, b) a) = (tree_weights a b : ℝ)
    rw [deleted_side_eq_computed, cut_nat_eq, (finite_certificate a b hab).2.2.1]
  edge_min {a b} hab := by
    change capacity.min_cut hab.ne = (tree_weights a b : ℝ)
    obtain ⟨ha, hb, hcap, hbound⟩ := finite_certificate a b hab
    apply capacity.min_cut_eq_of_bounds hab.ne
    · exact ⟨computed_side a b, ha, hb, (cut_nat_eq _).trans (congrArg (fun n : ℕ => (n : ℝ)) hcap)⟩
    · intro X hXa hXb
      rw [cut_nat_eq]
      exact_mod_cast hbound X hXa hXb

/-- Deleting the edge between b and a gives the singleton b and its complement. 

Math Workspace anchor: h-f31a1bbf43d2b13b -/
theorem first_cut :
    deleted_side cut_tree.graph s(0, 1) 0 = {0} ∧
    deleted_side cut_tree.graph s(0, 1) 1 = {1, 2, 3} ∧
    capacity.cut {0} = 7 := by
  change deleted_side proposed_graph s(0, 1) 0 = {0} ∧
    deleted_side proposed_graph s(0, 1) 1 = {1, 2, 3} ∧ capacity.cut {0} = 7
  rw [deleted_side_eq_computed_reverse, deleted_side_eq_computed, cut_nat_eq]
  exact ⟨by decide, by decide, by norm_num [show cut_nat {0} = 7 by decide]⟩

/-- Deleting the edge between a and d separates the two two-vertex sides. 

Math Workspace anchor: h-f31a1bbf43d2b13b -/
theorem middle_cut :
    deleted_side cut_tree.graph s(1, 2) 1 = {0, 1} ∧
    deleted_side cut_tree.graph s(1, 2) 2 = {2, 3} ∧
    capacity.cut {0, 1} = 9 := by
  change deleted_side proposed_graph s(1, 2) 1 = {0, 1} ∧
    deleted_side proposed_graph s(1, 2) 2 = {2, 3} ∧ capacity.cut {0, 1} = 9
  rw [deleted_side_eq_computed_reverse, deleted_side_eq_computed, cut_nat_eq]
  exact ⟨by decide, by decide, by norm_num [show cut_nat {0, 1} = 9 by decide]⟩

/-- Deleting the edge between d and c gives the singleton c and its complement. 

Math Workspace anchor: h-f31a1bbf43d2b13b -/
theorem last_cut :
    deleted_side cut_tree.graph s(2, 3) 2 = {0, 1, 2} ∧
    deleted_side cut_tree.graph s(2, 3) 3 = {3} ∧
    capacity.cut {3} = 6 := by
  change deleted_side proposed_graph s(2, 3) 2 = {0, 1, 2} ∧
    deleted_side proposed_graph s(2, 3) 3 = {3} ∧ capacity.cut {3} = 6
  rw [deleted_side_eq_computed_reverse, deleted_side_eq_computed, cut_nat_eq]
  exact ⟨by decide, by decide, by norm_num [show cut_nat {3} = 6 by decide]⟩

/-- The constructed graph is the path in the stated order and has weights seven, nine and six.

Math Workspace anchor: h-f31a1bbf43d2b13b -/
theorem cut_tree_graph_and_weights :
    cut_tree.graph = pathGraph 4 ∧
      cut_tree.weight s(0, 1) = 7 ∧ cut_tree.weight s(1, 2) = 9 ∧ cut_tree.weight s(2, 3) = 6 := by
  refine ⟨rfl, ?_, ?_, ?_⟩
  · change (tree_weights 0 1 : ℝ) = 7
    norm_num [show tree_weights 0 1 = 7 by decide]
  · change (tree_weights 1 2 : ℝ) = 9
    norm_num [show tree_weights 1 2 = 9 by decide]
  · change (tree_weights 2 3 : ℝ) = 6
    norm_num [show tree_weights 2 3 = 6 by decide]

/-- The three edge certificates attain the original minimum values for their endpoints.

Math Workspace anchor: h-f31a1bbf43d2b13b -/
theorem original_minimum_values :
    capacity.min_cut (show (0 : Fin 4) ≠ 1 by decide) = 7 ∧
      capacity.min_cut (show (1 : Fin 4) ≠ 2 by decide) = 9 ∧
      capacity.min_cut (show (2 : Fin 4) ≠ 3 by decide) = 6 :=
  ⟨(cut_tree.edge_min (show proposed_graph.Adj 0 1 by decide)).trans cut_tree_graph_and_weights.2.1,
    (cut_tree.edge_min (show proposed_graph.Adj 1 2 by decide)).trans cut_tree_graph_and_weights.2.2.1,
    (cut_tree.edge_min (show proposed_graph.Adj 2 3 by decide)).trans cut_tree_graph_and_weights.2.2.2⟩

private def positive_crossing_edges (X : Finset (Fin 4)) : Finset (Fin 4 × Fin 4) :=
  (X.product Xᶜ).filter fun e => 0 < capacities e.1 e.2

/-- Each of the three stated cuts crosses exactly the positive-capacity edges in the answer.

Math Workspace anchor: h-f31a1bbf43d2b13b -/
theorem positive_edges_across_deletion_cuts :
    positive_crossing_edges {0} = {(0, 1), (0, 3)} ∧
      positive_crossing_edges {0, 1} = {(0, 3), (1, 2)} ∧
      positive_crossing_edges {3} = {(3, 0), (3, 2)} := by decide

private def arc_capacities (vertices : List (Fin 4)) : List ℕ :=
  List.zipWith capacities vertices vertices.tail

/-- The two original cycle arcs for each proposed tree edge have the stated minimum capacities.

Math Workspace anchor: h-f31a1bbf43d2b13b -/
theorem cycle_arc_minima :
    (arc_capacities [0, 1]).min? = some 5 ∧ (arc_capacities [0, 3, 2, 1]).min? = some 2 ∧
    (arc_capacities [1, 2]).min? = some 7 ∧ (arc_capacities [1, 0, 3, 2]).min? = some 2 ∧
    (arc_capacities [2, 3]).min? = some 4 ∧ (arc_capacities [2, 1, 0, 3]).min? = some 2 := by
  decide

end MathLibrary.Combinatorics.WeightedCuts.WeightedCycle
