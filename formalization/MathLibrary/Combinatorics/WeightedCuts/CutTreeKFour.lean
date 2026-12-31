import MathLibrary.Combinatorics.WeightedCuts.CutTreeWeightedCycle

/-! # Distinguishing numerical tree values from cut certificates on the unit K4 -/

set_option autoImplicit false
set_option warningAsError true

open Finset SimpleGraph
open scoped BigOperators

namespace MathLibrary.Combinatorics.WeightedCuts.UnitKFour

/-- The unit-capacity complete graph on four vertices. -/
def capacity : Capacity (Fin 4) where
  weight u v := if u = v then 0 else 1
  symm u v := by
    by_cases h : u = v
    · subst v
      rfl
    · rw [if_neg h, if_neg (Ne.symm h)]
  nonneg u v := by split <;> norm_num
  diagonal _ := if_pos rfl

/-- A side of cardinality k crosses k times (4 − k) unit edges. 

Math Workspace anchor: h-b9307c9cb220cc48 -/
theorem cut_eq_card_mul (X : Finset (Fin 4)) :
    capacity.cut X = (X.card : ℝ) * ((4 - X.card : ℕ) : ℝ) := by
  calc
    capacity.cut X = ∑ u ∈ X, ∑ v ∈ Xᶜ, (1 : ℝ) := by
      refine sum_congr rfl fun u hu => sum_congr rfl fun v hv => ?_
      have hne : u ≠ v := fun h => (mem_compl.mp hv) (h ▸ hu)
      exact if_neg hne
    _ = _ := by simp [card_compl]

private theorem singleton_cut (v : Fin 4) : capacity.cut {v} = 3 := by
  rw [cut_eq_card_mul, card_singleton]
  norm_num

/-- Every pair of distinct original vertices has cut value three. 

Math Workspace anchor: h-b9307c9cb220cc48 -/
theorem min_cut_eq_three {u v : Fin 4} (huv : u ≠ v) : capacity.min_cut huv = 3 := by
  apply capacity.min_cut_eq_of_bounds huv ⟨{u}, by simp, by simpa [eq_comm] using huv, singleton_cut u⟩
  intro X hu hv
  have hpos := card_pos.mpr (show X.Nonempty from ⟨u, hu⟩)
  have hposCom := card_pos.mpr (show (Xᶜ).Nonempty from ⟨v, mem_compl.mpr hv⟩)
  rw [card_compl, Fintype.card_fin] at hposCom
  have hcard : X.card = 1 ∨ X.card = 2 ∨ X.card = 3 := by omega
  rcases hcard with h | h | h <;> rw [cut_eq_card_mul, h] <;> norm_num

private theorem path_is_tree : (pathGraph 4).IsTree :=
  WeightedCycle.cut_tree_graph_and_weights.1 ▸ WeightedCycle.cut_tree.is_tree

/-- With all weights three, the minimum on the unique path gives the right value for every query. 

Math Workspace anchor: h-b9307c9cb220cc48 -/
theorem path_represents_minimum_values {u v : Fin 4} (huv : u ≠ v) :
    ∃! p : (pathGraph 4).Walk u v, p.IsPath ∧
      IsLeast {w : ℝ | ∃ e ∈ p.edges, (3 : ℝ) = w} (capacity.min_cut huv) := by
  obtain ⟨p, hp, unique⟩ := path_is_tree.existsUnique_path u v
  refine ⟨p, ⟨hp, ?_⟩, fun q hq => unique q hq.1⟩
  have nonempty : p.edges ≠ [] := Walk.edges_eq_nil.not.mpr (Walk.not_nil_of_ne huv)
  rw [min_cut_eq_three]
  exact ⟨⟨p.edges.head nonempty, List.head_mem nonempty, rfl⟩,
    fun _ ⟨_, _, heq⟩ => heq.le⟩

/-- Removing the middle edge of the path produces the two actual two-vertex sides.

Math Workspace anchor: h-b9307c9cb220cc48 -/
theorem middle_sides :
    deleted_side (pathGraph 4) s(1, 2) 1 = {0, 1} ∧
      deleted_side (pathGraph 4) s(1, 2) 2 = {2, 3} := by
  simpa only [WeightedCycle.cut_tree_graph_and_weights.1] using
    And.intro WeightedCycle.middle_cut.1 WeightedCycle.middle_cut.2.1

/-- The path's middle deletion cut has capacity four and violates the cut-tree condition. 

Math Workspace anchor: h-b9307c9cb220cc48 -/
theorem unit_path_has_no_cut_certificates :
    capacity.cut (deleted_side (pathGraph 4) s(1, 2) 1) = 4 ∧
    ¬ ∃ T : CutTree capacity, T.graph = pathGraph 4 ∧ ∀ e ∈ T.graph.edgeSet, T.weight e = 3 := by
  have cut_four : capacity.cut (deleted_side (pathGraph 4) s(1, 2) 1) = 4 := by
    rw [middle_sides.1, cut_eq_card_mul]
    norm_num [show ({0, 1} : Finset (Fin 4)).card = 2 by decide]
  refine ⟨cut_four, ?_⟩
  rintro ⟨T, hT, hW⟩
  have middle : T.graph.Adj 1 2 := hT.symm ▸ (pathGraph_adj.mpr (Or.inl rfl))
  have edge_value := T.edge_cut middle
  rw [hT, cut_four, hW s(1, 2) middle] at edge_value
  norm_num at edge_value

/-- The unit graph's proposed cut tree is the star centered at zero. -/
def star_graph : SimpleGraph (Fin 4) where
  Adj u v := u ≠ v ∧ (u = 0 ∨ v = 0)
  symm _ _ h := ⟨h.1.symm, h.2.symm⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

local instance : DecidableRel star_graph.Adj := fun u v =>
  inferInstanceAs (Decidable (u ≠ v ∧ (u = 0 ∨ v = 0)))

private theorem star_is_tree : star_graph.IsTree := by
  rw [isTree_iff_connected_and_card]
  constructor
  · have from_center (w : Fin 4) : star_graph.Reachable 0 w := by
      by_cases h : w = 0
      · subst w
        exact .rfl
      · exact (show star_graph.Adj 0 w from ⟨Ne.symm h, Or.inl rfl⟩).reachable
    exact ⟨fun a b => (from_center a).symm.trans (from_center b)⟩
  · rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    decide

private theorem star_leaf_side {v : Fin 4} (hv : v ≠ 0) : deleted_side star_graph s(v, 0) v = {v} := by
  have reach :
      ∀ v : Fin 4, v ≠ 0 → ∀ w : Fin 4, (star_graph.deleteEdges {s(v, 0)}).Reachable v w ↔ w = v := by
    decide
  ext w
  exact ((mem_deleted_side star_graph).trans (reach v hv w)).trans mem_singleton.symm

private theorem star_edge_cut {u v : Fin 4} (hab : star_graph.Adj u v) :
    capacity.cut (deleted_side star_graph s(u, v) u) = 3 := by
  rcases hab.2 with h | h
  · subst u
    have swap : s((0 : Fin 4), v) = s(v, 0) := Sym2.eq_swap
    rw [swap, deleted_sides_complement star_is_tree hab.symm, capacity.cut_compl, star_leaf_side hab.1.symm]
    exact singleton_cut v
  · subst v
    rw [star_leaf_side hab.1]
    exact singleton_cut u

/-- The actual star gives the required cut certificates on the unit K4. 

Math Workspace anchor: h-b9307c9cb220cc48 -/
def star_cut_tree : CutTree capacity where
  graph := star_graph
  is_tree := star_is_tree
  weight := fun _ => 3
  weight_nonneg _ _ := by norm_num
  edge_cut hab := star_edge_cut hab
  edge_min hab := min_cut_eq_three hab.ne

/-- Deleting a star edge isolates its leaf and gives the endpoint minimum value. 

Math Workspace anchor: h-b9307c9cb220cc48 -/
theorem star_certificate {v : Fin 4} (hv : v ≠ 0) :
    let X := deleted_side star_cut_tree.graph s(v, 0) v
    X = {v} ∧ capacity.cut X = 3 ∧ capacity.IsMinimumCut hv X := by
  let X := deleted_side star_graph s(v, 0) v
  have hx : X = {v} := star_leaf_side hv
  have hcap : capacity.cut X = 3 := hx.symm ▸ singleton_cut v
  exact ⟨hx, hcap, by
    change capacity.IsMinimumCut hv X
    rw [hx]
    exact ⟨by simp, by simpa [eq_comm] using hv, (singleton_cut v).trans (min_cut_eq_three hv).symm⟩⟩

end MathLibrary.Combinatorics.WeightedCuts.UnitKFour
