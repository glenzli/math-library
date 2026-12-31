import MathLibrary.Combinatorics.WeightedCuts.Undirected
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Tactic.NormNum

/-! # Minimum-cut examples on four vertices -/

set_option autoImplicit false
set_option warningAsError true

open Finset
open scoped BigOperators

namespace MathLibrary.Combinatorics.WeightedCuts.Examples

private def edge_weight (a b : Fin 4) (w : ℝ) (u v : Fin 4) : ℝ :=
  (if u = a ∧ v = b then w else 0) + (if u = b ∧ v = a then w else 0)

private theorem edge_weight_symm (a b : Fin 4) (w : ℝ) (u v : Fin 4) :
    edge_weight a b w u v = edge_weight a b w v u := by
  simp only [edge_weight, and_comm, add_comm]

private theorem edge_weight_nonneg (a b u v : Fin 4) {w : ℝ} (hw : 0 ≤ w) :
    0 ≤ edge_weight a b w u v := by
  unfold edge_weight
  apply add_nonneg <;> split <;> first | exact hw | exact le_refl 0

private theorem edge_weight_diag {a b : Fin 4} (hab : a ≠ b) (w : ℝ) (u : Fin 4) :
    edge_weight a b w u u = 0 := by
  by_cases hua : u = a
  · subst u
    simp [edge_weight, hab]
  · simp [edge_weight, hua]

private def four_cycle (w01 w12 w23 w30 : ℝ)
    (h01 : 0 ≤ w01) (h12 : 0 ≤ w12) (h23 : 0 ≤ w23) (h30 : 0 ≤ w30) : Capacity (Fin 4) where
  weight u v :=
    edge_weight 0 1 w01 u v + edge_weight 1 2 w12 u v +
      edge_weight 2 3 w23 u v + edge_weight 3 0 w30 u v
  symm u v := by
    rw [edge_weight_symm 0 1 w01 u v, edge_weight_symm 1 2 w12 u v,
      edge_weight_symm 2 3 w23 u v, edge_weight_symm 3 0 w30 u v]
  nonneg u v := add_nonneg
    (add_nonneg (add_nonneg (edge_weight_nonneg 0 1 u v h01) (edge_weight_nonneg 1 2 u v h12))
      (edge_weight_nonneg 2 3 u v h23)) (edge_weight_nonneg 3 0 u v h30)
  diagonal u := by
    rw [edge_weight_diag (show (0 : Fin 4) ≠ 1 by decide),
      edge_weight_diag (show (1 : Fin 4) ≠ 2 by decide),
      edge_weight_diag (show (2 : Fin 4) ≠ 3 by decide),
      edge_weight_diag (show (3 : Fin 4) ≠ 0 by decide)]
    simp

private def crossing_weight (X : Finset (Fin 4)) (a b : Fin 4) (w : ℝ) : ℝ :=
  (if a ∈ X ∧ b ∉ X then w else 0) + (if b ∈ X ∧ a ∉ X then w else 0)

private theorem sum_ordered_edge (X : Finset (Fin 4)) (a b : Fin 4) (w : ℝ) :
    (∑ u ∈ X, ∑ v ∈ Xᶜ, if u = a ∧ v = b then w else 0) =
      if a ∈ X ∧ b ∉ X then w else 0 := by
  calc
    _ = ∑ u ∈ X, if u = a then (if b ∉ X then w else 0) else 0 := by
      refine sum_congr rfl fun u _ => ?_
      by_cases hu : u = a <;> simp [hu]
    _ = _ := by
      rw [sum_ite_eq', ← ite_and]

private theorem cut_four_cycle (X : Finset (Fin 4)) {w01 w12 w23 w30 : ℝ}
    (h01 : 0 ≤ w01) (h12 : 0 ≤ w12) (h23 : 0 ≤ w23) (h30 : 0 ≤ w30) :
    (four_cycle w01 w12 w23 w30 h01 h12 h23 h30).cut X =
      crossing_weight X 0 1 w01 + crossing_weight X 1 2 w12 +
        crossing_weight X 2 3 w23 + crossing_weight X 3 0 w30 := by
  have edge_sum (a b : Fin 4) (w : ℝ) :
      ∑ u ∈ X, ∑ v ∈ Xᶜ, edge_weight a b w u v = crossing_weight X a b w := by
    simp only [edge_weight, crossing_weight, sum_add_distrib, sum_ordered_edge]
  simp only [Capacity.cut, Capacity.between, four_cycle, sum_add_distrib, edge_sum]

/-- The unit cycle on vertices \(0,1,2,3\), in that cyclic order. -/
def unit_cycle : Capacity (Fin 4) :=
  four_cycle 1 1 1 1 zero_le_one zero_le_one zero_le_one zero_le_one

private theorem unit_cycle_left_capacity :
    unit_cycle.cut {0, 1} = 2 := by
  norm_num [unit_cycle, cut_four_cycle, crossing_weight, Fin.ext_iff]

private theorem unit_cycle_right_capacity :
    unit_cycle.cut {0, 3} = 2 := by
  norm_num [unit_cycle, cut_four_cycle, crossing_weight, Fin.ext_iff]

private theorem unit_cycle_minimum : unit_cycle.min_cut (show (0 : Fin 4) ≠ 2 by decide) = 2 := by
  apply unit_cycle.min_cut_eq_of_bounds _ ⟨{0, 1}, by decide, by decide, unit_cycle_left_capacity⟩
  intro X h0 h2
  by_cases h1 : (1 : Fin 4) ∈ X <;> by_cases h3 : (3 : Fin 4) ∈ X <;>
    norm_num [unit_cycle, cut_four_cycle, crossing_weight, h0, h1, h2, h3]

/-- The two displayed cuts of the unit cycle are both minimum, with nonempty
disagreement blocks \(\{1\}\) and \(\{3\}\) and zero capacity between them.

Math Workspace anchor: h-538ff2714ca3e7c8 -/
theorem unit_cycle_crossing_cuts :
    unit_cycle.IsMinimumCut (show (0 : Fin 4) ≠ 2 by decide) {0, 1} ∧
    unit_cycle.IsMinimumCut (show (0 : Fin 4) ≠ 2 by decide) {0, 3} ∧
    unit_cycle.cut {0, 1} = 2 ∧ unit_cycle.cut {0, 3} = 2 ∧
    (({0, 1} : Finset (Fin 4)) \ {0, 3}) = {1} ∧
    (({0, 3} : Finset (Fin 4)) \ {0, 1}) = {3} ∧ unit_cycle.weight 1 3 = 0 := by
  refine ⟨⟨by decide, by decide, unit_cycle_left_capacity.trans unit_cycle_minimum.symm⟩,
    ⟨by decide, by decide, unit_cycle_right_capacity.trans unit_cycle_minimum.symm⟩,
    unit_cycle_left_capacity, unit_cycle_right_capacity, by decide, by decide, ?_⟩
  simp only [unit_cycle, four_cycle, edge_weight]
  norm_num [Fin.ext_iff]

/-- The simple graph on the positive-capacity edges of a capacity function. -/
def positive_graph {V : Type*} (c : Capacity V) : SimpleGraph V where
  Adj u v := 0 < c.weight u v
  symm u v h := (congrArg (fun w : ℝ => 0 < w) (c.symm u v)).mp h
  loopless := ⟨fun u => by simp [c.diagonal u]⟩

private def cycle_path_via_one : (positive_graph unit_cycle).Walk 0 2 :=
  .cons (v := 1) (by
    simp only [positive_graph, unit_cycle, four_cycle, edge_weight]
    norm_num [Fin.ext_iff])
    (.cons (by
    simp only [positive_graph, unit_cycle, four_cycle, edge_weight]
    norm_num [Fin.ext_iff]) .nil)

private def cycle_path_via_three : (positive_graph unit_cycle).Walk 0 2 :=
  .cons (v := 3) (by
    simp only [positive_graph, unit_cycle, four_cycle, edge_weight]
    norm_num [Fin.ext_iff])
    (.cons (by
    simp only [positive_graph, unit_cycle, four_cycle, edge_weight]
    norm_num [Fin.ext_iff]) .nil)

/-- The two explicit paths used in the answer, with disjoint unordered edge lists.

Math Workspace anchor: h-538ff2714ca3e7c8 -/
theorem unit_cycle_edge_disjoint_paths :
    ∃ p q : (positive_graph unit_cycle).Walk 0 2,
      p.support = [0, 1, 2] ∧ q.support = [0, 3, 2] ∧
      p.IsPath ∧ q.IsPath ∧ List.Disjoint p.edges q.edges := by
  refine ⟨cycle_path_via_one, cycle_path_via_three, rfl, rfl,
    SimpleGraph.Walk.IsPath.mk' (by decide), SimpleGraph.Walk.IsPath.mk' (by decide), ?_⟩
  intro e hp hq
  have hp' : e ∈ [s((0 : Fin 4), 1), s(1, 2)] := hp
  have hq' : e ∈ [s((0 : Fin 4), 3), s(3, 2)] := hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp' hq'
  rcases hp' with hp | hp <;> rcases hq' with hq | hq <;> exact (by decide : _ ≠ _) (hp.symm.trans hq)

/-- The path \(a,u,v,b\) is numbered \(0,1,2,3\); the absent fourth edge has zero capacity. -/
def weighted_path : Capacity (Fin 4) :=
  four_cycle 3 1 3 0 (by norm_num) zero_le_one (by norm_num) (le_refl 0)

def kept : Finset (Fin 4) := {1, 2}

def kept_u : {x : Fin 4 // x ∈ kept} := ⟨1, by decide⟩

def kept_v : {x : Fin 4 // x ∈ kept} := ⟨2, by decide⟩

private theorem kept_compl : keptᶜ = {0, 3} := by decide

private theorem path_direct_weight : weighted_path.weight 1 2 = 1 := by
  simp only [weighted_path, four_cycle, edge_weight]
  norm_num [Fin.ext_iff]

/-- Math Workspace anchor: h-ad55d9056eabf20b -/
theorem path_original_minimum :
    weighted_path.min_cut (show (1 : Fin 4) ≠ 2 by decide) = 1 := by
  apply weighted_path.min_cut_eq_of_bounds _
  · refine ⟨{0, 1}, by decide, by decide, ?_⟩
    norm_num [weighted_path, cut_four_cycle, crossing_weight, Fin.ext_iff]
  · intro X hu hv
    exact path_direct_weight ▸ weighted_path.weight_le_cut hu hv

/-- The actual contracted triangle has edge weights one, three and three.

Math Workspace anchor: h-ad55d9056eabf20b -/
theorem contracted_path_capacities :
    (weighted_path.contract kept).weight (some kept_u) (some kept_v) = 1 ∧
    (weighted_path.contract kept).weight (some kept_u) none = 3 ∧
    (weighted_path.contract kept).weight (some kept_v) none = 3 := by
  refine ⟨(weighted_path.contract_kept_weight kept kept_u kept_v).trans path_direct_weight, ?_, ?_⟩
  all_goals
    rw [weighted_path.contract_outside_weight, kept_compl,
      sum_insert (show (0 : Fin 4) ∉ ({3} : Finset (Fin 4)) by decide), sum_singleton]
    simp only [weighted_path, edge_weight, four_cycle, kept_u, kept_v]
    norm_num [Fin.ext_iff]

/-- Math Workspace anchor: h-ad55d9056eabf20b -/
theorem path_contracted_cut_capacity (T : Finset (Option {x : Fin 4 // x ∈ kept}))
    (hu : some kept_u ∈ T) (hv : some kept_v ∉ T) :
    (weighted_path.contract kept).cut T = 4 := by
  rw [weighted_path.contract_cut]
  let X := Capacity.pullback kept T
  have h1 : (1 : Fin 4) ∈ X := Capacity.mem_pullback.mpr
    ((Capacity.collapse_kept kept_u.property).symm ▸ hu)
  have h2 : (2 : Fin 4) ∉ X := fun h =>
    hv ((Capacity.collapse_kept kept_v.property) ▸ Capacity.mem_pullback.mp h)
  have h0 : (0 : Fin 4) ∈ X ↔ none ∈ T := by
    change (0 : Fin 4) ∈ Capacity.pullback kept T ↔ _
    rw [Capacity.mem_pullback, Capacity.collapse_outside (show (0 : Fin 4) ∉ kept by decide)]
  have h3 : (3 : Fin 4) ∈ X ↔ none ∈ T := by
    change (3 : Fin 4) ∈ Capacity.pullback kept T ↔ _
    rw [Capacity.mem_pullback, Capacity.collapse_outside (show (3 : Fin 4) ∉ kept by decide)]
  change weighted_path.cut X = 4
  by_cases hb : (none : Option {x : Fin 4 // x ∈ kept}) ∈ T
  · have h0' := h0.mpr hb
    have h3' := h3.mpr hb
    norm_num [weighted_path, cut_four_cycle, crossing_weight, h0', h1, h2, h3']
  · have h0' : (0 : Fin 4) ∉ X := fun h => hb (h0.mp h)
    have h3' : (3 : Fin 4) ∉ X := fun h => hb (h3.mp h)
    norm_num [weighted_path, cut_four_cycle, crossing_weight, h0', h1, h2, h3']

/-- Math Workspace anchor: h-ad55d9056eabf20b -/
theorem path_contracted_minimum :
    (weighted_path.contract kept).min_cut (show some kept_u ≠ some kept_v by decide) = 4 := by
  obtain ⟨T, hu, hv, heq⟩ := (weighted_path.contract kept).min_cut_exists
    (show some kept_u ≠ some kept_v by decide)
  exact heq.symm.trans (path_contracted_cut_capacity T hu hv)

/-- Every pair crossing the kept side admits a cut of capacity three, whereas
the kept side costs six.

Math Workspace anchor: h-ad55d9056eabf20b -/
theorem path_kept_side_nonminimal :
    weighted_path.cut kept = 6 ∧
      ∀ {s t : Fin 4} (hst : s ≠ t), s ∈ kept → t ∉ kept →
        weighted_path.min_cut hst ≤ 3 ∧ ¬ weighted_path.IsMinimumCut hst kept := by
  have hS : weighted_path.cut kept = 6 := by
    norm_num [weighted_path, cut_four_cycle, crossing_weight, kept, Fin.ext_iff]
  refine ⟨hS, ?_⟩
  intro s t hst hs ht
  have ht' := mem_compl.mpr ht
  rw [kept_compl] at ht'
  have hg : weighted_path.cut {t} = 3 := by
    rcases mem_insert.mp ht' with h | h
    · subst t
      norm_num [weighted_path, cut_four_cycle, crossing_weight, Fin.ext_iff]
    · have he := mem_singleton.mp h
      subst t
      norm_num [weighted_path, cut_four_cycle, crossing_weight, Fin.ext_iff]
  have hmin := weighted_path.min_cut_le_cut_of_reverse hst (mem_singleton_self t)
    (show s ∉ ({t} : Finset (Fin 4)) from fun h => hst (mem_singleton.mp h))
  rw [hg] at hmin
  exact ⟨hmin, fun h => by linarith [h.2.2]⟩

end MathLibrary.Combinatorics.WeightedCuts.Examples
