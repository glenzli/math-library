import MathLibrary.Combinatorics.WeightedCuts.Undirected
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum

/-! # Positive-capacity paths and the unit route-packing witness -/

set_option autoImplicit false
set_option warningAsError true

open Finset MathLibrary.NetworkFlow
open scoped BigOperators

namespace MathLibrary.Combinatorics.WeightedCuts

variable {V : Type*}

/-- Directed arcs of a path whose preceding vertices are stored in reverse order. -/
def path_arcs : V → List V → List (V × V)
  | _, [] => []
  | v, u :: earlier => (u, v) :: path_arcs u earlier

private theorem simple_relation_path_crosses [DecidableEq V] {r : V → V → Prop}
    {s t : V} {earlier : List V} (p : SimpleRelationPath r s t earlier)
    {X : Finset V} (hs : s ∈ X) (ht : t ∉ X) :
    ∃ u ∈ X, ∃ v ∉ X, (u, v) ∈ path_arcs t earlier ∧ r u v := by
  revert ht
  induction p with
  | start =>
      intro ht
      exact (ht hs).elim
  | @extend u v earlier _ step _ ih =>
      intro hv
      by_cases hu : u ∈ X
      · exact ⟨u, hu, v, hv, List.mem_cons_self, step⟩
      · obtain ⟨a, ha, b, hb, hab, hstep⟩ := ih hu
        exact ⟨a, ha, b, hb, List.mem_cons_of_mem _ hab, hstep⟩

/-- The stored path is simple and traverses only edges of positive capacity. -/
structure PositivePath (c : Capacity V) (s t : V) where
  earlier : List V
  simple : SimpleRelationPath (fun u v => 0 < c.weight u v) s t earlier

namespace PositivePath

variable {c : Capacity V} {s t : V}

def arcs (p : PositivePath c s t) : List (V × V) :=
  path_arcs t p.earlier

theorem crosses [DecidableEq V] (p : PositivePath c s t) {X : Finset V}
    (hs : s ∈ X) (ht : t ∉ X) :
    ∃ u ∈ X, ∃ v ∉ X, (u, v) ∈ p.arcs ∧ 0 < c.weight u v :=
  simple_relation_path_crosses p.simple hs ht

end PositivePath

namespace Capacity

variable [Fintype V] [DecidableEq V] (c : Capacity V)

/-- The vertices reachable on positive-capacity edges from the given source. -/
noncomputable def positive_component (s : V) : Finset V := by
  classical
  exact univ.filter fun v => Relation.ReflTransGen (fun u w => 0 < c.weight u w) s v

omit [DecidableEq V] in
theorem mem_positive_component {s v : V} :
    v ∈ c.positive_component s ↔
      Relation.ReflTransGen (fun u w => 0 < c.weight u w) s v := by
  classical
  simp [positive_component]

/-- Math Workspace anchor: h-6943d09295f9e389 -/
theorem cut_positive_component (s : V) : c.cut (c.positive_component s) = 0 := by
  rw [cut, between_eq_zero_iff]
  intro u hu v hv
  exact (le_of_not_gt fun h => (mem_compl.mp hv) (c.mem_positive_component.mpr
    ((c.mem_positive_component.mp hu).tail h))).antisymm (c.nonneg u v)

/-- Math Workspace anchor: h-6943d09295f9e389 -/
theorem min_cut_order_spec {s t : V} (hst : s ≠ t) :
    IsLeast {a | ∃ X : Finset V, s ∈ X ∧ t ∉ X ∧ c.cut X = a} (c.min_cut hst) ∧
      (∀ X : Finset V, (s ∈ X ∧ t ∉ X) ∨ (t ∈ X ∧ s ∉ X) → c.min_cut hst ≤ c.cut X) ∧
      c.min_cut hst = c.min_cut hst.symm := by
  refine ⟨⟨c.min_cut_exists hst, ?_⟩, ?_, c.min_cut_symm hst⟩
  · rintro a ⟨X, hs, ht, rfl⟩
    exact c.min_cut_le_cut hst hs ht
  · rintro X (⟨hs, ht⟩ | ⟨ht, hs⟩)
    · exact c.min_cut_le_cut hst hs ht
    · exact c.min_cut_le_cut_of_reverse hst ht hs

/-- Positivity is equivalent to a simple path on the positive-capacity graph.

Math Workspace anchor: h-6943d09295f9e389 -/
theorem min_cut_pos_iff_path {s t : V} (hst : s ≠ t) :
    0 < c.min_cut hst ↔ Nonempty (PositivePath c s t) := by
  constructor
  · intro hpos
    have ht : t ∈ c.positive_component s := by
      by_contra h
      have hsource : s ∈ c.positive_component s := c.mem_positive_component.mpr .refl
      have hcut := c.min_cut_le_cut hst hsource h
      rw [c.cut_positive_component s] at hcut
      exact (not_le_of_gt hpos) hcut
    obtain ⟨earlier, hp⟩ := refl_trans_gen_iff_simple_path.mp (c.mem_positive_component.mp ht)
    exact ⟨⟨earlier, hp⟩⟩
  · rintro ⟨p⟩
    obtain ⟨X, hs, ht, hX⟩ := c.min_cut_exists hst
    obtain ⟨u, hu, v, hv, _, hpos⟩ := p.crosses hs ht
    exact (hpos.trans_le (c.weight_le_cut hu hv)).trans_eq hX

/-- Math Workspace anchor: h-6943d09295f9e389 -/
theorem min_cut_eq_zero_iff_no_path {s t : V} (hst : s ≠ t) :
    c.min_cut hst = 0 ↔ ¬ Nonempty (PositivePath c s t) := by
  rw [← c.min_cut_pos_iff_path hst, not_lt]
  obtain ⟨X, _, _, hX⟩ := c.min_cut_exists hst
  have hnonneg : 0 ≤ c.min_cut hst := hX ▸ c.between_nonneg X Xᶜ
  exact ⟨le_of_eq, fun h => h.antisymm hnonneg⟩

end Capacity

section UseCount

variable {c : Capacity V} {s t : V} [DecidableEq V]

/-- A path contributes once to the count of an unordered edge in either orientation.
The list of paths can have repeated entries. -/
def edge_uses (paths : List (PositivePath c s t)) (u v : V) : ℕ :=
  (paths.map fun p => if (u, v) ∈ p.arcs ∨ (v, u) ∈ p.arcs then 1 else 0).sum

def IsUnitPacking (paths : List (PositivePath c s t)) : Prop :=
  ∀ u v, (edge_uses paths u v : ℝ) ≤ c.weight u v

private theorem single_path_crossing_uses [Fintype V] (p : PositivePath c s t)
    {X : Finset V} (hs : s ∈ X) (ht : t ∉ X) :
    (1 : ℝ) ≤ ∑ u ∈ X, ∑ v ∈ Xᶜ, if (u, v) ∈ p.arcs ∨ (v, u) ∈ p.arcs then 1 else 0 := by
  let uses (u v : V) : ℝ := if (u, v) ∈ p.arcs ∨ (v, u) ∈ p.arcs then 1 else 0
  obtain ⟨u, hu, v, hv, hArc, _⟩ := p.crosses hs ht
  have hOne : uses u v = 1 := if_pos (.inl hArc)
  have hn (a b : V) : 0 ≤ uses a b := by
    dsimp [uses]
    split
    · exact zero_le_one
    · exact le_rfl
  change (1 : ℝ) ≤ ∑ a ∈ X, ∑ b ∈ Xᶜ, uses a b
  rw [← hOne]
  exact (single_le_sum (fun b _ => hn u b) (mem_compl.mpr hv)).trans
    (single_le_sum (fun a _ => sum_nonneg fun b _ => hn a b) hu)

private theorem packing_length_le_crossing_uses [Fintype V]
    (paths : List (PositivePath c s t)) {X : Finset V} (hs : s ∈ X) (ht : t ∉ X) :
    (paths.length : ℝ) ≤ ∑ u ∈ X, ∑ v ∈ Xᶜ, (edge_uses paths u v : ℝ) := by
  induction paths with
  | nil => simp [edge_uses]
  | cons p paths ih =>
      have hp := single_path_crossing_uses p hs ht
      have h := add_le_add hp ih
      simpa only [edge_uses, List.length_cons, Nat.cast_succ, List.map_cons,
        List.sum_cons, Nat.cast_add, Nat.cast_ite, Nat.cast_zero, Nat.cast_one,
        sum_add_distrib, zero_add, add_comm (1 : ℝ)] using h

/-- Every separating cut gives an upper bound on any feasible list of simple paths.

Math Workspace anchor: h-81f1d490e16bf18e -/
theorem packing_length_le_cut [Fintype V] {paths : List (PositivePath c s t)}
    (hp : IsUnitPacking paths) {X : Finset V} (hs : s ∈ X) (ht : t ∉ X) :
    (paths.length : ℝ) ≤ c.cut X :=
  (packing_length_le_crossing_uses paths hs ht).trans
    (sum_le_sum fun u _ => sum_le_sum fun v _ => hp u v)

end UseCount

namespace PathPackingExample

private def weights : Fin 4 → Fin 4 → ℕ :=
  ![![0, 2, 0, 4], ![2, 0, 3, 0], ![0, 3, 0, 1], ![4, 0, 1, 0]]

/-- Vertices \(s,a,t,b\) are represented by \(0,1,2,3\) in that order. -/
def capacity : Capacity (Fin 4) where
  weight u v := (weights u v : ℝ)
  symm u v := congrArg (fun n : ℕ => (n : ℝ))
    ((show ∀ x y, weights x y = weights y x by decide) u v)
  nonneg u v := Nat.cast_nonneg (weights u v)
  diagonal u := by
    rw [(show ∀ x, weights x x = 0 by decide) u, Nat.cast_zero]

def via_a : PositivePath capacity 0 2 :=
  ⟨[1, 0], .extend
    (.extend .start (by change (0 : ℝ) < 2; norm_num) (by decide))
    (by change (0 : ℝ) < 3; norm_num) (by decide)⟩

def via_b : PositivePath capacity 0 2 :=
  ⟨[3, 0], .extend
    (.extend .start (by change (0 : ℝ) < 4; norm_num) (by decide))
    (by
      change 0 < (weights 3 2 : ℝ)
      rw [show weights 3 2 = 1 by decide, Nat.cast_one]
      exact zero_lt_one) (by decide)⟩

def family : List (PositivePath capacity 0 2) :=
  [via_a, via_a, via_b]

/-- The source's route list, including the repeated route, and all four usages.

Math Workspace anchor: h-81f1d490e16bf18e -/
theorem family_certificate :
    via_a.arcs = [(1, 2), (0, 1)] ∧ via_b.arcs = [(3, 2), (0, 3)] ∧
      edge_uses family 0 1 = 2 ∧ edge_uses family 1 2 = 2 ∧
      edge_uses family 0 3 = 1 ∧ edge_uses family 3 2 = 1 ∧ IsUnitPacking family := by
  refine ⟨rfl, rfl, by decide, by decide, by decide, by decide, ?_⟩
  intro u v
  have h := (show ∀ a b, edge_uses family a b ≤ weights a b by decide) u v
  change (edge_uses family u v : ℝ) ≤ (weights u v : ℝ)
  exact_mod_cast h

/-- Math Workspace anchor: h-81f1d490e16bf18e -/
theorem cut_capacity : capacity.cut {0, 3} = 3 := by
  have hcompl : ({0, 3} : Finset (Fin 4))ᶜ = {1, 2} := by decide
  rw [Capacity.cut, hcompl, Capacity.between]
  simp only [sum_insert (show (0 : Fin 4) ∉ ({3} : Finset (Fin 4)) by decide),
    sum_insert (show (1 : Fin 4) ∉ ({2} : Finset (Fin 4)) by decide), sum_singleton]
  change (weights 0 1 : ℝ) + (weights 0 2 : ℝ) + ((weights 3 1 : ℝ) + (weights 3 2 : ℝ)) = 3
  rw [show weights 0 1 = 2 by decide, show weights 0 2 = 0 by decide,
    show weights 3 1 = 0 by decide, show weights 3 2 = 1 by decide]
  norm_num

/-- Both the path family and the separating cut attain the same optimum.

Math Workspace anchor: h-81f1d490e16bf18e -/
theorem optimal_family_and_cut :
    IsUnitPacking family ∧ family.length = 3 ∧ capacity.cut {0, 3} = 3 ∧
      capacity.IsMinimumCut (show (0 : Fin 4) ≠ 2 by decide) {0, 3} ∧
      ∀ paths : List (PositivePath capacity 0 2), IsUnitPacking paths → paths.length ≤ 3 := by
  have hp := family_certificate.2.2.2.2.2.2
  have hmin : capacity.min_cut (show (0 : Fin 4) ≠ 2 by decide) = 3 := by
    apply capacity.min_cut_eq_of_bounds _ ⟨{0, 3}, by decide, by decide, cut_capacity⟩
    intro X hs ht
    exact packing_length_le_cut hp hs ht
  refine ⟨hp, rfl, cut_capacity, ⟨by decide, by decide, cut_capacity.trans hmin.symm⟩, ?_⟩
  intro paths hpaths
  have hle := (packing_length_le_cut hpaths (X := {0, 3}) (by decide) (by decide)).trans_eq
    cut_capacity
  exact_mod_cast hle

end PathPackingExample
end MathLibrary.Combinatorics.WeightedCuts
