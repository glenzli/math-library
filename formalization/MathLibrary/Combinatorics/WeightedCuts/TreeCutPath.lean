import MathLibrary.Combinatorics.WeightedCuts.Undirected
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-! # Cut-tree path minima and their original-graph cut certificates -/

set_option autoImplicit false
set_option warningAsError true

open SimpleGraph

namespace MathLibrary.Combinatorics.WeightedCuts

variable {V : Type*}

section Deletion

variable (G : SimpleGraph V)

/-- The connected component of a vertex after deleting one tree edge. -/
noncomputable def deleted_side [Fintype V] (e : Sym2 V) (a : V) : Finset V := by
  classical
  exact Finset.univ.filter (fun z => (G.deleteEdges {e}).Reachable a z)

theorem mem_deleted_side [Fintype V] {e : Sym2 V} {a z : V} :
    z ∈ deleted_side G e a ↔ (G.deleteEdges {e}).Reachable a z := by
  classical
  simp [deleted_side]

variable {G}

/-- A tree edge disconnects its own endpoints when removed. -/
theorem delete_edge_not_reachable (hG : G.IsTree) {a b : V} (hab : G.Adj a b) :
    ¬ (G.deleteEdges {s(a, b)}).Reachable a b :=
  (SimpleGraph.isBridge_iff.mp
    (SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp hG.isAcyclic hab)).2

private theorem trail_end_reachable {u v a b : V} (p : G.Walk u v) (hp : p.IsTrail)
    (he : s(a, b) ∈ p.edges) :
    (G.deleteEdges {s(a, b)}).Reachable u b ∨ (G.deleteEdges {s(a, b)}).Reachable v b := by
  by_cases hu : (G.deleteEdges {s(a, b)}).Reachable u b
  · exact Or.inl hu
  · right
    by_contra hv
    exact (hp.not_mem_edges_of_not_reachable hu hv) he

private theorem reachable_from_edge_end (hG : G.IsTree) {a b z : V} (hab : G.Adj a b) :
    (G.deleteEdges {s(a, b)}).Reachable a z ∨ (G.deleteEdges {s(a, b)}).Reachable b z := by
  by_cases haz : (G.deleteEdges {s(a, b)}).Reachable a z
  · exact Or.inl haz
  · obtain ⟨p, hp⟩ := (hG.existsUnique_path a z).exists
    have he := p.mem_edges_of_not_reachable_deleteEdges haz
    rcases trail_end_reachable p hp.isTrail he with h | h
    · exact (delete_edge_not_reachable hG hab h).elim
    · exact Or.inr h.symm

/-- The other endpoint's component is the exact complementary side. 

Math Workspace anchor: h-45d9f56f5feb0ef7 -/
theorem deleted_sides_complement [Fintype V] [DecidableEq V] (hG : G.IsTree) {a b : V}
    (hab : G.Adj a b) :
    deleted_side G s(a, b) b = (deleted_side G s(a, b) a)ᶜ := by
  ext z
  simp only [Finset.mem_compl, mem_deleted_side]
  constructor
  · intro hb ha
    exact delete_edge_not_reachable hG hab (ha.trans hb.symm)
  · intro h
    exact (reachable_from_edge_end (z := z) hG hab).resolve_left h

/-- An edge on a simple tree path separates the two endpoints after deletion. -/
theorem path_edge_separates [Fintype V] (hG : G.IsTree) {u v a b : V}
    (p : G.Walk u v) (hp : p.IsPath) (he : s(a, b) ∈ p.edges) :
    (u ∈ deleted_side G s(a, b) a ∧ v ∉ deleted_side G s(a, b) a) ∨
    (v ∈ deleted_side G s(a, b) a ∧ u ∉ deleted_side G s(a, b) a) := by
  let D := G.deleteEdges {s(a, b)}
  have hab : ¬ D.Reachable a b := delete_edge_not_reachable hG (p.adj_of_mem_edges he)
  have he' : s(b, a) ∈ p.edges := (Sym2.eq_swap (a := a) (b := b)) ▸ he
  have reach_a := trail_end_reachable p hp.isTrail he'
  rw [Sym2.eq_swap (a := b) (b := a)] at reach_a
  have reach_b := trail_end_reachable p hp.isTrail he
  simp only [mem_deleted_side]
  rcases reach_a with hau | hav
  · refine Or.inl ⟨hau.symm, fun hv => hab ?_⟩
    exact reach_b.elim (fun hub => hau.symm.trans hub) (fun hvb => hv.trans hvb)
  · refine Or.inr ⟨hav.symm, fun hu => hab ?_⟩
    exact reach_b.elim (fun hub => hu.trans hub) (fun hvb => hav.symm.trans hvb)

private theorem walk_crosses {u v : V} (p : G.Walk u v) {X : Finset V}
    (hu : u ∈ X) (hv : v ∉ X) :
    ∃ a b, G.Adj a b ∧ s(a, b) ∈ p.edges ∧ a ∈ X ∧ b ∉ X := by
  classical
  revert hu hv
  induction p with
  | nil =>
      intro hu hv
      exact (hv hu).elim
  | @cons a b _ hab _ ih =>
      intro ha hv
      by_cases hb : b ∈ X
      · obtain ⟨x, y, hxy, he, hx, hy⟩ := ih hb hv
        refine ⟨x, y, hxy, ?_, hx, hy⟩
        rw [SimpleGraph.Walk.edges_cons]
        exact List.mem_cons_of_mem _ he
      · refine ⟨a, b, hab, ?_, ha, hb⟩
        rw [SimpleGraph.Walk.edges_cons]
        exact List.mem_cons_self

end Deletion

section Weighted

variable [Fintype V] [DecidableEq V]

/-- Every tree edge carries the capacity of its actual deletion cut and the
original graph's minimum cut value for its own endpoints. -/
structure CutTree (c : Capacity V) where
  graph : SimpleGraph V
  is_tree : graph.IsTree
  weight : Sym2 V → ℝ
  weight_nonneg : ∀ e ∈ graph.edgeSet, 0 ≤ weight e
  edge_cut : ∀ {a b}, graph.Adj a b →
    c.cut (deleted_side graph s(a, b) a) = weight s(a, b)
  edge_min : ∀ {a b} (hab : graph.Adj a b), c.min_cut hab.ne = weight s(a, b)

namespace CutTree

variable {c : Capacity V} (C : CutTree c)

noncomputable def tree_path (u v : V) : C.graph.Walk u v :=
  (C.is_tree.existsUnique_path u v).exists.choose

/-- Math Workspace anchor: h-45d9f56f5feb0ef7 -/
theorem tree_path_is_path (u v : V) : (C.tree_path u v).IsPath :=
  (C.is_tree.existsUnique_path u v).exists.choose_spec

private noncomputable def path_weights {u v : V} (p : C.graph.Walk u v) : Finset ℝ := by
  classical
  exact (p.edges.map C.weight).toFinset

private theorem mem_path_weights {u v : V} (p : C.graph.Walk u v) (r : ℝ) :
    r ∈ C.path_weights p ↔ ∃ e ∈ p.edges, C.weight e = r := by
  classical
  simp only [path_weights, List.mem_toFinset, List.mem_map]

private theorem path_weights_nonempty {u v : V} (p : C.graph.Walk u v) (huv : u ≠ v) :
    (C.path_weights p).Nonempty := by
  have nonempty : p.edges ≠ [] := Walk.edges_eq_nil.not.mpr (Walk.not_nil_of_ne huv)
  let e := p.edges.head nonempty
  exact ⟨C.weight e, (C.mem_path_weights _ _).mpr ⟨e, List.head_mem nonempty, rfl⟩⟩

/-- The minimum actual edge weight of a walk between distinct vertices. -/
noncomputable def path_bottleneck {u v : V} (p : C.graph.Walk u v) (huv : u ≠ v) : ℝ :=
  (C.path_weights p).min' (C.path_weights_nonempty p huv)

/-- Math Workspace anchor: h-45d9f56f5feb0ef7 -/
theorem path_bottleneck_attained {u v : V} (p : C.graph.Walk u v) (huv : u ≠ v) :
    ∃ e ∈ p.edges, C.weight e = C.path_bottleneck p huv :=
  (C.mem_path_weights _ _).mp (Finset.min'_mem _ _)

theorem path_bottleneck_le_edge {u v : V} (p : C.graph.Walk u v) (huv : u ≠ v)
    {e : Sym2 V} (he : e ∈ p.edges) :
    C.path_bottleneck p huv ≤ C.weight e :=
  Finset.min'_le _ _ ((C.mem_path_weights _ _).mpr ⟨e, he, rfl⟩)

private theorem min_cut_le_path_edge {u v : V} (p : C.graph.Walk u v) (hp : p.IsPath)
    (huv : u ≠ v) (e : Sym2 V) (he : e ∈ p.edges) :
    c.min_cut huv ≤ C.weight e := by
  revert he
  refine Sym2.ind (f := fun e => e ∈ p.edges → c.min_cut huv ≤ C.weight e) ?_ e
  intro a b he
  have hcut := C.edge_cut (p.adj_of_mem_edges he)
  rcases path_edge_separates C.is_tree p hp he with h | h
  · exact (c.min_cut_le_cut huv h.1 h.2).trans_eq hcut
  · exact (c.min_cut_le_cut_of_reverse huv h.1 h.2).trans_eq hcut

/-- The original pairwise minimum cut equals the minimum weight on the unique tree path. 

Math Workspace anchor: h-45d9f56f5feb0ef7 -/
theorem min_cut_eq_path_bottleneck {u v : V} (p : C.graph.Walk u v) (hp : p.IsPath)
    (huv : u ≠ v) : c.min_cut huv = C.path_bottleneck p huv := by
  apply le_antisymm
  · obtain ⟨e, he, hmin⟩ := C.path_bottleneck_attained p huv
    exact (C.min_cut_le_path_edge p hp huv e he).trans_eq hmin
  · obtain ⟨X, hu, hv, hX⟩ := c.min_cut_exists huv
    obtain ⟨a, b, hab, he, ha, hb⟩ := walk_crosses p hu hv
    calc
      C.path_bottleneck p huv ≤ C.weight s(a, b) := C.path_bottleneck_le_edge p huv he
      _ = c.min_cut hab.ne := (C.edge_min hab).symm
      _ ≤ c.cut X := c.min_cut_le_cut hab.ne ha hb
      _ = c.min_cut huv := hX

/-- Both sides from deleting any attaining edge have the original minimum capacity. 

Math Workspace anchor: h-45d9f56f5feb0ef7 -/
theorem min_cut_certificate_of_minimal_edge {u v a b : V} (p : C.graph.Walk u v)
    (hp : p.IsPath) (huv : u ≠ v) (he : s(a, b) ∈ p.edges)
    (hmin : C.weight s(a, b) = C.path_bottleneck p huv) :
    let B := deleted_side C.graph s(a, b) a
    ((u ∈ B ∧ v ∉ B) ∨ (v ∈ B ∧ u ∉ B)) ∧
      c.cut B = c.min_cut huv ∧ c.cut Bᶜ = c.min_cut huv := by
  have hcut := (C.edge_cut (p.adj_of_mem_edges he)).trans
    (hmin.trans (C.min_cut_eq_path_bottleneck p hp huv).symm)
  exact ⟨path_edge_separates C.is_tree p hp he, hcut,
    (c.cut_compl _).trans hcut⟩

end CutTree
end Weighted
section OriginalTree

open Finset
open scoped BigOperators

variable [Fintype V] [DecidableEq V] {G : SimpleGraph V}

/-- The capacity of a vertex pair, viewed as a function of the unordered edge. -/
def edge_capacity (c : Capacity V) : Sym2 V → ℝ :=
  Sym2.lift ⟨c.weight, c.symm⟩

private theorem deletion_cut_crossing_edge {a b x y : V}
    (hx : x ∈ deleted_side G s(a, b) a) (hy : y ∉ deleted_side G s(a, b) a)
    (hxy : G.Adj x y) : s(x, y) = s(a, b) := by
  by_contra hne
  have hD : (G.deleteEdges {s(a, b)}).Adj x y :=
    deleteEdges_adj.mpr ⟨hxy, by simpa using hne⟩
  exact hy ((mem_deleted_side G).mpr (((mem_deleted_side G).mp hx).trans hD.reachable))

/-- The actual deletion cut in a capacity supported on a tree has the deleted edge's capacity.

Math Workspace anchor: h-800e156b1f2f449c -/
theorem Capacity.tree_edge_cut_eq_capacity (c : Capacity V) (hG : G.IsTree)
    (supported : ∀ x y, ¬ G.Adj x y → c.weight x y = 0) {a b : V} (hab : G.Adj a b) :
    c.cut (deleted_side G s(a, b) a) = c.weight a b := by
  let X := deleted_side G s(a, b) a
  have ha : a ∈ X := (mem_deleted_side G).mpr .rfl
  have hb : b ∉ X := fun h => delete_edge_not_reachable hG hab ((mem_deleted_side G).mp h)
  have crossing {x y : V} (hx : x ∈ X) (hy : y ∈ Xᶜ) (hxy : G.Adj x y) :
      x = a ∧ y = b := by
    have he := deletion_cut_crossing_edge hx (mem_compl.mp hy) hxy
    rcases (Sym2.mk_eq_mk_iff (p := (x, y)) (q := (a, b))).mp he with h | h
    · exact Prod.mk.inj h
    · have hxb : x = b := congrArg Prod.fst h
      exact (hb (hxb ▸ hx)).elim
  change (∑ x ∈ X, ∑ y ∈ Xᶜ, c.weight x y) = c.weight a b
  rw [sum_eq_single_of_mem a ha]
  · apply sum_eq_single_of_mem b (mem_compl.mpr hb)
    intro y hy hne
    exact supported a y (fun h => hne (crossing ha hy h).2)
  · intro x hx hne
    exact sum_eq_zero fun y hy => supported x y (fun h => hne (crossing hx hy h).1)

/-- The edge capacity is the original minimum cut value between its endpoints.

Math Workspace anchor: h-800e156b1f2f449c -/
theorem Capacity.tree_edge_min_cut_eq_capacity (c : Capacity V) (hG : G.IsTree)
    (supported : ∀ x y, ¬ G.Adj x y → c.weight x y = 0) {a b : V} (hab : G.Adj a b) :
    c.min_cut hab.ne = c.weight a b := by
  let X := deleted_side G s(a, b) a
  have ha : a ∈ X := (mem_deleted_side G).mpr .rfl
  have hb : b ∉ X := fun h => delete_edge_not_reachable hG hab ((mem_deleted_side G).mp h)
  exact c.min_cut_eq_of_bounds hab.ne ⟨X, ha, hb, c.tree_edge_cut_eq_capacity hG supported hab⟩
    (fun _ hu hv => c.weight_le_cut hu hv)

/-- A capacity supported on a tree yields a cut tree on that very graph.

Math Workspace anchor: h-800e156b1f2f449c -/
def Capacity.as_cut_tree (c : Capacity V) (G : SimpleGraph V) (hG : G.IsTree)
    (supported : ∀ x y, ¬ G.Adj x y → c.weight x y = 0) : CutTree c where
  graph := G
  is_tree := hG
  weight := edge_capacity c
  weight_nonneg e _ := Sym2.ind (f := fun e => 0 ≤ edge_capacity c e) c.nonneg e
  edge_cut hab := c.tree_edge_cut_eq_capacity hG supported hab
  edge_min hab := c.tree_edge_min_cut_eq_capacity hG supported hab

end OriginalTree
end MathLibrary.Combinatorics.WeightedCuts
