import MathLibrary.Combinatorics.OrderIdealEnumerators.Deletion
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Sigma.Order
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace MathLibrary.Combinatorics.OrderIdealEnumerators.Forests

open Finset Polynomial SimpleGraph
open scoped BigOperators Classical Sym2

noncomputable section

private def image_ideal {A B : Type*} [PartialOrder A] [PartialOrder B]
    (e : A ≃o B) (I : OrderIdeal A) : OrderIdeal B :=
  ⟨I.val.map e.toEquiv.toEmbedding, by
    intro x y le hx
    exact mem_map_equiv.mpr (I.property (e.symm.monotone le) (mem_map_equiv.mp hx))⟩

/-- An order isomorphism transports actual ideals and preserves their sizes. -/
theorem size_polynomial_congr {A B : Type*} [PartialOrder A] [PartialOrder B]
    [Fintype A] [Fintype B] (e : A ≃o B) : size_polynomial A = size_polynomial B := by
  let ideals : OrderIdeal A ≃ OrderIdeal B :=
    { toFun := image_ideal e
      invFun := image_ideal e.symm
      left_inv := fun I => by
        apply Subtype.ext
        ext x
        simp [image_ideal]
      right_inv := fun I => by
        apply Subtype.ext
        ext x
        simp [image_ideal] }
  exact Fintype.sum_equiv ideals _ _ (fun I => by
    change _ = X ^ (I.val.map e.toEquiv.toEmbedding).card
    rw [card_map])

/-- A rooted graph tree is a connected acyclic simple graph with a specified root. -/
structure GraphRootedTree (V : Type*) where
  graph : SimpleGraph V
  isTree : graph.IsTree
  root : V

namespace GraphRootedTree

variable {V : Type*} (T : GraphRootedTree V)

/-- The unique simple path from the root to a given vertex. -/
def root_walk (v : V) : T.graph.Walk T.root v :=
  Classical.choose (T.isTree.existsUnique_path T.root v)

theorem root_walk_isPath (v : V) : (T.root_walk v).IsPath :=
  (Classical.choose_spec (T.isTree.existsUnique_path T.root v)).1

theorem root_walk_eq {v : V} (w : T.graph.Walk T.root v) (valid : w.IsPath) :
    T.root_walk v = w :=
  ((Classical.choose_spec (T.isTree.existsUnique_path T.root v)).2 w valid).symm

theorem root_walk_prefix {u v : V} (hu : u ∈ (T.root_walk v).support) :
    T.root_walk u = (T.root_walk v).takeUntil u hu :=
  T.root_walk_eq _ ((T.root_walk_isPath v).takeUntil hu)

theorem root_walk_support_subset {u v : V} (hu : u ∈ (T.root_walk v).support) :
    (T.root_walk u).support ⊆ (T.root_walk v).support := by
  rw [T.root_walk_prefix hu]
  exact (T.root_walk v).support_takeUntil_subset hu

/-- A vertex carrying the partial order read from the root paths of `T`. -/
@[ext] structure Ancestry (T : GraphRootedTree V) where
  vertex : V

private def vertex_equiv : T.Ancestry ≃ V :=
  ⟨Ancestry.vertex, Ancestry.mk, fun ⟨_⟩ => rfl, fun _ => rfl⟩

instance [Fintype V] : Fintype T.Ancestry := Fintype.ofEquiv V T.vertex_equiv.symm

instance : PartialOrder T.Ancestry where
  le u v := u.vertex ∈ (T.root_walk v.vertex).support
  le_refl u := (T.root_walk u.vertex).end_mem_support
  le_trans _ _ _ uv vw := T.root_walk_support_subset vw uv
  le_antisymm u v uv vu := by
    apply Ancestry.ext
    by_contra different
    have shorter := Walk.length_takeUntil_lt uv different
    rw [← T.root_walk_prefix uv] at shorter
    have other := (T.root_walk u.vertex).length_takeUntil_le vu
    rw [← T.root_walk_prefix vu] at other
    exact (not_lt_of_ge other) shorter

theorem ancestry_iff {u v : T.Ancestry} :
    u ≤ v ↔ u.vertex ∈ (T.root_walk v.vertex).support := Iff.rfl

/-- The actual root of the graph is a least element of the path order. -/
def root_vertex : T.Ancestry := ⟨T.root⟩

theorem root_le (v : T.Ancestry) : T.root_vertex ≤ v :=
  (T.root_walk v.vertex).start_mem_support

theorem le_root_iff {v : T.Ancestry} : v ≤ T.root_vertex ↔ v = T.root_vertex :=
  ⟨fun h => le_antisymm h (T.root_le v), fun h => h ▸ le_rfl⟩

/-- The children of the root are its neighbors in the given undirected tree. -/
abbrev Children := T.graph.neighborSet T.root

/-- The vertices in the branch whose path starts through this child. -/
def branch_set (c : T.Children) : Set V :=
  {v | c.val ∈ (T.root_walk v).support}

private theorem child_ne_root (c : T.Children) : c.val ≠ T.root :=
  (show T.graph.Adj T.root c.val from c.property).ne.symm

private theorem walk_to_child (c : T.Children) :
    T.root_walk c.val = .cons c.property .nil :=
  T.root_walk_eq _ (Path.singleton c.property).property

private theorem child_on_path_eq_snd (c : T.Children) {v : V}
    (h : v ∈ T.branch_set c) : c.val = (T.root_walk v).snd := by
  have endAt := (T.root_walk v).snd_takeUntil (T.child_ne_root c) h
  rw [← T.root_walk_prefix h, T.walk_to_child c] at endAt
  exact endAt

/-- Every non-root vertex lies in exactly one branch, determined by the first edge. -/
theorem unique_child {v : V} (different : v ≠ T.root) :
    ∃! c : T.Children, v ∈ T.branch_set c := by
  let p := T.root_walk v
  have nonnil : ¬ p.Nil := fun h => different h.eq.symm
  let c : T.Children := ⟨p.snd, p.adj_snd nonnil⟩
  refine ⟨c, p.getVert_mem_support 1, ?_⟩
  intro d hd
  exact Subtype.ext (T.child_on_path_eq_snd d hd)

theorem root_not_in_branch (c : T.Children) : T.root ∉ T.branch_set c := by
  show c.val ∉ (T.root_walk T.root).support
  rw [T.root_walk_eq .nil (by simp), Walk.mem_support_nil_iff]
  exact T.child_ne_root c

/-- For a child on the root path, the remainder starts at that child. -/
theorem walk_eq_cons_suffix (c : T.Children) {v : V} (hv : v ∈ T.branch_set c) :
    T.root_walk v = .cons c.property ((T.root_walk v).dropUntil c.val hv) := by
  have split := (T.root_walk v).take_spec hv
  rw [← T.root_walk_prefix hv, T.walk_to_child c] at split
  exact split.symm

private theorem suffix_stays_in_branch (c : T.Children) {v : V} (hv : v ∈ T.branch_set c) :
    ∀ u ∈ ((T.root_walk v).dropUntil c.val hv).support, u ∈ T.branch_set c := by
  intro u hu
  have valid := T.root_walk_isPath v
  rw [T.walk_eq_cons_suffix c hv, Walk.cons_isPath_iff] at valid
  have different : u ≠ T.root := fun e => valid.2 (e ▸ hu)
  have before := (T.root_walk v).support_dropUntil_subset hv hu
  obtain ⟨d, hd, unique⟩ := T.unique_child different
  have dBranch : v ∈ T.branch_set d := T.root_walk_support_subset before hd
  obtain ⟨i, _, only⟩ := T.unique_child (fun e => T.root_not_in_branch c (e ▸ hv))
  have equal : d = c := (only d dBranch).trans (only c hv).symm
  exact equal ▸ hd

private def branch_root (c : T.Children) : T.branch_set c :=
  ⟨c.val, (T.root_walk c.val).end_mem_support⟩

private def branch_walk (c : T.Children) (v : T.branch_set c) :
    (T.graph.induce (T.branch_set c)).Walk (T.branch_root c) v :=
  ((T.root_walk v.val).dropUntil c.val v.property).induce _
    (T.suffix_stays_in_branch c v.property)

private theorem branch_walk_map (c : T.Children) (v : T.branch_set c) :
    (T.branch_walk c v).map (SimpleGraph.Embedding.induce _).toHom =
      (T.root_walk v.val).dropUntil c.val v.property := by
  exact Walk.map_induce (s := T.branch_set c) ((T.root_walk v.val).dropUntil c.val v.property) _

private theorem branch_walk_isPath (c : T.Children) (v : T.branch_set c) :
    (T.branch_walk c v).IsPath := by
  apply Walk.IsPath.of_map (f := (SimpleGraph.Embedding.induce _).toHom)
  rw [T.branch_walk_map]
  exact (T.root_walk_isPath v.val).dropUntil v.property

/-- The induced graph of a branch is a tree rooted at the child. -/
def subtree (c : T.Children) : GraphRootedTree (T.branch_set c) where
  graph := T.graph.induce (T.branch_set c)
  root := T.branch_root c
  isTree :=
    { connected :=
        { preconnected := fun x y =>
            (T.branch_walk c x).reachable.symm.trans (T.branch_walk c y).reachable
          nonempty := ⟨T.branch_root c⟩ }
      isAcyclic := T.isTree.isAcyclic.induce _ }

/-- Re-rooting the induced branch at the child gives the path order restricted
from the original tree. -/
theorem subtree_ancestry_iff (c : T.Children) (u v : T.branch_set c) :
    u ∈ ((T.subtree c).root_walk v).support ↔ u.val ∈ (T.root_walk v.val).support := by
  rw [(T.subtree c).root_walk_eq (T.branch_walk c v) (T.branch_walk_isPath c v)]
  let q := (T.root_walk v.val).dropUntil c.val v.property
  have map_support : (T.branch_walk c v).support.map Subtype.val = q.support := by
    change _ = ((T.root_walk v.val).dropUntil c.val v.property).support
    rw [← T.branch_walk_map c v]
    exact (Walk.support_map (SimpleGraph.Embedding.induce (T.branch_set c)).toHom (T.branch_walk c v)).symm
  have mapped : u ∈ (T.branch_walk c v).support ↔ u.val ∈ q.support := by
    rw [← map_support, List.mem_map]
    exact ⟨fun h => ⟨u, h, rfl⟩, fun ⟨x, h, eq⟩ => (Subtype.ext eq : x = u) ▸ h⟩
  refine mapped.trans ?_
  rw [T.walk_eq_cons_suffix c v.property, Walk.support_cons, List.mem_cons]
  exact ⟨Or.inr, fun h => h.resolve_left (fun e => T.root_not_in_branch c (e ▸ u.property))⟩

/-- The actual blocks in the root-deleted poset, indexed by the root's children. -/
def root_parts (c : T.Children) : Set (WithoutLower T.root_vertex) :=
  {v | v.val.vertex ∈ T.branch_set c}

private theorem root_parts_partition (v : WithoutLower T.root_vertex) :
    ∃! c, v ∈ T.root_parts c :=
  T.unique_child (fun equal => v.property (T.le_root_iff.mpr (Ancestry.ext equal)))

private theorem root_parts_separate {x y : WithoutLower T.root_vertex} {c d : T.Children}
    (hx : x ∈ T.root_parts c) (hy : y ∈ T.root_parts d) (le : x ≤ y) : c = d := by
  obtain ⟨i, _, unique⟩ := T.root_parts_partition y
  exact (unique c (T.root_walk_support_subset le hx)).trans (unique d hy).symm

private def subtree_order_iso (c : T.Children) :
    (T.subtree c).Ancestry ≃o T.root_parts c where
  toFun v :=
    ⟨⟨⟨v.vertex.val⟩, by
      intro h
      have equal := congrArg Ancestry.vertex (T.le_root_iff.mp h)
      change v.vertex.val = T.root at equal
      exact T.root_not_in_branch c (equal ▸ v.vertex.property)⟩,
      v.vertex.property⟩
  invFun v := ⟨⟨v.val.val.vertex, v.property⟩⟩
  left_inv v := by cases v; rfl
  right_inv v := by cases v; rfl
  map_rel_iff' := fun {u v} => (T.subtree_ancestry_iff c u.vertex v.vertex).symm

variable [Fintype V]

/-- Root deletion followed by the actual graph branches yields the rooted-tree recurrence. -/
theorem size_polynomial_root :
    size_polynomial T.Ancestry = 1 + X * ∏ c : T.Children, size_polynomial (T.subtree c).Ancestry := by
  have absent : IsEmpty (WithoutUpper T.root_vertex) := ⟨fun x => x.property (T.root_le x.val)⟩
  letI := absent
  have cone : lower_cone T.root_vertex = {T.root_vertex} := by
    ext v
    rw [mem_lower_cone, mem_singleton]
    exact T.le_root_iff
  calc
    _ = size_polynomial (WithoutUpper T.root_vertex) +
        X ^ (lower_cone T.root_vertex).card * size_polynomial (WithoutLower T.root_vertex) :=
      size_polynomial_deletion _
    _ = 1 + X * size_polynomial (WithoutLower T.root_vertex) := by
      rw [size_polynomial_empty, cone, card_singleton, pow_one]
    _ = 1 + X * ∏ c : T.Children, size_polynomial (T.root_parts c) := by
      exact congrArg (fun S : Polynomial ℕ => 1 + X * S)
        (size_polynomial_blocks T.root_parts T.root_parts_partition
          (fun {_ _ _ _} hx hy h => T.root_parts_separate hx hy h))
    _ = _ := by
      exact congrArg (fun S : Polynomial ℕ => 1 + X * S)
        (prod_congr rfl (fun c _ => size_polynomial_congr (T.subtree_order_iso c).symm))

/-- An empty child family leaves just the empty ideal and the root-only ideal. -/
theorem size_polynomial_leaf [IsEmpty T.Children] : size_polynomial T.Ancestry = 1 + X := by
  rw [T.size_polynomial_root]
  simp

theorem size_polynomial_singleton [Subsingleton V] : size_polynomial T.Ancestry = 1 + X := by
  letI : IsEmpty T.Children := ⟨fun c => T.child_ne_root c (Subsingleton.elim _ _)⟩
  exact T.size_polynomial_leaf

end GraphRootedTree

/-- The disjoint union of finitely many finite rooted graph trees, with orders
within components and incomparability between distinct components. -/
abbrev ForestOrder {ι : Type*} {V : ι → Type*} (trees : ∀ i, GraphRootedTree (V i)) :=
  Σ i, (trees i).Ancestry

private def component_order_iso {ι : Type*} {V : ι → Type*}
    (trees : ∀ i, GraphRootedTree (V i)) (i : ι) :
    (trees i).Ancestry ≃o {p : ForestOrder trees // p.1 = i} where
  toFun v := ⟨⟨i, v⟩, rfl⟩
  invFun p := cast (congrArg (fun j => (trees j).Ancestry) p.property) p.val.2
  left_inv v := rfl
  right_inv := by rintro ⟨⟨i, v⟩, rfl⟩; rfl
  map_rel_iff' := Sigma.mk_le_mk_iff

/-- Apply factorization to the actual disjoint union of the component orders. -/
theorem size_polynomial_forest {ι : Type*} [Fintype ι] {V : ι → Type*}
    [∀ i, Fintype (V i)] (trees : ∀ i, GraphRootedTree (V i)) :
    size_polynomial (ForestOrder trees) = ∏ i, size_polynomial (trees i).Ancestry := by
  let pieces (i : ι) : Set (ForestOrder trees) := {p | p.1 = i}
  have cover (p : ForestOrder trees) : ∃! i, p ∈ pieces i :=
    ⟨p.1, rfl, fun i hi => hi.symm⟩
  have separate {u v : ForestOrder trees} {i j : ι} (hu : u ∈ pieces i) (hv : v ∈ pieces j)
      (h : u ≤ v) : i = j := by
    have left : u.1 = i := hu
    have right : v.1 = j := hv
    exact left.symm.trans ((Sigma.le_def.mp h).choose.trans right)
  calc
    _ = ∏ i, size_polynomial (pieces i) :=
      size_polynomial_blocks pieces cover (fun {_ _ _ _} hu hv h => separate hu hv h)
    _ = _ := prod_congr rfl (fun i _ => size_polynomial_congr (component_order_iso trees i).symm)

theorem size_polynomial_empty_forest {ι : Type*} [Fintype ι] [IsEmpty ι] {V : ι → Type*}
    [∀ i, Fintype (V i)] (trees : ∀ i, GraphRootedTree (V i)) :
    size_polynomial (ForestOrder trees) = 1 := by
  rw [size_polynomial_forest]
  simp


namespace Patrol

/-- The labels `0,1,2,3,4,5,6` stand for `r,a,b,c,d,e,f` in that order. -/
def edges : Finset (Sym2 (Fin 7)) :=
  {s(0, 1), s(0, 2), s(1, 3), s(1, 4), s(4, 5), s(2, 6)}

def graph : SimpleGraph (Fin 7) := fromEdgeSet (edges : Set (Sym2 (Fin 7)))

private theorem adjacent {u v : Fin 7} (member : s(u, v) ∈ edges) (different : u ≠ v) :
    graph.Adj u v :=
  (fromEdgeSet_adj _).mpr ⟨member, different⟩

private theorem r_a : graph.Adj 0 1 := adjacent (by decide) (by decide)
private theorem r_b : graph.Adj 0 2 := adjacent (by decide) (by decide)
private theorem a_c : graph.Adj 1 3 := adjacent (by decide) (by decide)
private theorem a_d : graph.Adj 1 4 := adjacent (by decide) (by decide)
private theorem d_e : graph.Adj 4 5 := adjacent (by decide) (by decide)
private theorem b_f : graph.Adj 2 6 := adjacent (by decide) (by decide)

private def route : (v : Fin 7) → graph.Walk 0 v
  | ⟨0, _⟩ => .nil
  | ⟨1, _⟩ => .cons r_a .nil
  | ⟨2, _⟩ => .cons r_b .nil
  | ⟨3, _⟩ => .cons r_a (.cons a_c .nil)
  | ⟨4, _⟩ => .cons r_a (.cons a_d .nil)
  | ⟨5, _⟩ => .cons r_a (.cons a_d (.cons d_e .nil))
  | ⟨6, _⟩ => .cons r_b (.cons b_f .nil)
  | ⟨n + 7, h⟩ => False.elim (by omega)

private def route_labels : Fin 7 → List (Fin 7)
  | ⟨0, _⟩ => [0]
  | ⟨1, _⟩ => [0, 1]
  | ⟨2, _⟩ => [0, 2]
  | ⟨3, _⟩ => [0, 1, 3]
  | ⟨4, _⟩ => [0, 1, 4]
  | ⟨5, _⟩ => [0, 1, 4, 5]
  | ⟨6, _⟩ => [0, 2, 6]
  | ⟨n + 7, h⟩ => False.elim (by omega)

private theorem route_support (v : Fin 7) : (route v).support = route_labels v := by
  fin_cases v <;> rfl

private theorem route_isPath (v : Fin 7) : (route v).IsPath := by
  rw [Walk.isPath_def, route_support]
  fin_cases v <;> decide

private theorem graph_isTree : graph.IsTree := by
  apply isTree_iff_connected_and_card.mpr
  refine ⟨{ preconnected := fun u v => (route u).reachable.symm.trans (route v).reachable
            nonempty := ⟨0⟩ }, ?_⟩
  have no_diag : ∀ e ∈ edges, ¬ e.IsDiag := by decide
  have exact_edges : graph.edgeSet = (edges : Set (Sym2 (Fin 7))) := by
    rw [graph, edgeSet_fromEdgeSet]
    ext e
    exact ⟨And.left, fun h => ⟨h, no_diag e h⟩⟩
  rw [exact_edges, Nat.card_coe_set_eq, Set.ncard_coe_finset, Nat.card_eq_fintype_card, Fintype.card_fin]
  decide

/-- The six displayed graph edges, with vertex `0` as the camp root. -/
def tree : GraphRootedTree (Fin 7) := ⟨graph, graph_isTree, 0⟩

private theorem chosen_route_support (v : Fin 7) :
    (tree.root_walk v).support = route_labels v := by
  rw [tree.root_walk_eq (route v) (route_isPath v)]
  exact route_support v

/-- The inherited root order on a specified subset of the seven sites. -/
abbrev Part (allowed : Finset (Fin 7)) := {v : tree.Ancestry // v.vertex ∈ allowed}

private def vertex_map (allowed : Finset (Fin 7)) : Part allowed ↪ Fin 7 :=
  ⟨fun x => x.val.vertex, fun _ _ h => Subtype.ext (GraphRootedTree.Ancestry.ext h)⟩

private def legal (allowed S : Finset (Fin 7)) : Bool :=
  decide (S ⊆ allowed) && (List.finRange 7).all (fun v => if v ∈ S then
    (route_labels v).all (fun u => if u ∈ allowed then decide (u ∈ S) else true) else true)

private theorem legal_iff {allowed S : Finset (Fin 7)} : legal allowed S = true ↔
    S ⊆ allowed ∧ ∀ v ∈ S, ∀ u ∈ route_labels v, u ∈ allowed → u ∈ S := by
  simp only [legal, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_finRange, true_implies]
  constructor
  · rintro ⟨subset, closed⟩
    refine ⟨subset, fun v hv u hu ha => ?_⟩
    simpa [if_pos hv, if_pos ha] using
      (List.all_eq_true.mp (show ((route_labels v).all
        (fun u => if u ∈ allowed then decide (u ∈ S) else true)) = true by simpa only [if_pos hv] using closed v) u hu)
  · rintro ⟨subset, closed⟩
    refine ⟨subset, fun v => ?_⟩
    by_cases hv : v ∈ S
    · simp only [if_pos hv, List.all_eq_true]
      intro u hu
      by_cases ha : u ∈ allowed
      · simpa only [if_pos ha, decide_eq_true_eq] using closed v hv u hu ha
      · simp [ha]
    · simp [hv]

private def listing_equiv (allowed : Finset (Fin 7)) :
    OrderIdeal (Part allowed) ≃ {S : Finset (Fin 7) // legal allowed S = true} where
  toFun I := ⟨I.val.map (vertex_map allowed), legal_iff.mpr ⟨?_, ?_⟩⟩
  invFun S := ⟨univ.filter (fun v : Part allowed => v.val.vertex ∈ S.val), by
    intro x y le hx
    have ancestor : y.val.vertex ∈ route_labels x.val.vertex := by
      rw [← chosen_route_support]
      exact le
    exact mem_filter.mpr ⟨mem_univ _, (legal_iff.mp S.property).2 _ (mem_filter.mp hx).2
      _ ancestor y.property⟩⟩
  left_inv I := by
    apply Subtype.ext
    ext x
    change x ∈ univ.filter (fun v : Part allowed => v.val.vertex ∈ I.val.map (vertex_map allowed)) ↔
      x ∈ I.val
    simp only [mem_filter, mem_univ, true_and]
    exact mem_map' (vertex_map allowed)
  right_inv S := by
    apply Subtype.ext
    ext x
    change x ∈ (univ.filter (fun v : Part allowed => v.val.vertex ∈ S.val)).map
      (vertex_map allowed) ↔ x ∈ S.val
    constructor
    · intro h
      obtain ⟨v, hv, rfl⟩ := mem_map.mp h
      exact (mem_filter.mp hv).2
    · intro h
      let v : Part allowed := ⟨⟨x⟩, (legal_iff.mp S.property).1 h⟩
      exact mem_map.mpr ⟨v, mem_filter.mpr ⟨mem_univ _, h⟩, rfl⟩
  where
    finally
      · intro v hv
        obtain ⟨x, _, rfl⟩ := mem_map.mp hv
        exact x.property
      · intro v hv u hu hAllowed
        obtain ⟨x, hx, rfl⟩ := mem_map.mp hv
        let y : Part allowed := ⟨⟨u⟩, hAllowed⟩
        have le : y ≤ x := by
          change u ∈ (tree.root_walk x.val.vertex).support
          rwa [chosen_route_support]
        exact mem_map.mpr ⟨y, I.property le hx, rfl⟩

private def listed_count (allowed : Finset (Fin 7)) (k : ℕ) : ℕ :=
  (((univ : Finset (Finset (Fin 7))).filter (fun S => legal allowed S = true)).filter
    (fun S => S.card = k)).card

private theorem part_coeff (allowed : Finset (Fin 7)) (k : ℕ) :
    (size_polynomial (Part allowed)).coeff k = listed_count allowed k := by
  let candidates := (univ : Finset (Finset (Fin 7))).filter (fun S => legal allowed S = true)
  change (∑ I : OrderIdeal (Part allowed), X ^ I.val.card : Polynomial ℕ).coeff k =
    (candidates.filter (fun S => S.card = k)).card
  have sum_listing :
      (∑ I : OrderIdeal (Part allowed), X ^ I.val.card : Polynomial ℕ) =
        ∑ S ∈ candidates, X ^ S.card := by
    refine (Fintype.sum_equiv (listing_equiv allowed) _ (fun S => X ^ S.val.card) ?_).trans ?_
    · intro I
      change _ = X ^ (I.val.map (vertex_map allowed)).card
      rw [card_map]
    · exact (sum_subtype candidates
        (fun S => by simp only [candidates, mem_filter, mem_univ, true_and])
        (fun S => (X : Polynomial ℕ) ^ S.card)).symm
  rw [sum_listing, Polynomial.finset_sum_coeff, card_eq_sum_ones (candidates.filter (fun S => S.card = k)),
    sum_filter (s := candidates) (fun S => S.card = k)]
  refine sum_congr (show candidates = candidates from rfl) ?_
  intro S _
  rw [coeff_X_pow]
  by_cases h : S.card = k
  · rw [if_pos h, if_pos h.symm]
  · rw [if_neg h, if_neg (Ne.symm h)]

private theorem listed_count_above (allowed : Finset (Fin 7)) {k : ℕ} (outside : 7 < k) :
    listed_count allowed k = 0 := by
  unfold listed_count
  rw [card_eq_zero]
  apply filter_eq_empty_iff.mpr
  intro S _ size
  have limit := card_le_univ S
  rw [Fintype.card_fin] at limit
  omega

/-- The expanded size polynomial of the seven-station tree. -/
def expected_polynomial : Polynomial ℕ :=
  1 + X + C 2 * X ^ 2 + C 4 * X ^ 3 + C 5 * X ^ 4 + C 5 * X ^ 5 + C 3 * X ^ 6 + X ^ 7

/-- The induced ancestral order on the descendants of a real patrol vertex. -/
abbrev PatrolSubtree (v : Fin 7) := {x : tree.Ancestry // (⟨v⟩ : tree.Ancestry) ≤ x}

private def descendants (v : Fin 7) : Finset (Fin 7) :=
  match v.val with
  | 0 => univ
  | 1 => {1, 3, 4, 5}
  | 2 => {2, 6}
  | 3 => {3}
  | 4 => {4, 5}
  | 5 => {5}
  | _ => {6}

private theorem mem_descendants (v w : Fin 7) :
    w ∈ descendants v ↔ v ∈ route_labels w :=
  (by decide : ∀ v w : Fin 7, w ∈ descendants v ↔ v ∈ route_labels w) v w

private def descendants_order_iso (v : Fin 7) : PatrolSubtree v ≃o Part (descendants v) where
  toFun x := ⟨x.val, (mem_descendants v x.val.vertex).mpr (chosen_route_support x.val.vertex ▸ x.property)⟩
  invFun x := ⟨x.val, by
    change v ∈ (tree.root_walk x.val.vertex).support
    rw [chosen_route_support]
    exact (mem_descendants v x.val.vertex).mp x.property⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl
  map_rel_iff' := Iff.rfl

private def layer_count (allowed : Finset (Fin 7)) (k : ℕ) : ℕ :=
  ((allowed.powersetCard k).filter (fun S => legal allowed S = true)).card

private theorem listed_count_eq_layer (allowed : Finset (Fin 7)) (k : ℕ) :
    listed_count allowed k = layer_count allowed k := by
  unfold listed_count layer_count
  apply congrArg Finset.card
  ext S
  simp only [mem_filter, mem_univ, true_and, mem_powersetCard]
  exact ⟨fun ⟨h, size⟩ => ⟨⟨(legal_iff.mp h).1, size⟩, h⟩,
    fun ⟨⟨_, size⟩, h⟩ => ⟨h, size⟩⟩

/-- The local polynomial for each named vertex in the example. -/
def expected_subtree (v : Fin 7) : Polynomial ℕ :=
  match v.val with
  | 0 => expected_polynomial
  | 1 => 1 + X + C 2 * X ^ 2 + C 2 * X ^ 3 + X ^ 4
  | 2 | 4 => 1 + X + X ^ 2
  | _ => 1 + X

private theorem expected_subtree_coeff_above (v : Fin 7) {k : ℕ} (large : 7 < k) :
    (expected_subtree v).coeff k = 0 := by
  have h0 : k ≠ 0 := by omega
  have h1 : 1 ≠ k := by omega
  have h2 : k ≠ 2 := by omega
  have h3 : k ≠ 3 := by omega
  have h4 : k ≠ 4 := by omega
  have h5 : k ≠ 5 := by omega
  have h6 : k ≠ 6 := by omega
  have h7 : k ≠ 7 := by omega
  have full : expected_polynomial.coeff k = 0 := by
    simp only [expected_polynomial, coeff_add, coeff_one, coeff_X, coeff_C_mul, coeff_X_pow,
      if_neg h0, if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5, if_neg h6, if_neg h7,
      mul_zero, add_zero]
  have fork : (1 + X + C 2 * X ^ 2 + C 2 * X ^ 3 + X ^ 4 : Polynomial ℕ).coeff k = 0 := by
    simp only [coeff_add, coeff_one, coeff_X, coeff_C_mul, coeff_X_pow,
      if_neg h0, if_neg h1, if_neg h2, if_neg h3, if_neg h4, mul_zero, add_zero]
  have chain : (1 + X + X ^ 2 : Polynomial ℕ).coeff k = 0 := by
    simp only [coeff_add, coeff_one, coeff_X, coeff_X_pow, if_neg h0, if_neg h1, if_neg h2, add_zero]
  have leaf : (1 + X : Polynomial ℕ).coeff k = 0 := by
    simp only [coeff_add, coeff_one, coeff_X, if_neg h0, if_neg h1, add_zero]
  fin_cases v
  · exact full
  · exact fork
  · exact chain
  · exact leaf
  · exact chain
  · exact leaf
  · exact leaf

set_option maxHeartbeats 1400000 in
private theorem expected_subtree_coeff_by_listing (v : Fin 7) (k : Fin 8) :
    listed_count (descendants v) k.val = (expected_subtree v).coeff k.val := by
  rw [listed_count_eq_layer]
  fin_cases v <;> fin_cases k <;>
    simp only [expected_subtree, expected_polynomial, coeff_add, coeff_C_mul, coeff_X_pow, coeff_one, coeff_X] <;>
    decide

/-- Independent enumeration of the actual descendant ideals matches all seven
local polynomials in the bottom-up solution. -/
theorem patrol_subtree_polynomials (v : Fin 7) :
    size_polynomial (PatrolSubtree v) = expected_subtree v := by
  rw [size_polynomial_congr (descendants_order_iso v)]
  ext k
  rw [part_coeff]
  by_cases small : k < 8
  · exact expected_subtree_coeff_by_listing v ⟨k, small⟩
  · rw [listed_count_above _ (by omega), expected_subtree_coeff_above v (by omega)]

/-- The two ways to select two sites below `a` are the specified pairs. -/
theorem a_two_site_choices :
    (((univ : Finset (Finset (Fin 7))).filter (fun S => legal (descendants 1) S = true)).filter
      (fun S => S.card = 2)) = {({1, 3} : Finset (Fin 7)), {1, 4}} := by
  decide

/-- After choosing the root, the three feasible branch allocations contribute
two, two, and one ideals of total size four. -/
theorem four_site_allocations :
    let a := size_polynomial (PatrolSubtree 1)
    let b := size_polynomial (PatrolSubtree 2)
    a.coeff 3 * b.coeff 0 = 2 ∧ a.coeff 2 * b.coeff 1 = 2 ∧ a.coeff 1 * b.coeff 2 = 1 := by
  dsimp only
  rw [patrol_subtree_polynomials 1, patrol_subtree_polynomials 2]
  norm_num [expected_subtree, coeff_add, coeff_C_mul, coeff_X_pow, coeff_one, coeff_X]

private def whole_patrol_iso : tree.Ancestry ≃o PatrolSubtree 0 where
  toFun v := ⟨v, tree.root_le v⟩
  invFun := Subtype.val
  left_inv _ := rfl
  right_inv _ := Subtype.ext rfl
  map_rel_iff' := Iff.rfl

theorem size_polynomial_patrol : size_polynomial tree.Ancestry = expected_polynomial := by
  rw [size_polynomial_congr whole_patrol_iso, patrol_subtree_polynomials]
  rfl

theorem four_site_patrols :
    ((univ : Finset (OrderIdeal tree.Ancestry)).filter (fun I => I.val.card = 4)).card = 5 := by
  rw [← size_polynomial_coeff, size_polynomial_patrol]
  norm_num [expected_polynomial, coeff_add, coeff_C_mul, coeff_X_pow, coeff_one, coeff_X]

theorem root_children (v : Fin 7) :
    tree.graph.Adj tree.root v ↔ v = 1 ∨ v = 2 := by
  change graph.Adj 0 v ↔ _
  rw [graph, fromEdgeSet_adj]
  exact (by decide : ∀ v : Fin 7, s(0, v) ∈ edges ∧ 0 ≠ v ↔ v = 1 ∨ v = 2) v

theorem patrol_branch_factorization :
    size_polynomial tree.Ancestry = 1 + X *
      (size_polynomial (PatrolSubtree 1) * size_polynomial (PatrolSubtree 2)) := by
  rw [size_polynomial_patrol, patrol_subtree_polynomials 1, patrol_subtree_polynomials 2]
  norm_num [expected_subtree, expected_polynomial]
  ring

end Patrol

end

end MathLibrary.Combinatorics.OrderIdealEnumerators.Forests
