import MathLibrary.Combinatorics.OrderIdealEnumerators.Forests.Roots
import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Data.Fintype.Option
import Mathlib.Algebra.Polynomial.Eval.Defs

namespace MathLibrary.Combinatorics.OrderIdealEnumerators.Extrema

open Finset Polynomial SimpleGraph
open Forests Forests.GraphRootedTree
open scoped BigOperators Classical

noncomputable section

variable {V : Type*} [Fintype V] (T : GraphRootedTree V)

/-- Evaluating the actual size enumerator at one counts its ideals. -/
theorem size_polynomial_eval_one (P : Type*) [PartialOrder P] [Fintype P] :
    (size_polynomial P).eval 1 = Fintype.card (OrderIdeal P) := by
  simp [size_polynomial, Polynomial.eval_finset_sum]

private theorem card_ancestry : Fintype.card T.Ancestry = Fintype.card V :=
  Fintype.card_congr ⟨Ancestry.vertex, Ancestry.mk, fun ⟨_⟩ ↦ rfl, fun _ ↦ rfl⟩

/-- The empty ideal and the principal ideals give one ideal for each vertex
and one more for the empty selection. -/
def elementary_ideal : Option T.Ancestry → OrderIdeal T.Ancestry
  | none => ⟨∅, fun _ _ _ h ↦ (notMem_empty _ h).elim⟩
  | some v => ⟨lower_cone v, fun _ _ h hm ↦
      mem_lower_cone.mpr (h.trans (mem_lower_cone.mp hm))⟩

theorem elementary_ideal_injective : Function.Injective (elementary_ideal T) := by
  intro p q h
  cases p with
  | none =>
    cases q with
    | none => rfl
    | some q =>
      have hq : q ∈ (elementary_ideal T (some q)).val := mem_lower_cone.mpr le_rfl
      rw [← h] at hq
      exact (notMem_empty _ hq).elim
  | some p =>
    cases q with
    | none =>
      have hp : p ∈ (elementary_ideal T (some p)).val := mem_lower_cone.mpr le_rfl
      rw [h] at hp
      exact (notMem_empty _ hp).elim
    | some q =>
      have hp : p ∈ (elementary_ideal T (some q)).val := h ▸ (mem_lower_cone.mpr le_rfl)
      have hq : q ∈ (elementary_ideal T (some p)).val := h.symm ▸ (mem_lower_cone.mpr le_rfl)
      exact congrArg some (le_antisymm (mem_lower_cone.mp hp) (mem_lower_cone.mp hq))

theorem tree_ideal_count_lower :
    Fintype.card V + 1 ≤ (size_polynomial T.Ancestry).eval 1 := by
  rw [size_polynomial_eval_one, ← card_ancestry T, ← Fintype.card_option]
  exact Fintype.card_le_of_injective _ (elementary_ideal_injective T)

/-- The root-to-end path visits every vertex. -/
def HasSpanningRootPath : Prop :=
  ∃ v : V, ∀ p : V, p ∈ (T.root_walk v).support

omit [Fintype V] in
private theorem ancestor_of_idx_le {u v w : T.Ancestry} (hu : u ≤ w) (hv : v ≤ w)
    (h : (T.root_walk w.vertex).support.idxOf u.vertex ≤
      (T.root_walk w.vertex).support.idxOf v.vertex) : u ≤ v := by
  change u.vertex ∈ (T.root_walk w.vertex).support at hu
  change v.vertex ∈ (T.root_walk w.vertex).support at hv
  change u.vertex ∈ (T.root_walk v.vertex).support
  rw [T.root_walk_prefix hv]
  let p := T.root_walk w.vertex
  have hle : p.support.idxOf u.vertex ≤ (p.takeUntil v.vertex hv).length := by
    rw [Walk.length_takeUntil]
    exact h
  have hget : (p.takeUntil v.vertex hv).getVert (p.support.idxOf u.vertex) = u.vertex :=
    (Walk.getVert_takeUntil hv hle).trans (p.getVert_support_idxOf hu)
  exact hget ▸ (p.takeUntil v.vertex hv).getVert_mem_support _

omit [Fintype V] in
private theorem ancestry_total_on_root_path {v : V} (h : ∀ p : V, p ∈ (T.root_walk v).support)
    (a b : T.Ancestry) : a ≤ b ∨ b ≤ a := by
  rcases le_total ((T.root_walk v).support.idxOf a.vertex) ((T.root_walk v).support.idxOf b.vertex) with hab | hba
  · exact Or.inl (ancestor_of_idx_le T (w := ⟨v⟩) (h a.vertex) (h b.vertex) hab)
  · exact Or.inr (ancestor_of_idx_le T (w := ⟨v⟩) (h b.vertex) (h a.vertex) hba)

theorem lower_eq_iff_spanning_root_path :
    (size_polynomial T.Ancestry).eval 1 = Fintype.card V + 1 ↔ HasSpanningRootPath T := by
  rw [size_polynomial_eval_one, ← card_ancestry T, ← Fintype.card_option]
  constructor
  · intro h
    have surj := ((Fintype.bijective_iff_injective_and_card (elementary_ideal T)).mpr
      ⟨elementary_ideal_injective T, h.symm⟩).2
    let full : OrderIdeal T.Ancestry := ⟨univ, fun _ _ _ _ ↦ mem_univ _⟩
    obtain ⟨p, hp⟩ := surj full
    cases p with
    | none =>
      have hr : T.root_vertex ∈ (elementary_ideal T none).val := hp.symm ▸ mem_univ _
      exact (notMem_empty _ hr).elim
    | some p =>
      refine ⟨p.vertex, fun v ↦ ?_⟩
      have hm : (⟨v⟩ : T.Ancestry) ∈ (elementary_ideal T (some p)).val := hp.symm ▸ mem_univ _
      exact mem_lower_cone.mp hm
  · rintro ⟨v, hv⟩
    have surj : Function.Surjective (elementary_ideal T) := by
      intro I
      by_cases h : I.val.Nonempty
      · obtain ⟨p, hp, hmax⟩ := Finset.exists_maximal h
        refine ⟨some p, Subtype.ext ?_⟩
        ext q
        change q ∈ lower_cone p ↔ q ∈ I.val
        rw [mem_lower_cone]
        constructor
        · exact fun hqp ↦ I.property hqp hp
        · intro hq
          rcases ancestry_total_on_root_path T hv q p with hqp | hpq
          · exact hqp
          · exact hmax hq hpq
      · exact ⟨none, Subtype.ext ((Finset.not_nonempty_iff_eq_empty.mp h).symm)⟩
    exact (Fintype.card_congr (Equiv.ofBijective _ ⟨elementary_ideal_injective T, surj⟩)).symm

/-- The induced order outside the least root vertex. -/
abbrev Nonroot := WithoutLower T.root_vertex

private def nonroot_point (v : V) (h : v ≠ T.root) : Nonroot T :=
  ⟨⟨v⟩, fun hv ↦ h (congrArg Ancestry.vertex (T.le_root_iff.mp hv))⟩

theorem card_nonroot : Fintype.card (Nonroot T) = Fintype.card V - 1 := by
  rw [Fintype.card_subtype_compl (fun v : T.Ancestry ↦ v ≤ T.root_vertex)]
  rw [Fintype.card_congr (Equiv.subtypeEquivRight (fun _ ↦ T.le_root_iff)),
    Fintype.card_subtype_eq, card_ancestry T]

/-- Removing the least root identifies the nonempty-ideal contribution with
the actual ideals of the induced order on the remaining vertices. -/
theorem tree_eval_one_delete_root :
    (size_polynomial T.Ancestry).eval 1 = 1 + Fintype.card (OrderIdeal (Nonroot T)) := by
  letI : IsEmpty (WithoutUpper T.root_vertex) := ⟨fun x ↦ x.property (T.root_le x.val)⟩
  have hc : lower_cone T.root_vertex = {T.root_vertex} := by
    ext v
    rw [mem_lower_cone, mem_singleton]
    exact T.le_root_iff
  rw [size_polynomial_deletion T.root_vertex, size_polynomial_empty (P := WithoutUpper T.root_vertex),
    hc, card_singleton]
  simp [size_polynomial_eval_one]

theorem tree_ideal_count_upper :
    (size_polynomial T.Ancestry).eval 1 ≤ 1 + 2 ^ (Fintype.card V - 1) := by
  rw [tree_eval_one_delete_root, ← card_nonroot T, ← Fintype.card_finset]
  exact Nat.add_le_add_left (Fintype.card_le_of_injective _ Subtype.val_injective) 1

/-- Every non-root vertex is a child of the root. -/
def AllNonrootChildren : Prop :=
  ∀ v : V, v ≠ T.root → T.graph.Adj T.root v

omit [Fintype V] in
private theorem nonroot_le_eq_of_all_children (h : AllNonrootChildren T)
    {a b : Nonroot T} (hab : a ≤ b) : a = b := by
  have bn : b.val.vertex ≠ T.root :=
    fun e ↦ b.property (T.le_root_iff.mpr (Ancestry.ext e))
  have hn : a.val.vertex ≠ T.root :=
    fun e ↦ a.property (T.le_root_iff.mpr (Ancestry.ext e))
  have he := T.root_walk_eq (.cons (h b.val.vertex bn) .nil) (Path.singleton (h b.val.vertex bn)).property
  change a.val.vertex ∈ (T.root_walk b.val.vertex).support at hab
  rw [he, Walk.support_cons, List.mem_cons, Walk.mem_support_nil_iff] at hab
  exact Subtype.ext (Ancestry.ext (hab.resolve_left hn))

omit [Fintype V] in
/-- For a non-child vertex, the singleton in the root-deleted order omits
the intermediate child on its root path. -/
theorem nonchild_singleton_missing {v : V} (hv : v ≠ T.root) (hn : ¬ T.graph.Adj T.root v) :
    ¬ ∃ I : OrderIdeal (Nonroot T), I.val = {nonroot_point T v hv} := by
  obtain ⟨c, hc, _⟩ := T.unique_child hv
  have hcAdj : T.graph.Adj T.root c.val := c.property
  let w := nonroot_point T c.val hcAdj.ne.symm
  let z := nonroot_point T v hv
  have hwz : w ≤ z := hc
  rintro ⟨I, he⟩
  have hz : z ∈ I.val := by
    rw [he]
    exact mem_singleton_self _
  have hw : w ∈ I.val := I.property hwz hz
  rw [he, mem_singleton] at hw
  have heq : c.val = v := congrArg (fun x : Nonroot T ↦ x.val.vertex) hw
  exact hn (heq ▸ hcAdj)

theorem upper_eq_iff_all_nonroot_children :
    (size_polynomial T.Ancestry).eval 1 = 1 + 2 ^ (Fintype.card V - 1) ↔ AllNonrootChildren T := by
  rw [tree_eval_one_delete_root, ← card_nonroot T, ← Fintype.card_finset, Nat.add_left_cancel_iff]
  let f : OrderIdeal (Nonroot T) → Finset (Nonroot T) := Subtype.val
  constructor
  · intro h v hv
    by_contra hn
    have surj := ((Fintype.bijective_iff_injective_and_card f).mpr
      ⟨Subtype.val_injective, h⟩).2
    exact nonchild_singleton_missing T hv hn (surj {nonroot_point T v hv})
  · intro h
    have surj : Function.Surjective f := by
      intro s
      let I : OrderIdeal (Nonroot T) := ⟨s, fun x y hxy hx ↦
        (nonroot_le_eq_of_all_children T h hxy).symm ▸ hx⟩
      exact ⟨I, rfl⟩
    exact Fintype.card_congr (Equiv.ofBijective f ⟨Subtype.val_injective, surj⟩)

theorem both_bounds_equal_of_card_one_or_two
    (h : Fintype.card V = 1 ∨ Fintype.card V = 2) :
    (size_polynomial T.Ancestry).eval 1 = Fintype.card V + 1 ∧
      (size_polynomial T.Ancestry).eval 1 = 1 + 2 ^ (Fintype.card V - 1) := by
  have hl := tree_ideal_count_lower T
  have hu := tree_ideal_count_upper T
  rcases h with h | h
  · simp only [h] at hl hu ⊢
    omega
  · simp only [h] at hl hu ⊢
    omega

/-- A graph isomorphism from a nonempty standard path taking its first
vertex to the prescribed root. The one-vertex path is allowed. -/
def IsEndpointPath : Prop :=
  ∃ (n : ℕ) (e : pathGraph (n + 1) ≃g T.graph), e 0 = T.root

omit [Fintype V] in
private theorem spanning_path_is_endpoint_path (h : HasSpanningRootPath T) : IsEndpointPath T := by
  obtain ⟨v, hv⟩ := h
  let w := T.root_walk v
  let W := w.toSubgraph
  have hm (p : V) : p ∈ W.verts := w.mem_verts_toSubgraph.mpr (hv p)
  let f : W.coe →g W.spanningCoe :=
    { toFun := Subtype.val
      map_rel' := fun h ↦ h }
  have hf : Function.Surjective f := fun p ↦ ⟨⟨p, hm p⟩, rfl⟩
  have hle : W.spanningCoe ≤ T.graph := W.spanningCoe_le
  have htree : W.spanningCoe.IsTree :=
    ⟨SimpleGraph.Connected.map f hf w.toSubgraph_connected, T.isTree.isAcyclic.anti hle⟩
  have hmax := (T.isTree.connected.maximal_le_isAcyclic_iff_isTree hle).mpr htree
  have he : W.spanningCoe = T.graph :=
    le_antisymm hle (hmax.2 ⟨le_rfl, T.isTree.isAcyclic⟩ hle)
  let e : W.coe ≃g T.graph :=
    { toEquiv := Equiv.ofBijective Subtype.val ⟨Subtype.val_injective, hf⟩
      map_rel_iff' := fun {a b} ↦ by
        change T.graph.Adj a.val b.val ↔ W.Adj a.val b.val
        exact Iff.of_eq (congrArg (fun H : SimpleGraph V ↦ H.Adj a.val b.val) he.symm) }
  let fpath := (T.root_walk_isPath v).pathGraphIsoToSubgraph.trans e
  refine ⟨w.length, fpath, ?_⟩
  change w.support[0] = T.root
  rw [Walk.support_getElem_eq_getVert]
  simp

private def endpoint_walk (n : ℕ) (i : Fin (n + 1)) :
    (pathGraph (n + 1)).Walk 0 i :=
  Fin.induction (motive := fun i ↦ (pathGraph (n + 1)).Walk 0 i) .nil
    (fun _ p ↦ p.concat (pathGraph_adj.mpr (Or.inl rfl))) i

private theorem endpoint_walk_zero (n : ℕ) : endpoint_walk n 0 = .nil := by
  simp [endpoint_walk]

private theorem endpoint_walk_succ (n : ℕ) (i : Fin n) :
    endpoint_walk n i.succ =
      (endpoint_walk n i.castSucc).concat (pathGraph_adj.mpr (Or.inl rfl)) := by
  simp [endpoint_walk]

private theorem mem_endpoint_walk_support (n : ℕ) (i j : Fin (n + 1)) :
    j ∈ (endpoint_walk n i).support ↔ j ≤ i := by
  induction i using Fin.induction with
  | zero =>
    rw [endpoint_walk_zero, Walk.mem_support_nil_iff]
    exact ⟨fun h ↦ h.le, fun h ↦ le_antisymm h (Fin.zero_le _)⟩
  | succ i ih =>
    rw [endpoint_walk_succ, Walk.support_concat, List.concat_eq_append, List.mem_append, ih, List.mem_singleton]
    simp only [Fin.le_def, Fin.val_castSucc, Fin.val_succ, ← Fin.val_inj]
    omega

private theorem endpoint_walk_isPath (n : ℕ) (i : Fin (n + 1)) : (endpoint_walk n i).IsPath := by
  induction i using Fin.induction with
  | zero => simp [endpoint_walk_zero]
  | succ i ih =>
    rw [endpoint_walk_succ]
    apply ih.concat
    rw [mem_endpoint_walk_support]
    exact (Fin.castSucc_lt_succ (i := i)).not_ge

omit [Fintype V] in
private theorem endpoint_path_has_spanning_root_path (h : IsEndpointPath T) :
    HasSpanningRootPath T := by
  obtain ⟨n, e, hr⟩ := h
  let p := endpoint_walk n (Fin.last n)
  let w : T.graph.Walk T.root (e (Fin.last n)) := (p.map e.toHom).copy hr rfl
  have hw : w.IsPath := by
    rw [show w = (p.map e.toHom).copy hr rfl from rfl, Walk.isPath_copy]
    exact Walk.map_isPath_of_injective e.injective (endpoint_walk_isPath n (Fin.last n))
  refine ⟨e (Fin.last n), fun v ↦ ?_⟩
  obtain ⟨i, rfl⟩ := e.surjective v
  rw [T.root_walk_eq w hw, show w = (p.map e.toHom).copy hr rfl from rfl,
    Walk.support_copy, Walk.support_map]
  exact List.mem_map.mpr ⟨i, (mem_endpoint_walk_support n (Fin.last n) i).mpr (Fin.le_last i), rfl⟩

omit [Fintype V] in
theorem spanning_root_path_iff_endpoint_path : HasSpanningRootPath T ↔ IsEndpointPath T :=
  ⟨spanning_path_is_endpoint_path T, endpoint_path_has_spanning_root_path T⟩

/-- The lower equality is precisely a path graph with its root at an endpoint. -/
theorem lower_eq_iff_endpoint_path :
    (size_polynomial T.Ancestry).eval 1 = Fintype.card V + 1 ↔ IsEndpointPath T :=
  (lower_eq_iff_spanning_root_path T).trans (spanning_root_path_iff_endpoint_path T)

end

end MathLibrary.Combinatorics.OrderIdealEnumerators.Extrema
