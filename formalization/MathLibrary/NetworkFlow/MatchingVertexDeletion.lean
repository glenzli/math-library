import MathLibrary.NetworkFlow.GallaiEdmondsSets
import MathLibrary.NetworkFlow.GallaiEdmondsDecomposition
import Mathlib.Combinatorics.SimpleGraph.Hasse

set_option autoImplicit false
set_option warningAsError true

open Set SimpleGraph
open scoped BigOperators

namespace MathLibrary.NetworkFlow.TutteDeficiency.GallaiEdmonds

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

abbrev deleteVertex (G : SimpleGraph V) (v : V) := G.induce ({v} : Set V)ᶜ

/-- The maximum matching cardinality, expressed using the Tutte–Berge deficiency. -/
noncomputable def matchingNumber (G : SimpleGraph V) : ℕ := (Nat.card V - deficiency G) / 2

private theorem covered_card_eq_twice {M : G.Subgraph} (hM : M.IsMatching) :
    M.verts.ncard = 2 * matchingSize M := by
  classical
  let deg := fun v : M.verts => @SimpleGraph.degree _ M.coe v (M.coe.neighborSetFintype v)
  have hDegree (v : M.verts) : deg v = 1 := by
    apply (@SimpleGraph.degree_eq_one_iff_existsUnique_adj _ M.coe v (M.coe.neighborSetFintype v)).mpr
    obtain ⟨w, hw, huniq⟩ := hM v.property
    exact ⟨⟨w, M.edge_vert hw.symm⟩, hw, fun y hy => Subtype.ext (huniq y.val hy)⟩
  calc
    M.verts.ncard = Nat.card M.verts := (Nat.card_coe_set_eq M.verts).symm
    _ = Fintype.card M.verts := Nat.card_eq_fintype_card
    _ = ∑ _ : M.verts, (1 : ℕ) := by simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ, Nat.cast_id]
    _ = ∑ v : M.verts, deg v := Finset.sum_congr rfl (fun v _ => (hDegree v).symm)
    _ = _ := by
      have h := M.coe.sum_degrees_eq_twice_card_edges
      rw [SimpleGraph.edgeFinset_card, Fintype.card_eq_nat_card, Nat.card_coe_set_eq] at h
      exact h

private theorem size_and_unmatched {M : G.Subgraph} (hM : M.IsMatching) :
    2 * matchingSize M + unmatched M = Nat.card V :=
  covered_card_eq_twice hM ▸ Set.ncard_add_ncard_compl M.verts

theorem matching_size_le_number {M : G.Subgraph} (hM : M.IsMatching) : matchingSize M ≤ matchingNumber G := by
  have hc := size_and_unmatched hM
  have hd := deficiency_le_unmatched hM
  unfold matchingNumber
  omega

theorem matching_size_eq_number_iff {M : G.Subgraph} (hM : M.IsMatching) :
    matchingSize M = matchingNumber G ↔ unmatched M = deficiency G := by
  have h := size_and_unmatched hM
  obtain ⟨N, hN, _, hu, _⟩ := tutte_berge (G := G)
  have hn := size_and_unmatched hN
  unfold matchingNumber
  omega

private def deletionHom (G : SimpleGraph V) (v : V) : deleteVertex G v →g G :=
  ⟨Subtype.val, fun h => h⟩

private def restrictAtVertex {M : G.Subgraph} (hM : M.IsMatching) (v : V) : (deleteVertex G v).Subgraph where
  verts := {x | x.val ∈ M.verts ∧ ¬ M.Adj x.val v}
  Adj x y := M.Adj x.val y.val
  adj_sub h := M.adj_sub h
  edge_vert {_ y} h := ⟨M.edge_vert h, fun hv => y.property (hM.eq_of_adj_left h hv)⟩
  symm _ _ h := M.symm h

omit [Fintype V] in
private theorem restrictAtVertex_matching {M : G.Subgraph} (hM : M.IsMatching) (v : V) :
    (restrictAtVertex hM v).IsMatching := by
  intro x hx
  have h : x.val ∈ M.verts ∧ ¬ M.Adj x.val v := hx
  obtain ⟨y, hy, hu⟩ := hM h.1
  exact ⟨⟨y, fun he => h.2 (he ▸ hy)⟩, hy, fun z hz => Subtype.ext (hu z.val hz)⟩

private theorem restrictAtVertex_card {M : G.Subgraph} (hM : M.IsMatching) (v : V) :
    M.verts.ncard ≤ (restrictAtVertex hM v).verts.ncard + 2 := by
  let N := restrictAtVertex hM v
  let S : Set V := Subtype.val '' N.verts
  have hSub : M.verts ⊆ S ∪ ({v} ∪ M.neighborSet v) := by
    intro x hx
    by_cases he : x = v
    · exact Or.inr (Or.inl he)
    · by_cases h : M.Adj x v
      · exact Or.inr (Or.inr (M.symm h))
      · exact Or.inl ⟨⟨x, he⟩, ⟨hx, h⟩, rfl⟩
  have hNeighbors : (M.neighborSet v).ncard ≤ 1 := (Set.ncard_le_one).mpr
    (fun _ hx _ hy => hM.eq_of_adj_left hx hy)
  have hUnion := Set.ncard_union_le ({v} : Set V) (M.neighborSet v)
  rw [Set.ncard_singleton] at hUnion
  have hS : S.ncard = N.verts.ncard := Set.ncard_image_of_injective _ Subtype.val_injective
  have hUpper := (Set.ncard_le_ncard hSub).trans (Set.ncard_union_le S _)
  change M.verts.ncard ≤ N.verts.ncard + 2
  omega

omit [Fintype V] in
private theorem restrictAtVertex_card_if_unmatched {M : G.Subgraph} (hM : M.IsMatching) {v : V} (hv : v ∉ M.verts) :
    (restrictAtVertex hM v).verts.ncard = M.verts.ncard := by
  have hImage : Subtype.val '' (restrictAtVertex hM v).verts = M.verts := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hy.1
    · intro hx
      have hne : x ≠ v := fun he => hv (he ▸ hx)
      exact ⟨⟨x, hne⟩, ⟨hx, fun h => hv (M.edge_vert h.symm)⟩, rfl⟩
  exact (Set.ncard_image_of_injective _ Subtype.val_injective).symm.trans (congrArg Set.ncard hImage)

private theorem liftFromDeletion_size [DecidableEq V] (v : V) {N : (deleteVertex G v).Subgraph}
    (hN : N.IsMatching) : matchingSize (N.map (deletionHom G v)) = matchingSize N := by
  have hm := hN.map (deletionHom G v) Subtype.val_injective
  have hc : (N.map (deletionHom G v)).verts.ncard = N.verts.ncard :=
    Set.ncard_image_of_injective _ Subtype.val_injective
  rw [covered_card_eq_twice hm, covered_card_eq_twice hN] at hc
  omega

theorem matching_number_vertex_deletion_bounds [DecidableEq V] (v : V) :
    matchingNumber (deleteVertex G v) ≤ matchingNumber G ∧ matchingNumber G ≤ matchingNumber (deleteVertex G v) + 1 := by
  constructor
  · obtain ⟨N, hN, _, hu, _⟩ := tutte_berge (G := deleteVertex G v)
    have hLift := matching_size_le_number (hN.map (deletionHom G v) Subtype.val_injective)
    rwa [liftFromDeletion_size v hN, (matching_size_eq_number_iff hN).mpr hu] at hLift
  · obtain ⟨M, hM, _, hu, _⟩ := tutte_berge (G := G)
    let N := restrictAtVertex hM v
    have hN : N.IsMatching := restrictAtVertex_matching hM v
    have hDrop : M.verts.ncard ≤ N.verts.ncard + 2 := restrictAtVertex_card hM v
    rw [covered_card_eq_twice hM, covered_card_eq_twice hN, (matching_size_eq_number_iff hM).mpr hu] at hDrop
    have hSize := matching_size_le_number hN
    omega

/-- A vertex can be exposed in a maximum matching exactly when deleting it preserves the
maximum number of matching edges.

Math Workspace anchor: h-da937a0d3e7ced11 -/
theorem exposed_iff_matching_number_delete_eq [DecidableEq V] (v : V) :
    v ∈ D G ↔ matchingNumber (deleteVertex G v) = matchingNumber G := by
  constructor
  · rintro ⟨M, hv⟩
    let N := restrictAtVertex M.property.1 v
    have hN : N.IsMatching := restrictAtVertex_matching M.property.1 v
    have hEq : N.verts.ncard = M.val.verts.ncard := restrictAtVertex_card_if_unmatched M.property.1 hv
    rw [covered_card_eq_twice hN, covered_card_eq_twice M.property.1,
      (matching_size_eq_number_iff M.property.1).mpr M.property.2] at hEq
    have hNSize := matching_size_le_number hN
    exact le_antisymm (matching_number_vertex_deletion_bounds v).1 (by omega)
  · intro h
    obtain ⟨N, hN, _, hu, _⟩ := tutte_berge (G := deleteVertex G v)
    let M := N.map (deletionHom G v)
    have hM : M.IsMatching := hN.map _ Subtype.val_injective
    have hSize : matchingSize M = matchingNumber G :=
      (liftFromDeletion_size v hN).trans (((matching_size_eq_number_iff hN).mpr hu).trans h)
    refine ⟨⟨M, hM, (matching_size_eq_number_iff hM).mp hSize⟩, ?_⟩
    rintro ⟨x, _, hx⟩
    exact x.property (show x.val = v from hx)

theorem matching_number_delete_of_ne [DecidableEq V] (v : V)
    (h : matchingNumber (deleteVertex G v) ≠ matchingNumber G) :
    matchingNumber G = matchingNumber (deleteVertex G v) + 1 := by
  obtain ⟨hl, hu⟩ := matching_number_vertex_deletion_bounds (G := G) v
  omega

namespace FivePathExample

private abbrev fivePath := pathGraph 5

private theorem two_edges_leave (v a b c d : Fin 5) (hab : fivePath.Adj a b) (hcd : fivePath.Adj c d)
    (hDisjoint : Disjoint ({a, b} : Set (Fin 5)) {c, d})
    (hSkip : v ∉ ({a, b} : Set (Fin 5)) ∧ v ∉ ({c, d} : Set (Fin 5))) :
    ∃ M : fivePath.Subgraph, M.IsMatching ∧ unmatched M = 1 ∧ v ∉ M.verts := by
  let A := fivePath.subgraphOfAdj hab
  let B := fivePath.subgraphOfAdj hcd
  have hA := Subgraph.IsMatching.subgraphOfAdj hab
  have hB := Subgraph.IsMatching.subgraphOfAdj hcd
  have hD : Disjoint A.support B.support := by
    rw [hA.support_eq_verts, hB.support_eq_verts]
    exact hDisjoint
  have hCard : (A ⊔ B).verts.ncard = 4 := by
    rw [Subgraph.verts_sup]
    change (({a, b} : Set (Fin 5)) ∪ {c, d}).ncard = 4
    rw [Set.ncard_union_eq hDisjoint, Set.ncard_pair hab.ne, Set.ncard_pair hcd.ne]
  have hSum := Set.ncard_add_ncard_compl (A ⊔ B).verts
  change (A ⊔ B).verts.ncard + unmatched (A ⊔ B) = Nat.card (Fin 5) at hSum
  rw [hCard, Nat.card_fin] at hSum
  exact ⟨A ⊔ B, hA.sup hB hD, by omega, fun h => h.elim hSkip.1 hSkip.2⟩

private theorem good_vertex_matching (v : Fin 5) (hv : v = 0 ∨ v = 2 ∨ v = 4) :
    ∃ M : fivePath.Subgraph, M.IsMatching ∧ unmatched M = 1 ∧ v ∉ M.verts := by
  rcases hv with rfl | rfl | rfl
  · refine two_edges_leave 0 1 2 3 4 (pathGraph_adj.mpr (by decide)) (pathGraph_adj.mpr (by decide)) ?_ ?_
    · rw [Set.disjoint_left]
      rintro _ (rfl | rfl) (h | h) <;> simp at h
    · simp
  · refine two_edges_leave 2 0 1 3 4 (pathGraph_adj.mpr (by decide)) (pathGraph_adj.mpr (by decide)) ?_ ?_
    · rw [Set.disjoint_left]
      rintro _ (rfl | rfl) (h | h) <;> simp at h
    · simp
  · refine two_edges_leave 4 0 1 2 3 (pathGraph_adj.mpr (by decide)) (pathGraph_adj.mpr (by decide)) ?_ ?_
    · rw [Set.disjoint_left]
      rintro _ (rfl | rfl) (h | h) <;> simp at h
    · simp

theorem five_path_deficiency : deficiency (pathGraph 5) = 1 := by
  obtain ⟨N, hN, hn, _⟩ := good_vertex_matching 0 (Or.inl rfl)
  have hUpper := (deficiency_le_unmatched hN).trans_eq hn
  obtain ⟨S, hS⟩ := deficiency_attained (pathGraph 5)
  have hp := odd_deficit_parity (pathGraph 5) S
  rw [← hS, Nat.card_fin] at hp
  exact le_antisymm hUpper (by omega)

theorem five_path_matching_number : matchingNumber (pathGraph 5) = 2 := by
  simp [matchingNumber, five_path_deficiency]

private theorem not_exposed_if_endpoint_needs {v u : Fin 5} (hu : u ≠ v) (hf : ∀ w, fivePath.Adj u w → w = v) :
    v ∉ D fivePath := by
  rintro ⟨M, hv⟩
  have hn : M.val.vertsᶜ.ncard = 1 := M.property.2.trans five_path_deficiency
  have hSingleton : ({v} : Set (Fin 5)) = M.val.vertsᶜ :=
    Set.eq_of_subset_of_ncard_le (Set.singleton_subset_iff.mpr hv) (by rw [Set.ncard_singleton, hn])
  have hU : u ∈ M.val.verts := by
    by_contra hu'
    have h : u ∈ M.val.vertsᶜ := hu'
    rw [← hSingleton] at h
    exact hu h
  obtain ⟨w, hw, _⟩ := M.property.1 hU
  exact hv ((hf w (M.val.adj_sub hw)) ▸ M.val.edge_vert hw.symm)

theorem five_path_exposed_vertices : D (pathGraph 5) = {0, 2, 4} := by
  ext v
  constructor
  · intro hv
    rcases (by decide : ∀ u : Fin 5, u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4) v with rfl | rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · have hf (w : Fin 5) (h : fivePath.Adj 0 w) : w = 1 :=
        (by decide : ∀ x : Fin 5, 0 + 1 = x.val ∨ x.val + 1 = 0 → x = 1) w (pathGraph_adj.mp h)
      exact (not_exposed_if_endpoint_needs (u := 0) (by decide) hf hv).elim
    · exact Or.inr (Or.inl rfl)
    · have hf (w : Fin 5) (h : fivePath.Adj 4 w) : w = 3 :=
        (by decide : ∀ x : Fin 5, 4 + 1 = x.val ∨ x.val + 1 = 4 → x = 3) w (pathGraph_adj.mp h)
      exact (not_exposed_if_endpoint_needs (u := 4) (by decide) hf hv).elim
    · exact Or.inr (Or.inr rfl)
  · intro hv
    obtain ⟨M, hm, hCount, hV⟩ := good_vertex_matching v hv
    exact ⟨⟨M, hm, hCount.trans five_path_deficiency.symm⟩, hV⟩

/-- Exercise 18.4, the two path lengths give the exact matching number after any deletion.

Math Workspace anchor: h-5a852da3cf2fdc70 -/
theorem five_path_deleted_number (v : Fin 5) :
    matchingNumber (deleteVertex (pathGraph 5) v) = v.val / 2 + (4 - v.val) / 2 := by
  have hn := five_path_matching_number
  have h := exposed_iff_matching_number_delete_eq (G := fivePath) v
  rw [five_path_exposed_vertices] at h
  by_cases hv : v = 0 ∨ v = 2 ∨ v = 4
  · rw [h.mp hv, hn]
    exact ((by decide : ∀ u : Fin 5, u = 0 ∨ u = 2 ∨ u = 4 → u.val / 2 + (4 - u.val) / 2 = 2) v hv).symm
  · have hd := matching_number_delete_of_ne (G := fivePath) v (fun hEq => hv (h.mpr hEq))
    have ha : v.val / 2 + (4 - v.val) / 2 = 1 :=
      (by decide : ∀ u : Fin 5, ¬ (u = 0 ∨ u = 2 ∨ u = 4) → u.val / 2 + (4 - u.val) / 2 = 1) v hv
    have hd' : 2 = matchingNumber (deleteVertex (pathGraph 5) v) + 1 := hn.symm.trans hd
    rw [ha]
    omega

theorem five_path_attachment_and_core : A (pathGraph 5) = {1, 3} ∧ C (pathGraph 5) = ∅ := by
  have hA : A fivePath = {1, 3} := by
    ext x
    simp only [A, Set.mem_setOf_eq, five_path_exposed_vertices, Set.mem_insert_iff, Set.mem_singleton_iff, pathGraph_adj]
    exact (by decide : ∀ u : Fin 5, (¬ (u = 0 ∨ u = 2 ∨ u = 4) ∧
      (∃ w : Fin 5, (w = 0 ∨ w = 2 ∨ w = 4) ∧ (u.val + 1 = w.val ∨ w.val + 1 = u.val))) ↔ u = 1 ∨ u = 3) x
  refine ⟨hA, ?_⟩
  rw [C, five_path_exposed_vertices, hA]
  ext x
  exact (by decide : ∀ u : Fin 5, ¬ ((u = 0 ∨ u = 2 ∨ u = 4) ∨ u = 1 ∨ u = 3) ↔ False) x

theorem five_path_exposed_subgraph_edgeless : (pathGraph 5).induce (D (pathGraph 5)) = ⊥ := by
  apply bot_unique
  intro u v h
  have hu : u.val ∈ ({0, 2, 4} : Set (Fin 5)) := five_path_exposed_vertices ▸ u.property
  have hv : v.val ∈ ({0, 2, 4} : Set (Fin 5)) := five_path_exposed_vertices ▸ v.property
  have hNo : ∀ x y : Fin 5, (x = 0 ∨ x = 2 ∨ x = 4) → (y = 0 ∨ y = 2 ∨ y = 4) →
    ¬ (x.val + 1 = y.val ∨ y.val + 1 = x.val) := by decide
  exact (hNo u.val v.val hu hv (pathGraph_adj.mp h)).elim

theorem five_path_deficit_formula : Nat.card (ExposedComponents (pathGraph 5)) = 3 ∧
    deficiency (pathGraph 5) = Nat.card (ExposedComponents (pathGraph 5)) - (A (pathGraph 5)).ncard := by
  have hd := (gallai_edmonds (pathGraph 5)).2.2.2.1
  have hn : (A (pathGraph 5)).ncard = 2 := by
    rw [five_path_attachment_and_core.1, Set.ncard_pair (by decide : (1 : Fin 5) ≠ 3)]
  refine ⟨?_, hd⟩
  rw [five_path_deficiency, hn] at hd
  omega

end FivePathExample

end MathLibrary.NetworkFlow.TutteDeficiency.GallaiEdmonds
