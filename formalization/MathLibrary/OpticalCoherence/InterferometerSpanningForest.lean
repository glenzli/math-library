import MathLibrary.OpticalCoherence.TreePathMatrixGaugeAndSplit

open SimpleGraph
open scoped ComplexConjugate BigOperators Sym2

noncomputable section
namespace MathLibrary.OpticalCoherence

variable {V : Type*} {F G : SimpleGraph V}

/-- Equality of observed edge phases up to unit station factors. -/
def opticalGraphPhaseGauge (G : SimpleGraph V) (η η' : V → V → ℂ) : Prop :=
  ∃ d : V → ℂ, (∀ v, ‖d v‖ = 1) ∧ ∀ u v, G.Adj u v → η' u v = treeEdgeGauge d η u v

private theorem walkProduct_congr_on_edges (A B : V → V → ℂ)
    (h : ∀ u v, G.Adj u v → A u v = B u v) {u v : V} (p : G.Walk u v) :
    treeEdgeProduct A p = treeEdgeProduct B p := by
  induction p with
  | nil => rfl
  | @cons u v w huv p ih => simp only [treeEdgeProduct, h u v huv, ih]

private theorem walkProduct_norm_one (A : V → V → ℂ) (hA : ∀ u v, G.Adj u v → ‖A u v‖ = 1)
    {u v : V} (p : G.Walk u v) : ‖treeEdgeProduct A p‖ = 1 := by
  induction p with
  | nil => exact norm_one
  | @cons u v w huv p ih => simp only [treeEdgeProduct, norm_mul, hA u v huv, ih, mul_one]

private theorem walkProduct_copy (A : V → V → ℂ)
    {a b u v : V} (p : G.Walk a b) (ha : a = u) (hb : b = v) :
    treeEdgeProduct A (p.copy ha hb) = treeEdgeProduct A p := by
  subst u
  subst v
  rfl

private theorem walkProduct_concat (A : V → V → ℂ) {u v w : V} (p : G.Walk u v) (h : G.Adj v w) :
    treeEdgeProduct A (p.concat h) = treeEdgeProduct A p * A v w := by
  rw [Walk.concat, tree_edge_product_append]
  simp only [treeEdgeProduct, mul_one]

private theorem walkProduct_ofLE (hFG : F ≤ G)
    (A : V → V → ℂ) {u v : V} (p : F.Walk u v) :
    treeEdgeProduct A (p.map (Hom.ofLE hFG)) = treeEdgeProduct A p := by
  induction p with
  | nil => rfl
  | @cons u v w huv p ih =>
    change A u v * treeEdgeProduct A (p.map (Hom.ofLE hFG)) = A u v * treeEdgeProduct A p
    rw [ih]

private theorem walkProduct_mul_conj (A B : V → V → ℂ) {u v : V} (p : G.Walk u v) :
    treeEdgeProduct (fun x y => A x y * conj (B x y)) p =
      treeEdgeProduct A p * conj (treeEdgeProduct B p) := by
  induction p with
  | nil => simp [treeEdgeProduct]
  | @cons u v w huv p ih =>
    simp only [treeEdgeProduct, ih, map_mul]
    ring

private theorem walkProduct_one {u v : V} (p : G.Walk u v) :
    treeEdgeProduct (fun (_ _ : V) => (1 : ℂ)) p = 1 := by
  induction p with
  | nil => rfl
  | @cons u v w huv p ih => simp only [treeEdgeProduct, one_mul, ih]

private theorem treeEdgeGauge_reverse (A : V → V → ℂ) (d : V → ℂ)
    (hA : ∀ u v, G.Adj u v → A v u = conj (A u v)) {u v : V} (h : G.Adj u v) :
    treeEdgeGauge d A v u = conj (treeEdgeGauge d A u v) := by
  simp only [treeEdgeGauge, hA u v h, map_mul, starRingEnd_self_apply]
  ring

private theorem forest_unit_edge_gauge (hF : F.IsAcyclic) (A : V → V → ℂ)
    (hA : ∀ u v, F.Adj u v → ‖A u v‖ = 1)
    (hReverse : ∀ u v, F.Adj u v → A v u = conj (A u v)) :
    ∃ d : V → ℂ, (∀ v, ‖d v‖ = 1) ∧
      ∀ u v, F.Adj u v → A u v = conj (d u) * d v := by
  classical
  let root (v : V) := (F.connectedComponentMk v).out
  have hReach (v : V) : F.Reachable (root v) v :=
    ConnectedComponent.exact (F.connectedComponentMk v).out_eq
  let P (v : V) : F.Walk (root v) v := (hReach v).some.toPath
  have hP (v : V) : (P v).IsPath := (hReach v).some.toPath.isPath
  let d (v : V) : ℂ := treeEdgeProduct A (P v)
  have hd (v : V) : ‖d v‖ = 1 := walkProduct_norm_one A hA (P v)
  refine ⟨d, hd, ?_⟩
  intro u v h
  have hr : root v = root u := congrArg (fun c : F.ConnectedComponent => c.out) (ConnectedComponent.connectedComponentMk_eq_of_adj h.symm)
  let p : F.Walk (root u) u := P u
  let q : F.Walk (root u) v := (P v).copy hr rfl
  have hq : q.IsPath := (Walk.isPath_copy (P v) hr rfl).mpr (hP v)
  have hqd : treeEdgeProduct A q = d v := walkProduct_copy A (P v) hr rfl
  have hpd : treeEdgeProduct A p = d u := rfl
  by_cases hu : u ∈ q.support
  · have he := hF.path_concat (hP u) hq h hu
    have hstep : d v = d u * A u v := by
      rw [← hqd, he, walkProduct_concat, hpd]
    rw [hstep, ← mul_assoc, (tree_gauge_unit_products d hd u).2, one_mul]
  · have hv := hF.mem_support_of_ne_mem_support_of_adj_of_isPath (hP u) hq h hu
    have he : p = q.concat h.symm := hF.path_concat hq (hP u) h.symm hv
    have hstep : d u = d v * A v u := by
      rw [← hpd, he, walkProduct_concat, hqd]
    rw [hstep, hReverse u v h, map_mul, starRingEnd_self_apply, mul_right_comm,
      (tree_gauge_unit_products d hd v).2, one_mul]

/-- The fundamental closed walk of a chord goes along the observed edge and
returns by a path in the spanning forest. -/
def opticalFundamentalWalk (hFG : F ≤ G) (hReach : F.Reachable = G.Reachable)
    {u v : V} (h : G.Adj u v) : G.Walk u u := by
  classical
  have hvu : F.Reachable v u := by rw [hReach]; exact h.symm.reachable
  let p : F.Walk v u := hvu.some.toPath
  exact .cons h (p.map (Hom.ofLE hFG))

/-- Equality of the fundamental products tested on either orientation of each omitted edge. -/
def opticalFundamentalAgreement (hFG : F ≤ G) (hReach : F.Reachable = G.Reachable)
    (η η' : V → V → ℂ) : Prop :=
  ∀ u v (h : G.Adj u v), ¬F.Adj u v →
    treeEdgeProduct η (opticalFundamentalWalk hFG hReach h) =
      treeEdgeProduct η' (opticalFundamentalWalk hFG hReach h) ∨
    treeEdgeProduct η (opticalFundamentalWalk hFG hReach h.symm) =
      treeEdgeProduct η' (opticalFundamentalWalk hFG hReach h.symm)

theorem opticalGraphPhaseGauge_closed_products {η η' : V → V → ℂ}
    (h : opticalGraphPhaseGauge G η η') {u : V} (p : G.Walk u u) :
    treeEdgeProduct η p = treeEdgeProduct η' p := by
  obtain ⟨d, hd, hEdge⟩ := h
  symm
  rw [walkProduct_congr_on_edges η' (treeEdgeGauge d η) hEdge,
    tree_gauge_walk_product η d hd]
  calc
    _ = (conj (d u) * d u) * treeEdgeProduct η p := by ring
    _ = _ := by rw [(tree_gauge_unit_products d hd u).2, one_mul]

/-- Math Workspace anchor: h-55ba70e742c5ea82.
One orientation of each fundamental closed walk is sufficient to compare the observed phases. -/
theorem opticalGraphPhaseGauge_iff_fundamental {η η' : V → V → ℂ}
    (hη : ∀ u v, G.Adj u v → ‖η u v‖ = 1) (hη' : ∀ u v, G.Adj u v → ‖η' u v‖ = 1)
    (hrη : ∀ u v, G.Adj u v → η v u = conj (η u v))
    (hrη' : ∀ u v, G.Adj u v → η' v u = conj (η' u v))
    (hFG : F ≤ G) (hF : F.IsAcyclic) (hReach : F.Reachable = G.Reachable) :
    opticalGraphPhaseGauge G η η' ↔ opticalFundamentalAgreement hFG hReach η η' := by
  classical
  constructor
  · intro h u v huv _
    exact Or.inl (opticalGraphPhaseGauge_closed_products h (opticalFundamentalWalk hFG hReach huv))
  · intro h
    let δ (u v : V) := η' u v * conj (η u v)
    have hδ (u v : V) (huv : G.Adj u v) : ‖δ u v‖ = 1 := by
      simp only [δ, norm_mul, Complex.norm_conj, hη u v huv, hη' u v huv, mul_one]
    have hrδ (u v : V) (huv : G.Adj u v) : δ v u = conj (δ u v) := by
      simp only [δ, hrη u v huv, hrη' u v huv, map_mul, starRingEnd_self_apply]
    obtain ⟨d, hd, hTree⟩ := forest_unit_edge_gauge hF δ
      (fun u v huv => hδ u v (hFG huv)) (fun u v huv => hrδ u v (hFG huv))
    have hTail {a b : V} (p : F.Walk a b) : treeEdgeProduct δ p = conj (d a) * d b := by
      let U := fun (_ _ : V) => (1 : ℂ)
      rw [walkProduct_congr_on_edges δ (treeEdgeGauge d U)
        (fun u v huv => by simpa only [treeEdgeGauge, U, mul_one] using hTree u v huv),
        tree_gauge_walk_product U d hd, walkProduct_one, mul_one]
    have hChord {u v : V} (hEdge : G.Adj u v)
        (hProd : treeEdgeProduct η (opticalFundamentalWalk hFG hReach hEdge) =
          treeEdgeProduct η' (opticalFundamentalWalk hFG hReach hEdge)) :
        δ u v = conj (d u) * d v := by
      let C := opticalFundamentalWalk hFG hReach hEdge
      have hUnit : ‖treeEdgeProduct η C‖ = 1 := walkProduct_norm_one η hη C
      have hCycle : treeEdgeProduct δ C = 1 := by
        rw [walkProduct_mul_conj η' η, ← hProd]
        exact (tree_gauge_unit_products (fun _ : Unit => treeEdgeProduct η C) (fun _ => hUnit) ()).1
      have hvu : F.Reachable v u := by rw [hReach]; exact hEdge.symm.reachable
      let q : F.Walk v u := hvu.some.toPath
      have hq : treeEdgeProduct δ (q.map (Hom.ofLE hFG)) = conj (d v) * d u :=
        (walkProduct_ofLE hFG δ q).trans (hTail q)
      have hCycleEdge : δ u v * (conj (d v) * d u) = 1 := by
        calc
          _ = δ u v * treeEdgeProduct δ (q.map (Hom.ofLE hFG)) := congrArg (δ u v * ·) hq.symm
          _ = treeEdgeProduct δ C := rfl
          _ = _ := hCycle
      have hInv : (conj (d v) * d u) * (conj (d u) * d v) = 1 := by
        calc
          _ = (conj (d v) * d v) * (d u * conj (d u)) := by ring
          _ = _ := by rw [(tree_gauge_unit_products d hd v).2, (tree_gauge_unit_products d hd u).1, mul_one]
      calc
        _ = δ u v * ((conj (d v) * d u) * (conj (d u) * d v)) := by rw [hInv, mul_one]
        _ = _ := by rw [← mul_assoc, hCycleEdge, one_mul]
    refine ⟨d, hd, ?_⟩
    intro u v huv
    have hex : δ u v = conj (d u) * d v := by
      by_cases ht : F.Adj u v
      · exact hTree u v ht
      · rcases h u v huv ht with hForward | hBackward
        · exact hChord huv hForward
        · calc
            _ = conj (δ v u) := by rw [hrδ u v huv, starRingEnd_self_apply]
            _ = conj (conj (d v) * d u) := congrArg (fun z : ℂ => conj z) (hChord huv.symm hBackward)
            _ = _ := by rw [map_mul, starRingEnd_self_apply, mul_comm]
    have hUnit : conj (η u v) * η u v = 1 :=
      (tree_gauge_unit_products (fun _ : Unit => η u v) (fun _ => hη u v huv) ()).2
    calc
      η' u v = δ u v * η u v := by
        change η' u v = (η' u v * conj (η u v)) * η u v
        rw [mul_assoc, hUnit, mul_one]
      _ = treeEdgeGauge d η u v := by rw [hex, treeEdgeGauge]; ring

/-- Math Workspace anchor: h-55ba70e742c5ea82.
Agreement on every closed walk is equivalent to the existence of station phases. -/
theorem opticalGraphPhaseGauge_iff_all_closed {η η' : V → V → ℂ}
    (hη : ∀ u v, G.Adj u v → ‖η u v‖ = 1) (hη' : ∀ u v, G.Adj u v → ‖η' u v‖ = 1)
    (hrη : ∀ u v, G.Adj u v → η v u = conj (η u v))
    (hrη' : ∀ u v, G.Adj u v → η' v u = conj (η' u v)) :
    opticalGraphPhaseGauge G η η' ↔
      ∀ u (p : G.Walk u u), treeEdgeProduct η p = treeEdgeProduct η' p := by
  constructor
  · intro h u p
    exact opticalGraphPhaseGauge_closed_products h p
  · intro h
    obtain ⟨F, hFG, hF, hReach⟩ := G.exists_isAcyclic_reachable_eq_le
    apply (opticalGraphPhaseGauge_iff_fundamental hη hη' hrη hrη' hFG hF hReach).mpr
    intro u v huv _
    exact Or.inl (h u (opticalFundamentalWalk hFG hReach huv))

/-- Math Workspace anchor: h-55ba70e742c5ea82.
The fundamental test uses just one orientation for each undirected edge outside the forest. -/
theorem opticalFundamentalAgreement_iff_chords
    (hFG : F ≤ G) (hReach : F.Reachable = G.Reachable) (η η' : V → V → ℂ) :
    opticalFundamentalAgreement hFG hReach η η' ↔
      ∀ e ∈ G.edgeSet \ F.edgeSet, ∃ u v, ∃ h : G.Adj u v, e = s(u, v) ∧
        treeEdgeProduct η (opticalFundamentalWalk hFG hReach h) =
          treeEdgeProduct η' (opticalFundamentalWalk hFG hReach h) := by
  constructor
  · intro h e
    refine Sym2.inductionOn e ?_
    intro u v he
    have huv := (mem_edgeSet G).mp he.1
    have hnot : ¬F.Adj u v := fun hf => he.2 ((mem_edgeSet F).mpr hf)
    rcases h u v huv hnot with hForward | hBackward
    · exact ⟨u, v, huv, rfl, hForward⟩
    · exact ⟨v, u, huv.symm, Sym2.eq_swap, hBackward⟩
  · intro h u v huv hnot
    obtain ⟨a, b, hab, he, hAgree⟩ :=
      h s(u, v) ⟨(mem_edgeSet G).mpr huv, fun hf => hnot ((mem_edgeSet F).mp hf)⟩
    have hEnds : (u = a ∧ v = b) ∨ (u = b ∧ v = a) := by
      simpa only [Prod.swap_prod_mk, Prod.mk.injEq] using
        (Sym2.mk_eq_mk_iff (p := (u, v)) (q := (a, b))).mp he
    rcases hEnds with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl hAgree
    · exact Or.inr hAgree

private theorem forest_card_edges_add_components [Finite V] (hF : F.IsAcyclic) :
    Nat.card F.edgeSet + Nat.card F.ConnectedComponent = Nat.card V := by
  classical
  letI : Fintype V := Fintype.ofFinite V
  letI : Fintype F.edgeSet := Fintype.ofFinite F.edgeSet
  letI : Fintype F.ConnectedComponent := Fintype.ofFinite F.ConnectedComponent
  letI : (c : F.ConnectedComponent) → Fintype c := fun c => Fintype.ofFinite c
  letI : (c : F.ConnectedComponent) → Fintype c.toSimpleGraph.edgeSet :=
    fun c => Fintype.ofFinite c.toSimpleGraph.edgeSet
  let emb (c : F.ConnectedComponent) : Sym2 c ↪ Sym2 V := (Function.Embedding.subtype (· ∈ c.supp)).sym2Map
  let componentEdges (c : F.ConnectedComponent) : Finset (Sym2 V) :=
    c.toSimpleGraph.edgeFinset.map (emb c)
  have hMember (c : F.ConnectedComponent) {e : Sym2 V} (he : e ∈ componentEdges c)
      {v : V} (hv : v ∈ e) : v ∈ c.supp := by
    obtain ⟨w, _, hw⟩ := Finset.mem_map.mp he
    rw [← hw] at hv
    change v ∈ Sym2.map (fun z : c => (z : V)) w at hv
    obtain ⟨u, _, hu⟩ := Sym2.mem_map.mp hv
    exact hu ▸ u.property
  have hDisj : (↑(Finset.univ : Finset F.ConnectedComponent) : Set F.ConnectedComponent).PairwiseDisjoint componentEdges := by
    intro c _ d _ hcd
    apply Finset.disjoint_left.mpr
    intro e hc hd
    have ⟨v, hv⟩ : ∃ v : V, v ∈ e := Sym2.inductionOn e fun a b => ⟨a, Sym2.mem_mk_left a b⟩
    exact hcd (ConnectedComponent.eq_of_common_vertex (hMember c hc hv) (hMember d hd hv))
  have hUnion : (Finset.univ.biUnion componentEdges : Finset (Sym2 V)) = F.edgeFinset := by
    ext e
    constructor
    · intro he
      obtain ⟨c, _, hc⟩ := Finset.mem_biUnion.mp he
      obtain ⟨w, hw, heq⟩ := Finset.mem_map.mp hc
      rw [← heq]
      revert hw
      refine Sym2.inductionOn w ?_
      intro a b hab
      exact mem_edgeFinset.mpr ((mem_edgeSet F).mpr (c.toSimpleGraph_hom.map_rel
        ((mem_edgeSet c.toSimpleGraph).mp (mem_edgeFinset.mp hab))))
    · revert e
      intro e
      refine Sym2.inductionOn e ?_
      intro u v he
      have hUV := (mem_edgeSet F).mp (mem_edgeFinset.mp he)
      let c := F.connectedComponentMk u
      have hu : u ∈ c.supp := rfl
      have hv : v ∈ c.supp := c.mem_supp_of_adj_mem_supp hu hUV
      let a : c := ⟨u, hu⟩
      let b : c := ⟨v, hv⟩
      exact Finset.mem_biUnion.mpr ⟨c, Finset.mem_univ _, Finset.mem_map.mpr
        ⟨s(a, b), mem_edgeFinset.mpr ((mem_edgeSet c.toSimpleGraph).mpr hUV), rfl⟩⟩
  have hEdges : F.edgeFinset.card = ∑ c : F.ConnectedComponent, c.toSimpleGraph.edgeFinset.card := by
    rw [← hUnion, Finset.card_biUnion hDisj]
    simp only [componentEdges, Finset.card_map]
  have hVerts : Fintype.card V = ∑ c : F.ConnectedComponent, Fintype.card c := by
    let eq : (Σ c : F.ConnectedComponent, c) ≃ V := Equiv.sigmaFiberEquiv F.connectedComponentMk
    rw [← Fintype.card_congr eq, Fintype.card_sigma]
  calc
    _ = F.edgeFinset.card + Fintype.card F.ConnectedComponent := by
      simp only [SimpleGraph.edgeFinset, Set.toFinset_card, Nat.card_eq_fintype_card]
    _ = ∑ c : F.ConnectedComponent, (c.toSimpleGraph.edgeFinset.card + 1) := by
      rw [hEdges, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]
    _ = ∑ c : F.ConnectedComponent, Fintype.card c :=
      Finset.sum_congr rfl fun c _ => (hF.isTree_connectedComponent c).card_edgeFinset
    _ = Nat.card V := by rw [← hVerts, Nat.card_eq_fintype_card]

/-- Math Workspace anchor: h-55ba70e742c5ea82.
There are (m-n+c) undirected fundamental checks for (n) vertices, (m)
observed edges, and (c) connected components. -/
theorem opticalFundamentalWalk_count [Finite V]
    (hFG : F ≤ G) (hF : F.IsAcyclic) (hReach : F.Reachable = G.Reachable) :
    (Nat.card (G.edgeSet \ F.edgeSet : Set (Sym2 V)) : ℤ) =
      (Nat.card G.edgeSet : ℤ) - (Nat.card V : ℤ) + (Nat.card G.ConnectedComponent : ℤ) := by
  classical
  letI : Fintype G.edgeSet := Fintype.ofFinite G.edgeSet
  letI : Fintype F.edgeSet := Fintype.ofFinite F.edgeSet
  letI : Fintype (G.edgeSet \ F.edgeSet : Set (Sym2 V)) := Fintype.ofFinite _
  have hComp : Nat.card F.ConnectedComponent = Nat.card G.ConnectedComponent := by
    unfold SimpleGraph.ConnectedComponent
    rw [hReach]
  have hEdgeSplit : Nat.card (G.edgeSet \ F.edgeSet : Set (Sym2 V)) + Nat.card F.edgeSet = Nat.card G.edgeSet := by
    have hDiff : (G.edgeSet \ F.edgeSet : Set (Sym2 V)).toFinset = G.edgeFinset \ F.edgeFinset := by
      ext e
      simp only [Set.mem_toFinset, Set.mem_diff, Finset.mem_sdiff, mem_edgeFinset]
    calc
      _ = (G.edgeSet \ F.edgeSet : Set (Sym2 V)).toFinset.card + F.edgeFinset.card := by
        simp only [SimpleGraph.edgeFinset, Set.toFinset_card, Nat.card_eq_fintype_card]
      _ = G.edgeFinset.card := by rw [hDiff, Finset.card_sdiff_add_card_eq_card (edgeFinset_mono hFG)]
      _ = _ := by simp only [SimpleGraph.edgeFinset, Set.toFinset_card, Nat.card_eq_fintype_card]
  have hVertices := forest_card_edges_add_components hF
  omega

end MathLibrary.OpticalCoherence
