import MathLibrary.NetworkFlow.GallaiEdmondsDecomposition

set_option autoImplicit false
set_option warningAsError true

open Set SimpleGraph

namespace MathLibrary.NetworkFlow.TutteDeficiency.CompleteBipartite

open GallaiEdmonds AlternatingAllocation

variable {L R : Type*}

abbrev leftSide (L R : Type*) : Set (L ⊕ R) := Set.range Sum.inl
abbrev rightSide (L R : Type*) : Set (L ⊕ R) := Set.range Sum.inr

private theorem bot_support_singleton (x : L) : ((⊥ : SimpleGraph L).connectedComponentMk x).supp = {x} := by
  ext y
  simp [reachable_bot]

private noncomputable def botComponentEquiv : L ≃ (⊥ : SimpleGraph L).ConnectedComponent :=
  Equiv.ofBijective _ ⟨fun _ _ h => reachable_bot.mp (ConnectedComponent.exact h),
    fun Q => Q.ind (fun x => ⟨x, rfl⟩)⟩

private theorem odd_bot [Finite L] : (⊥ : SimpleGraph L).oddComponents.ncard = Nat.card L := by
  have he : (⊥ : SimpleGraph L).oddComponents = Set.univ :=
    Set.eq_univ_of_forall (fun Q => Q.ind (fun x => by change Odd _; simp [bot_support_singleton]))
  rw [he, Set.ncard_univ]
  exact (Nat.card_congr botComponentEquiv).symm

private def deleteLeftIso : (completeBipartiteGraph L R).induce (leftSide L R)ᶜ ≃g (⊥ : SimpleGraph R) where
  toFun
    | ⟨.inl l, hl⟩ => (hl ⟨l, rfl⟩).elim
    | ⟨.inr r, _⟩ => r
  invFun r := ⟨.inr r, fun ⟨_, h⟩ => Sum.inl_ne_inr h⟩
  left_inv := by rintro ⟨l | r, h⟩; exact (h ⟨l, rfl⟩).elim; rfl
  right_inv _ := rfl
  map_rel_iff' := by
    rintro ⟨l | r, h⟩ ⟨u | v, h'⟩
    · exact (h ⟨l, rfl⟩).elim
    · exact (h ⟨l, rfl⟩).elim
    · exact (h' ⟨u, rfl⟩).elim
    · simp

private def deleteRightIso : (completeBipartiteGraph L R).induce (rightSide L R)ᶜ ≃g (⊥ : SimpleGraph L) where
  toFun
    | ⟨.inl l, _⟩ => l
    | ⟨.inr r, hr⟩ => (hr ⟨r, rfl⟩).elim
  invFun l := ⟨.inl l, fun ⟨_, h⟩ => Sum.inr_ne_inl h⟩
  left_inv := by rintro ⟨l | r, h⟩; rfl; exact (h ⟨r, rfl⟩).elim
  right_inv _ := rfl
  map_rel_iff' := by
    rintro ⟨l | r, h⟩ ⟨u | v, h'⟩
    · simp
    · exact (h' ⟨v, rfl⟩).elim
    · exact (h ⟨r, rfl⟩).elim
    · exact (h ⟨r, rfl⟩).elim

private theorem odd_card_iso {X Y : Type*} {G : SimpleGraph X} {H : SimpleGraph Y} (e : G ≃g H) :
    G.oddComponents.ncard = H.oddComponents.ncard :=
  Set.ncard_congr' (e.connectedComponentEquiv.subtypeEquiv fun Q =>
    iff_of_eq (congrArg Odd (Set.ncard_congr' (ConnectedComponent.isoEquivSupp e Q))))

theorem odd_after_left_deleted [Finite R] :
    oddCount (completeBipartiteGraph L R) (leftSide L R) = Nat.card R :=
  (odd_card_iso deleteLeftIso).trans odd_bot

theorem odd_after_right_deleted [Finite L] :
    oddCount (completeBipartiteGraph L R) (rightSide L R) = Nat.card L :=
  (odd_card_iso deleteRightIso).trans odd_bot

/-- Match every left vertex to its image under an embedding into the right side. -/
def matchingOfEmbedding (f : L ↪ R) : (completeBipartiteGraph L R).Subgraph where
  verts := {x | Sum.elim (fun _ => True) (· ∈ Set.range f) x}
  Adj
    | .inl l, .inr r | .inr r, .inl l => f l = r
    | .inl _, .inl _ | .inr _, .inr _ => False
  adj_sub := by intro x y h; cases x <;> cases y <;> simp_all
  edge_vert := by
    rintro (l | r) (u | v) h
    · exact h.elim
    · exact trivial
    · exact ⟨u, h⟩
    · exact h.elim
  symm := by intro x y h; cases x <;> cases y <;> exact h

theorem embedding_isMatching (f : L ↪ R) : (matchingOfEmbedding f).IsMatching := by
  rintro (l | r) h
  · refine ⟨Sum.inr (f l), rfl, ?_⟩
    rintro (u | v) hv
    · exact hv.elim
    · exact congrArg Sum.inr (show f l = v from hv).symm
  · obtain ⟨l, rfl⟩ := (show r ∈ Set.range f from h)
    refine ⟨Sum.inl l, rfl, ?_⟩
    rintro (u | v) hv
    · exact congrArg Sum.inl (f.injective hv)
    · exact hv.elim

private def unusedEmbeddingEquiv (f : L ↪ R) :
    ((matchingOfEmbedding f).vertsᶜ : Set (L ⊕ R)) ≃ ((Set.range f)ᶜ : Set R) where
  toFun
    | ⟨.inl _, h⟩ => (h trivial).elim
    | ⟨.inr r, h⟩ => ⟨r, h⟩
  invFun r := ⟨.inr r.val, r.property⟩
  left_inv := by rintro ⟨l | r, h⟩; exact (h trivial).elim; rfl
  right_inv _ := rfl

theorem unmatched_of_embedding [Finite L] [Finite R] (f : L ↪ R) :
    unmatched (matchingOfEmbedding f) = Nat.card R - Nat.card L := by
  have h := Nat.card_congr (unusedEmbeddingEquiv f)
  rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq] at h
  have hc := Set.ncard_add_ncard_compl (Set.range f)
  rw [Set.ncard_range_of_injective f.injective] at hc
  change unmatched (matchingOfEmbedding f) = _ at h
  omega

private def swapSides : completeBipartiteGraph L R ≃g completeBipartiteGraph R L :=
  ⟨Equiv.sumComm L R, by rintro (l | r) (u | v) <;> simp⟩

private theorem unmatched_map_iso {X Y : Type*} [Finite X] [Finite Y] {G : SimpleGraph X} {H : SimpleGraph Y}
    (e : G ≃g H) (M : G.Subgraph) : unmatched (M.map e.toHom) = unmatched M := by
  have hm := Set.ncard_add_ncard_compl M.verts
  have hmap := Set.ncard_add_ncard_compl (M.map e.toHom).verts
  rw [← Nat.card_congr e.toEquiv] at hmap
  have hv : (M.map e.toHom).verts.ncard = M.verts.ncard := Set.ncard_image_of_injective _ e.toEquiv.injective
  rw [hv] at hmap
  exact Nat.add_left_cancel (hmap.trans hm.symm)

/-- Exercise 15.2, the deficiency of a complete bipartite graph is the difference of the side sizes.

Math Workspace anchor: h-648744aaec0bb051 -/
theorem deficiency_complete_bipartite [Fintype L] [Fintype R] :
    deficiency (completeBipartiteGraph L R) = max (Nat.card R - Nat.card L) (Nat.card L - Nat.card R) := by
  classical
  have hL := odd_count_le_deleted_add_deficiency (completeBipartiteGraph L R) (leftSide L R)
  have hR := odd_count_le_deleted_add_deficiency (completeBipartiteGraph L R) (rightSide L R)
  rw [odd_after_left_deleted, Set.ncard_range_of_injective Sum.inl_injective] at hL
  rw [odd_after_right_deleted, Set.ncard_range_of_injective Sum.inr_injective] at hR
  by_cases h : Nat.card L ≤ Nat.card R
  · obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le (by simpa only [Fintype.card_eq_nat_card] using h)
    have hu := (deficiency_le_unmatched (embedding_isMatching (L := L) (R := R) f)).trans_eq (unmatched_of_embedding f)
    omega
  · obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
      (by simpa only [Fintype.card_eq_nat_card] using (le_of_not_ge h))
    let e : completeBipartiteGraph R L ≃g completeBipartiteGraph L R := swapSides
    have hu := deficiency_le_unmatched ((embedding_isMatching f).map e.toHom e.toEquiv.injective)
    rw [unmatched_map_iso, unmatched_of_embedding] at hu
    omega

theorem odd_deficits_of_sides [Finite L] [Finite R] :
    ((oddCount (completeBipartiteGraph L R) (leftSide L R) : ℤ) - (leftSide L R).ncard =
      (Nat.card R : ℤ) - Nat.card L) ∧
    ((oddCount (completeBipartiteGraph L R) (rightSide L R) : ℤ) - (rightSide L R).ncard =
      (Nat.card L : ℤ) - Nat.card R) := by
  constructor
  · rw [odd_after_left_deleted, Set.ncard_range_of_injective Sum.inl_injective]
  · rw [odd_after_right_deleted, Set.ncard_range_of_injective Sum.inr_injective]

private abbrev LeftMatched (M : (completeBipartiteGraph L R).Subgraph) := {l : L // Sum.inl l ∈ M.verts}
private abbrev RightMatched (M : (completeBipartiteGraph L R).Subgraph) := {r : R // Sum.inr r ∈ M.verts}

private theorem matched_sides_card_eq {M : (completeBipartiteGraph L R).Subgraph} (hM : M.IsMatching) :
    Nat.card (LeftMatched M) = Nat.card (RightMatched M) := by
  classical
  have hPartner (l : LeftMatched M) : ∃ r : RightMatched M, M.Adj (Sum.inl l.val) (Sum.inr r.val) := by
    obtain ⟨x, hx, _⟩ := hM l.property
    cases x with
    | inl u =>
      have hFalse := M.adj_sub hx
      simp [completeBipartiteGraph] at hFalse
    | inr r => exact ⟨⟨r, M.edge_vert hx.symm⟩, hx⟩
  choose f hf using hPartner
  refine Nat.card_congr (Equiv.ofBijective f ⟨?_, ?_⟩)
  · intro l t h
    exact Subtype.ext (Sum.inl_injective (hM.eq_of_adj_right (hf l) (h.symm ▸ hf t)))
  · intro r
    obtain ⟨x, hx, _⟩ := hM r.property
    cases x with
    | inl l =>
      let z : LeftMatched M := ⟨l, M.edge_vert hx.symm⟩
      exact ⟨z, Subtype.ext (Sum.inr_injective (hM.eq_of_adj_left (hf z) hx.symm))⟩
    | inr t =>
      have hFalse := M.adj_sub hx
      simp [completeBipartiteGraph] at hFalse

theorem smaller_side_always_matched [Fintype L] [Fintype R] (h : Nat.card L ≤ Nat.card R)
    (M : MaximumMatchings (completeBipartiteGraph L R)) (l : L) : Sum.inl l ∈ M.val.verts := by
  have hB := matched_sides_card_eq M.property.1
  have hSplit : Nat.card M.val.verts = Nat.card (LeftMatched M.val) + Nat.card (RightMatched M.val) := by
    rw [← Nat.card_sum]
    exact Nat.card_congr (Equiv.subtypeSum (p := (· ∈ M.val.verts)))
  have hsum := Set.ncard_add_ncard_compl M.val.verts
  rw [← Nat.card_coe_set_eq, Nat.card_sum, hSplit, ← hB] at hsum
  have hd : deficiency (completeBipartiteGraph L R) = Nat.card R - Nat.card L := by
    rw [deficiency_complete_bipartite]
    omega
  change Nat.card (LeftMatched M.val) + Nat.card (LeftMatched M.val) + unmatched M.val = Nat.card L + Nat.card R at hsum
  have hu := M.property.2.trans hd
  have hc : Nat.card (LeftMatched M.val) = Nat.card L := by omega
  have hAll : ({u : L | Sum.inl u ∈ M.val.verts} : Set L) = Set.univ := by
    apply Set.eq_of_subset_of_ncard_le (Set.subset_univ _)
    rw [Set.ncard_univ, ← Nat.card_coe_set_eq]
    exact hc.ge
  have hl : l ∈ ({u : L | Sum.inl u ∈ M.val.verts} : Set L) := by rw [hAll]; exact Set.mem_univ _
  exact hl

theorem larger_side_can_be_exposed [Fintype L] [Fintype R] (h : Nat.card L < Nat.card R) (r : R) :
    Sum.inr r ∈ D (completeBipartiteGraph L R) := by
  classical
  let T : Set R := {r}ᶜ
  letI : Fintype T := Fintype.ofFinite _
  have hT : Nat.card T + 1 = Nat.card R := by
    have he := Set.ncard_add_ncard_compl ({r} : Set R)
    rw [Set.ncard_singleton] at he
    rw [Nat.card_coe_set_eq]
    exact (Nat.add_comm _ _).trans he
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
    (by simp only [Fintype.card_eq_nat_card]; omega : Fintype.card L ≤ Fintype.card T)
  let g := f.trans (Function.Embedding.subtype (· ∈ T))
  have hd : deficiency (completeBipartiteGraph L R) = Nat.card R - Nat.card L := by
    rw [deficiency_complete_bipartite]
    omega
  refine ⟨⟨matchingOfEmbedding g, embedding_isMatching g, (unmatched_of_embedding g).trans hd.symm⟩, ?_⟩
  rintro ⟨l, hl⟩
  exact (f l).property hl

theorem maximum_with_specified_right_vertices [Fintype L] [Fintype R] (T : Set R) (hT : T.ncard = Nat.card L) :
    ∃ M : MaximumMatchings (completeBipartiteGraph L R), ∀ r : R, Sum.inr r ∈ M.val.verts ↔ r ∈ T := by
  classical
  letI : Fintype T := Fintype.ofFinite _
  have hc : Fintype.card L = Fintype.card T := by rw [Fintype.card_eq_nat_card, Fintype.card_eq_nat_card, Nat.card_coe_set_eq, hT]
  obtain ⟨e⟩ := Fintype.card_eq.mp hc
  let f := e.toEmbedding.trans (Function.Embedding.subtype (· ∈ T))
  have hLe : Nat.card L ≤ Nat.card R := hT.symm.trans_le (Set.ncard_le_card T)
  have hd : deficiency (completeBipartiteGraph L R) = Nat.card R - Nat.card L := by
    rw [deficiency_complete_bipartite]
    omega
  refine ⟨⟨matchingOfEmbedding f, embedding_isMatching f, (unmatched_of_embedding f).trans hd.symm⟩, ?_⟩
  intro r
  change r ∈ Set.range f ↔ r ∈ T
  constructor
  · rintro ⟨l, rfl⟩
    exact (e l).property
  · intro hr
    obtain ⟨l, hl⟩ := e.surjective ⟨r, hr⟩
    exact ⟨l, congrArg Subtype.val hl⟩

/-- Exercise 18.2, the larger side is exposed and the smaller side is its attachment set.

Math Workspace anchor: h-f31e1292a42a09be -/
theorem unbalanced_canonical_sets [Fintype L] [Fintype R] (h : Nat.card L < Nat.card R) :
    D (completeBipartiteGraph L R) = rightSide L R ∧
    A (completeBipartiteGraph L R) = leftSide L R ∧ C (completeBipartiteGraph L R) = ∅ := by
  let G := completeBipartiteGraph L R
  have hD : D G = rightSide L R := by
    ext x
    rcases x with l | r
    · constructor
      · rintro ⟨M, hM⟩
        exact (hM (smaller_side_always_matched h.le M l)).elim
      · rintro ⟨r, hr⟩
        exact (Sum.inr_ne_inl hr).elim
    · exact ⟨fun _ => ⟨r, rfl⟩, fun _ => larger_side_can_be_exposed h r⟩
  have hA : A G = leftSide L R := by
    have hR : Nonempty R := (Nat.card_pos_iff.mp (show 0 < Nat.card R by omega)).1
    obtain ⟨r₀⟩ := hR
    ext x
    rcases x with l | r
    · refine ⟨fun _ => ⟨l, rfl⟩, fun _ => ?_⟩
      refine ⟨?_, Sum.inr r₀, hD.symm ▸ ⟨r₀, rfl⟩, by simp [G]⟩
      rw [hD]
      rintro ⟨r, hr⟩
      exact Sum.inr_ne_inl hr
    · constructor
      · intro hx
        exact (hx.1 (hD.symm ▸ ⟨r, rfl⟩)).elim
      · rintro ⟨l, hl⟩
        exact (Sum.inl_ne_inr hl).elim
  have hC : C G = ∅ := by
    rw [C, hD, hA]
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro (l | r) hl
    · exact hl (Or.inr ⟨l, rfl⟩)
    · exact hl (Or.inl ⟨r, rfl⟩)
  exact ⟨hD, hA, hC⟩

private theorem exposed_graph_bot [Fintype L] [Fintype R] (h : Nat.card L < Nat.card R) :
    (completeBipartiteGraph L R).induce (D (completeBipartiteGraph L R)) = ⊥ := by
  let G := completeBipartiteGraph L R
  have hD := (unbalanced_canonical_sets h).1
  apply bot_unique
  intro x y hxy
  have hx : x.val ∈ rightSide L R := by rw [← hD]; exact x.property
  have hy : y.val ∈ rightSide L R := by rw [← hD]; exact y.property
  obtain ⟨r, hr⟩ := hx
  obtain ⟨s, hs⟩ := hy
  change G.Adj x.val y.val at hxy
  rw [← hr, ← hs] at hxy
  simp [G, completeBipartiteGraph] at hxy

theorem unbalanced_component_count [Fintype L] [Fintype R] (h : Nat.card L < Nat.card R) :
    Nat.card (ExposedComponents (completeBipartiteGraph L R)) = Nat.card R ∧
      ∀ Q : ExposedComponents (completeBipartiteGraph L R), Q.supp.ncard = 1 := by
  let G := completeBipartiteGraph L R
  have hD : Nat.card (D G) = Nat.card R := by
    rw [Nat.card_coe_set_eq, (unbalanced_canonical_sets h).1, Set.ncard_range_of_injective Sum.inr_injective]
  have hBot := exposed_graph_bot h
  constructor
  · unfold ExposedComponents
    rw [hBot]
    exact (Nat.card_congr botComponentEquiv).symm.trans hD
  · unfold ExposedComponents
    rw [hBot]
    intro Q
    exact Q.ind (fun x => by simp [bot_support_singleton])

theorem unbalanced_hall_surplus [Fintype L] [Fintype R] (h : Nat.card L < Nat.card R)
    (U : Set (A (completeBipartiteGraph L R) : Set (L ⊕ R))) (hU : U.Nonempty) :
    (neighbors (CanonicalAdjacency (completeBipartiteGraph L R)) U).ncard = Nat.card R ∧
      (neighbors (CanonicalAdjacency (completeBipartiteGraph L R)) U).ncard - U.ncard ≥ Nat.card R - Nat.card L := by
  let G := completeBipartiteGraph L R
  obtain ⟨hD, hA, _⟩ := unbalanced_canonical_sets h
  obtain ⟨a, ha⟩ := hU
  have hAll : neighbors (CanonicalAdjacency G) U = Set.univ := by
    apply Set.eq_univ_of_forall
    intro P
    obtain ⟨v, hv⟩ := P.nonempty_supp
    have hLeft : a.val ∈ leftSide L R := by rw [← hA]; exact a.property
    have hRight : v.val ∈ rightSide L R := by rw [← hD]; exact v.property
    obtain ⟨l, hl⟩ := hLeft
    obtain ⟨r, hr⟩ := hRight
    refine ⟨a, ha, ⟨⟨v, hv⟩, ?_⟩⟩
    change G.Adj a.val v.val
    rw [← hl, ← hr]
    simp [G]
  have hCount : (neighbors (CanonicalAdjacency G) U).ncard = Nat.card R := by
    rw [hAll, Set.ncard_univ, (unbalanced_component_count h).1]
  have hLe : U.ncard ≤ Nat.card L := (Set.ncard_le_card U).trans_eq (by
    rw [Nat.card_coe_set_eq, hA, Set.ncard_range_of_injective Sum.inl_injective])
  exact ⟨hCount, by rw [hCount]; omega⟩

theorem unbalanced_maximum_size [Fintype L] [Fintype R] (h : Nat.card L < Nat.card R) :
    ∃ M : (completeBipartiteGraph L R).Subgraph, M.IsMatching ∧ matchingSize M = Nat.card L ∧
      ∀ N : (completeBipartiteGraph L R).Subgraph, N.IsMatching → matchingSize N ≤ matchingSize M := by
  obtain ⟨M, hM, hMax, _, hu⟩ := tutte_berge (G := completeBipartiteGraph L R)
  rw [Nat.card_sum, deficiency_complete_bipartite] at hu
  exact ⟨M, hM, by omega, hMax⟩

theorem balanced_canonical_sets [Fintype L] [Fintype R] (h : Nat.card L = Nat.card R) :
    D (completeBipartiteGraph L R) = ∅ ∧ A (completeBipartiteGraph L R) = ∅ ∧
      C (completeBipartiteGraph L R) = Set.univ := by
  obtain ⟨M, hM, _, hu, _⟩ := tutte_berge (G := completeBipartiteGraph L R)
  rw [deficiency_complete_bipartite, h, Nat.sub_self, max_self] at hu
  have he : M.vertsᶜ = ∅ := (Set.ncard_eq_zero (Set.toFinite _)).mp hu
  have hv : M.verts = Set.univ := by
    simpa only [compl_compl, Set.compl_empty] using congrArg (fun T : Set (L ⊕ R) => Tᶜ) he
  exact partition_of_perfect ⟨hM, fun x => hv.symm ▸ Set.mem_univ x⟩

theorem balanced_maximum_is_perfect [Fintype L] [Fintype R] (h : Nat.card L = Nat.card R)
    (M : MaximumMatchings (completeBipartiteGraph L R)) : M.val.IsPerfectMatching := by
  refine ⟨M.property.1, ?_⟩
  intro v
  by_contra hv
  have he : v ∈ D (completeBipartiteGraph L R) := ⟨M, hv⟩
  rw [(balanced_canonical_sets h).1] at he
  exact he.elim

end MathLibrary.NetworkFlow.TutteDeficiency.CompleteBipartite
