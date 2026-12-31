import MathLibrary.NetworkFlow.FactorCriticalDeficiency
import Mathlib.Combinatorics.SimpleGraph.Sum

set_option autoImplicit false
set_option warningAsError true

open Set SimpleGraph

namespace MathLibrary.NetworkFlow.TutteDeficiency

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

def leftSubgraph (M : (G ⊕g H).Subgraph) : G.Subgraph where
  verts := Sum.inl ⁻¹' M.verts
  Adj x y := M.Adj (.inl x) (.inl y)
  adj_sub h := M.adj_sub h
  edge_vert h := M.edge_vert h
  symm _ _ h := M.symm h

def rightSubgraph (M : (G ⊕g H).Subgraph) : H.Subgraph where
  verts := Sum.inr ⁻¹' M.verts
  Adj x y := M.Adj (.inr x) (.inr y)
  adj_sub h := M.adj_sub h
  edge_vert h := M.edge_vert h
  symm _ _ h := M.symm h

def sumSubgraphs (M : G.Subgraph) (N : H.Subgraph) : (G ⊕g H).Subgraph where
  verts v := v.elim (· ∈ M.verts) (· ∈ N.verts)
  Adj
    | .inl x, .inl y => M.Adj x y
    | .inr x, .inr y => N.Adj x y
    | _, _ => False
  adj_sub := by
    rintro (x | x) (y | y) h
    · exact M.adj_sub h
    · exact h.elim
    · exact h.elim
    · exact N.adj_sub h
  edge_vert := by
    rintro (x | x) (y | y) h
    · exact M.edge_vert h
    · exact h.elim
    · exact h.elim
    · exact N.edge_vert h
  symm := by
    rintro (x | x) (y | y) h
    · exact M.symm h
    · exact h
    · exact h
    · exact N.symm h

theorem sumSubgraphs_projections (M : (G ⊕g H).Subgraph) :
    sumSubgraphs (leftSubgraph M) (rightSubgraph M) = M := by
  apply SimpleGraph.Subgraph.ext
  · ext x
    cases x <;> rfl
  · funext x y
    cases x <;> cases y
    · rfl
    · exact propext ⟨False.elim, fun h => by simpa using M.adj_sub h⟩
    · exact propext ⟨False.elim, fun h => by simpa using M.adj_sub h⟩
    · rfl

theorem left_isMatching {M : (G ⊕g H).Subgraph} (hm : M.IsMatching) : (leftSubgraph M).IsMatching := by
  intro x hx
  obtain ⟨w, hw, huniq⟩ := hm (v := Sum.inl x) hx
  rcases w with w | w
  · exact ⟨w, hw, fun y hy => Sum.inl_injective (huniq (.inl y) hy)⟩
  · have h : False := by simpa using M.adj_sub hw
    exact h.elim

theorem right_isMatching {M : (G ⊕g H).Subgraph} (hm : M.IsMatching) : (rightSubgraph M).IsMatching := by
  intro x hx
  obtain ⟨w, hw, huniq⟩ := hm (v := Sum.inr x) hx
  rcases w with w | w
  · have h : False := by simpa using M.adj_sub hw
    exact h.elim
  · exact ⟨w, hw, fun y hy => Sum.inr_injective (huniq (.inr y) hy)⟩

theorem sumSubgraphs_isMatching {M : G.Subgraph} {N : H.Subgraph} (hm : M.IsMatching) (hn : N.IsMatching) :
    (sumSubgraphs M N).IsMatching := by
  rintro (x | x) hx
  · obtain ⟨y, hy, huniq⟩ := hm (v := x) hx
    refine ⟨Sum.inl y, hy, fun z hz => ?_⟩
    rcases z with z | z
    · exact congrArg Sum.inl (huniq z hz)
    · exact hz.elim
  · obtain ⟨y, hy, huniq⟩ := hn (v := x) hx
    refine ⟨Sum.inr y, hy, fun z hz => ?_⟩
    rcases z with z | z
    · exact hz.elim
    · exact congrArg Sum.inr (huniq z hz)

private def sumUnmatchedEquiv (M : G.Subgraph) (N : H.Subgraph) :
    ((sumSubgraphs M N).vertsᶜ : Set (V ⊕ W)) ≃ (M.vertsᶜ : Set V) ⊕ (N.vertsᶜ : Set W) where
  toFun
    | ⟨.inl x, hx⟩ => .inl ⟨x, hx⟩
    | ⟨.inr y, hy⟩ => .inr ⟨y, hy⟩
  invFun
    | .inl x => ⟨.inl x.val, x.property⟩
    | .inr y => ⟨.inr y.val, y.property⟩
  left_inv := by rintro ⟨x | x, hx⟩ <;> rfl
  right_inv := by rintro (x | x) <;> rfl

theorem unmatched_sumSubgraphs [Finite V] [Finite W] (M : G.Subgraph) (N : H.Subgraph) :
    unmatched (sumSubgraphs M N) = unmatched M + unmatched N := by
  have he := Nat.card_congr (sumUnmatchedEquiv M N)
  rw [Nat.card_sum] at he
  simpa only [Nat.card_coe_set_eq, unmatched] using he

theorem unmatched_projections [Finite V] [Finite W] (M : (G ⊕g H).Subgraph) :
    unmatched M = unmatched (leftSubgraph M) + unmatched (rightSubgraph M) := by
  have h := unmatched_sumSubgraphs (leftSubgraph M) (rightSubgraph M)
  rwa [sumSubgraphs_projections] at h

/-- With no crossing edges, the deficiency of a union is the sum of its component deficiencies. -/
theorem deficiency_sum [Fintype V] [Fintype W] : deficiency (G ⊕g H) = deficiency G + deficiency H := by
  obtain ⟨M, hm, _, hmu, _⟩ := tutte_berge (G := G)
  obtain ⟨N, hn, _, hnu, _⟩ := tutte_berge (G := H)
  obtain ⟨P, hp, _, hpu, _⟩ := tutte_berge (G := G ⊕g H)
  have h₁ := deficiency_le_unmatched (sumSubgraphs_isMatching hm hn)
  rw [unmatched_sumSubgraphs, hmu, hnu] at h₁
  have h₂ := unmatched_projections P
  rw [hpu] at h₂
  have h₃ := deficiency_le_unmatched (left_isMatching hp)
  have h₄ := deficiency_le_unmatched (right_isMatching hp)
  omega

abbrev MaximumMatchings {V : Type*} [Fintype V] (G : SimpleGraph V) :=
  {M : G.Subgraph // M.IsMatching ∧ unmatched M = deficiency G}

/-- Maximum matchings of a disjoint sum biject with pairs of maximum matchings. -/
noncomputable def maximumMatchingsSumEquiv [Fintype V] [Fintype W] :
    MaximumMatchings (G ⊕g H) ≃ MaximumMatchings G × MaximumMatchings H where
  toFun M := by
    have hl := left_isMatching M.property.1
    have hr := right_isMatching M.property.1
    have hL := deficiency_le_unmatched hl
    have hR := deficiency_le_unmatched hr
    have h := unmatched_projections M.val
    have heq := M.property.2
    have hadd : deficiency (G ⊕g H) = deficiency G + deficiency H := deficiency_sum
    exact ⟨⟨leftSubgraph M.val, hl, by omega⟩, ⟨rightSubgraph M.val, hr, by omega⟩⟩
  invFun p := ⟨sumSubgraphs p.1.val p.2.val, sumSubgraphs_isMatching p.1.property.1 p.2.property.1,
    by rw [unmatched_sumSubgraphs, p.1.property.2, p.2.property.2, deficiency_sum]⟩
  left_inv M := Subtype.ext (sumSubgraphs_projections M.val)
  right_inv p := Prod.ext (Subtype.ext rfl) (Subtype.ext rfl)

theorem maximum_matching_count_sum [Fintype V] [Fintype W] :
    Nat.card (MaximumMatchings (G ⊕g H)) = Nat.card (MaximumMatchings G) * Nat.card (MaximumMatchings H) := by
  rw [Nat.card_congr maximumMatchingsSumEquiv, Nat.card_prod]

private def componentOfVertex (G : SimpleGraph V) (H : SimpleGraph W) :
    V ⊕ W → G.ConnectedComponent ⊕ H.ConnectedComponent :=
  Sum.map G.connectedComponentMk H.connectedComponentMk

private theorem componentOfVertex_eq_of_adj {x y : V ⊕ W} (h : (G ⊕g H).Adj x y) :
    componentOfVertex G H x = componentOfVertex G H y := by
  rcases x with x | x <;> rcases y with y | y
  · exact congrArg Sum.inl (ConnectedComponent.sound (show G.Adj x y by simpa using h).reachable)
  · simp at h
  · simp at h
  · exact congrArg Sum.inr (ConnectedComponent.sound (show H.Adj x y by simpa using h).reachable)

private def componentSumEquiv (G : SimpleGraph V) (H : SimpleGraph W) :
    (G ⊕g H).ConnectedComponent ≃ G.ConnectedComponent ⊕ H.ConnectedComponent where
  toFun := Quot.lift (componentOfVertex G H) fun _ _ h => by
    rcases h with ⟨p⟩
    induction p with
    | nil => rfl
    | cons ha _ ih => exact (componentOfVertex_eq_of_adj ha).trans ih
  invFun := Sum.elim (ConnectedComponent.map (SimpleGraph.Embedding.sumInl.toHom))
    (ConnectedComponent.map (SimpleGraph.Embedding.sumInr.toHom))
  left_inv c := ConnectedComponent.ind (fun x => by cases x <;> rfl) c
  right_inv := by
    rintro (c | c)
    · exact ConnectedComponent.ind (fun _ => rfl) c
    · exact ConnectedComponent.ind (fun _ => rfl) c

private theorem support_componentSumEquiv_left (C : G.ConnectedComponent) :
    ((componentSumEquiv G H).symm (Sum.inl C)).supp = Sum.inl '' C.supp := by
  let e := componentSumEquiv G H
  ext x
  change (G ⊕g H).connectedComponentMk x = e.symm (Sum.inl C) ↔ _
  rw [← e.injective.eq_iff, e.apply_symm_apply]
  rcases x with x | x
  · change (Sum.inl (G.connectedComponentMk x) : G.ConnectedComponent ⊕ H.ConnectedComponent) = .inl C ↔ _
    simp [ConnectedComponent.mem_supp_iff]
  · change (Sum.inr (H.connectedComponentMk x) : G.ConnectedComponent ⊕ H.ConnectedComponent) = .inl C ↔ _
    simp

private theorem support_componentSumEquiv_right (C : H.ConnectedComponent) :
    ((componentSumEquiv G H).symm (Sum.inr C)).supp = Sum.inr '' C.supp := by
  let e := componentSumEquiv G H
  ext x
  change (G ⊕g H).connectedComponentMk x = e.symm (Sum.inr C) ↔ _
  rw [← e.injective.eq_iff, e.apply_symm_apply]
  rcases x with x | x
  · change (Sum.inl (G.connectedComponentMk x) : G.ConnectedComponent ⊕ H.ConnectedComponent) = .inr C ↔ _
    simp
  · change (Sum.inr (H.connectedComponentMk x) : G.ConnectedComponent ⊕ H.ConnectedComponent) = .inr C ↔ _
    simp [ConnectedComponent.mem_supp_iff]

/-- Taking a disjoint sum adds the two numbers of odd connected components. -/
theorem ncard_oddComponents_graph_sum [Finite V] [Finite W] :
    (G ⊕g H).oddComponents.ncard = G.oddComponents.ncard + H.oddComponents.ncard := by
  let e := componentSumEquiv G H
  let p := Sum.elim (fun C : G.ConnectedComponent => Odd C.supp.ncard)
    (fun C : H.ConnectedComponent => Odd C.supp.ncard)
  have hp (C : (G ⊕g H).ConnectedComponent) : Odd C.supp.ncard ↔ p (e C) := by
    have he : C = e.symm (e C) := (e.symm_apply_apply C).symm
    conv_lhs => rw [he]
    cases hc : e C with
    | inl c =>
      rw [support_componentSumEquiv_left, Set.ncard_image_of_injective _ Sum.inl_injective]
      rfl
    | inr c =>
      rw [support_componentSumEquiv_right, Set.ncard_image_of_injective _ Sum.inr_injective]
      rfl
  let equiv : (G ⊕g H).oddComponents ≃ G.oddComponents ⊕ H.oddComponents :=
    (e.subtypeEquiv hp).trans (Equiv.subtypeSum (p := p))
  have h := Nat.card_congr equiv
  rw [Nat.card_sum] at h
  simpa only [Nat.card_coe_set_eq] using h

private def inducedSumIso (S : Set (V ⊕ W)) :
    (G ⊕g H).induce Sᶜ ≃g G.induce (Sum.inl ⁻¹' S)ᶜ ⊕g H.induce (Sum.inr ⁻¹' S)ᶜ where
  toFun
    | ⟨.inl x, hx⟩ => .inl ⟨x, hx⟩
    | ⟨.inr y, hy⟩ => .inr ⟨y, hy⟩
  invFun
    | .inl x => ⟨.inl x.val, x.property⟩
    | .inr y => ⟨.inr y.val, y.property⟩
  left_inv := by rintro ⟨x | x, hx⟩ <;> rfl
  right_inv := by rintro (x | x) <;> rfl
  map_rel_iff' := by rintro ⟨x | x, hx⟩ ⟨y | y, hy⟩ <;> simp

/-- Odd-component counts split by sides when vertices are deleted from a disjoint sum. -/
theorem oddCount_sum [Finite V] [Finite W] (S : Set (V ⊕ W)) :
    oddCount (G ⊕g H) S = oddCount G (Sum.inl ⁻¹' S) + oddCount H (Sum.inr ⁻¹' S) := by
  let e := inducedSumIso (G := G) (H := H) S
  have hp (C : ((G ⊕g H).induce Sᶜ).ConnectedComponent) :
      Odd C.supp.ncard ↔ Odd (e.connectedComponentEquiv C).supp.ncard :=
    iff_of_eq (congrArg Odd (Set.ncard_congr' (ConnectedComponent.isoEquivSupp e C)))
  exact (Set.ncard_congr' (e.connectedComponentEquiv.subtypeEquiv hp)).trans ncard_oddComponents_graph_sum

private theorem deficiency_zero_of_perfect [Fintype W] (h : ∃ M : H.Subgraph, M.IsPerfectMatching) :
    deficiency H = 0 := by
  obtain ⟨M, hm⟩ := h
  have hverts : M.verts = Set.univ := Set.eq_univ_of_forall hm.2
  have hle := deficiency_le_unmatched hm.1
  simpa [unmatched, hverts] using hle

/-- A perfectly matchable disjoint summand preserves maximum deficiency and every old witness.

Math Workspace anchor: h-6ede0c566e07e8eb -/
theorem deficiency_and_barrier_of_perfect_summand [Fintype V] [Fintype W]
    (hH : ∃ M : H.Subgraph, M.IsPerfectMatching) {S : Set V} (hS : IsDeficiencySet G S) :
    deficiency (G ⊕g H) = deficiency G ∧ IsDeficiencySet (G ⊕g H) (Sum.inl '' S) := by
  have hzero := deficiency_zero_of_perfect hH
  have hdef : deficiency (G ⊕g H) = deficiency G := by rw [deficiency_sum, hzero, add_zero]
  have hodd := (exists_perfect_matching_iff H).mp hH ∅
  simp at hodd
  have hl : Sum.inl ⁻¹' (Sum.inl '' S : Set (V ⊕ W)) = S := by ext v; simp
  have hr : Sum.inr ⁻¹' (Sum.inl '' S : Set (V ⊕ W)) = ∅ := by ext w; simp
  refine ⟨hdef, ?_⟩
  unfold IsDeficiencySet
  rw [oddCount_sum, hl, hr, hodd, add_zero, Set.ncard_image_of_injective _ Sum.inl_injective, hdef]
  exact hS

private abbrev singleEdge : SimpleGraph Bool := ⊤

private theorem singleEdge_has_perfect_matching : ∃ M : singleEdge.Subgraph, M.IsPerfectMatching := by
  refine ⟨⊤, SimpleGraph.Subgraph.isPerfectMatching_iff.mpr ?_⟩
  intro b
  refine ⟨!b, ?_, fun c hc => ?_⟩
  · cases b <;> simp
  · cases b <;> cases c <;> simp_all

private theorem singleEdge_one_deleted : oddCount singleEdge {false} = 1 := by
  letI : Unique (({false} : Set Bool)ᶜ : Set Bool) := {
    default := ⟨true, by simp⟩
    uniq := by
      rintro ⟨b, hb⟩
      apply Subtype.ext
      cases b
      · exact (hb rfl).elim
      · rfl }
  let K := singleEdge.induce ({false} : Set Bool)ᶜ
  have hodd : K.oddComponents = Set.univ := by
    ext c
    simp only [SimpleGraph.oddComponents, Set.mem_setOf_eq, Set.mem_univ, iff_true]
    have hs : c.supp = Set.univ := Set.eq_univ_of_forall fun _ => Subsingleton.elim _ _
    simp [hs]
  change K.oddComponents.ncard = 1
  simp [hodd]

/-- Exercise 17.4, adjoining a single perfectly matchable edge makes every old witness extendible.

Math Workspace anchor: h-9f2830694bfe1399 -/
theorem single_edge_strictly_extends_deficiency_set [Fintype V] {S : Set V} (hS : IsDeficiencySet G S) :
    ∃ T : Set (V ⊕ Bool), Sum.inl '' S ⊂ T ∧ IsDeficiencySet (G ⊕g singleEdge) T := by
  let T : Set (V ⊕ Bool) := Sum.inl '' S ∪ {Sum.inr false}
  have hleft : Sum.inl ⁻¹' T = S := by ext v; simp [T]
  have hright : Sum.inr ⁻¹' T = {false} := by ext v; simp [T]
  have hdis : Disjoint (Sum.inl '' S : Set (V ⊕ Bool)) {Sum.inr false} := by
    rw [Set.disjoint_left]
    rintro _ ⟨v, _, rfl⟩ h
    simp at h
  have hc : T.ncard = S.ncard + 1 := by
    change (Sum.inl '' S ∪ {Sum.inr false}).ncard = S.ncard + 1
    rw [Set.ncard_union_eq hdis, Set.ncard_image_of_injective _ Sum.inl_injective, Set.ncard_singleton]
  have hdef : deficiency (G ⊕g singleEdge) = deficiency G := by
    rw [deficiency_sum, deficiency_zero_of_perfect singleEdge_has_perfect_matching, add_zero]
  refine ⟨T, lt_of_le_of_ne (fun _ h => Or.inl h) ?_, ?_⟩
  · intro he
    have hm : Sum.inr false ∈ T := Or.inr rfl
    rw [← he] at hm
    simp at hm
  · unfold IsDeficiencySet at hS ⊢
    rw [oddCount_sum, hleft, hright, singleEdge_one_deleted, hc, hdef]
    omega

end MathLibrary.NetworkFlow.TutteDeficiency
