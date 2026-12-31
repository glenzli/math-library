import MathLibrary.NetworkFlow.TutteDeficiency
import Mathlib.Tactic.FinCases

set_option autoImplicit false
set_option warningAsError true

open Set SimpleGraph

namespace MathLibrary.NetworkFlow.TutteDeficiency

variable {V : Type*} {G H : SimpleGraph V}

private theorem oddCount_antitone [Finite V] (h : G ≤ H) (S : Set V) :
    oddCount H S ≤ oddCount G S :=
  SimpleGraph.ncard_oddComponents_mono _ (fun _ _ hab => h hab)

/-- Adding graph edges cannot increase the matching deficiency. -/
theorem deficiency_antitone [Fintype V] (h : G ≤ H) : deficiency H ≤ deficiency G := by
  obtain ⟨S, hS⟩ := deficiency_attained H
  have hmono := oddCount_antitone h S
  have hG := odd_count_le_deleted_add_deficiency G S
  omega

private def keepOldEdges (G : SimpleGraph V) (M : H.Subgraph) : G.Subgraph where
  verts := {v | ∃ w, M.Adj v w ∧ G.Adj v w}
  Adj := fun v w => M.Adj v w ∧ G.Adj v w
  adj_sub := fun h => h.2
  edge_vert := fun h => ⟨_, h⟩
  symm := by intro _ _ h; exact ⟨M.symm h.1, G.symm h.2⟩

private theorem keepOldEdges_matching {M : H.Subgraph} (hM : M.IsMatching) :
    (keepOldEdges G M).IsMatching := by
  rintro v ⟨w, hw, hwG⟩
  exact ⟨w, ⟨hw, hwG⟩, fun z hz => hM.eq_of_adj_left hz.1 hw⟩

private theorem unmatched_keepOldEdges_le [Finite V] {x y : V}
    {M : (G ⊔ SimpleGraph.edge x y).Subgraph} (hM : M.IsMatching) :
    unmatched (keepOldEdges G M) ≤ unmatched M + 2 := by
  have hsub : (keepOldEdges G M).vertsᶜ ⊆ M.vertsᶜ ∪ ({x, y} : Set V) := by
    intro v hv
    by_cases hm : v ∈ M.verts
    · right
      obtain ⟨w, hw, _⟩ := hM hm
      rcases M.adj_sub hw with hwG | hnew
      · exact (hv ⟨w, hw, hwG⟩).elim
      · rcases ((SimpleGraph.edge_adj (s := x) (t := y) v w).mp hnew).1 with ⟨hvx, _⟩ | ⟨hvy, _⟩
        · exact Or.inl hvx
        · exact Or.inr hvy
    · exact Or.inl hm
  have hpair : ({x, y} : Set V).ncard ≤ 2 := by
    by_cases h : x = y
    · simp [h]
    · simp [Set.ncard_pair h]
  exact ((Set.ncard_le_ncard hsub).trans (Set.ncard_union_le _ _)).trans (by
    unfold unmatched
    omega)

/-- Exercise 15.5, adding a single edge either preserves the maximum deficit or lowers it by two.

Math Workspace anchor: h-9ecf17514f84012c -/
theorem deficiency_add_edge [Fintype V] (G : SimpleGraph V) (x y : V) :
    deficiency (G ⊔ SimpleGraph.edge x y) = deficiency G ∨
      deficiency (G ⊔ SimpleGraph.edge x y) + 2 = deficiency G := by
  let H := G ⊔ SimpleGraph.edge x y
  have hmon : deficiency H ≤ deficiency G := deficiency_antitone le_sup_left
  obtain ⟨M, hm, _, hMU, _⟩ := tutte_berge (G := H)
  have hmG := keepOldEdges_matching (G := G) hm
  have hlo := deficiency_le_unmatched hmG
  have hup := unmatched_keepOldEdges_le hm
  obtain ⟨A, ha⟩ := deficiency_attained G
  obtain ⟨B, hb⟩ := deficiency_attained H
  have hparA := odd_deficit_parity G A
  have hparB := odd_deficit_parity H B
  change deficiency H = deficiency G ∨ deficiency H + 2 = deficiency G
  omega

/-- Exercise 15.5, the odd-component count for a fixed deletion set cannot drop by one. -/
theorem oddCount_add_edge_cannot_drop_one [Finite V] (G : SimpleGraph V) (S : Set V) (x y : V) :
    oddCount (G ⊔ SimpleGraph.edge x y) S + 1 ≠ oddCount G S := by
  have hG := odd_deficit_parity G S
  have hH := odd_deficit_parity (G ⊔ SimpleGraph.edge x y) S
  omega

section Star

/-- The even connected star from the answer, with center `none` and three leaves `some i`. -/
def threeLeafStar : SimpleGraph (Option (Fin 3)) where
  Adj v w := v.isNone ≠ w.isNone
  symm := by intro _ _ h; exact h.symm
  loopless := ⟨fun _ h => h rfl⟩

private def leafPartner : Option (Fin 3) → Option (Fin 3)
  | none => some 2
  | some i => if i = 0 then some 1 else if i = 1 then some 0 else none

private def leafPairing : SimpleGraph (Option (Fin 3)) where
  Adj v w := leafPartner v = w
  symm := by
    intro v w h
    have hv := (by decide : ∀ a, leafPartner (leafPartner a) = a) v
    exact (congrArg leafPartner h).symm.trans hv
  loopless := ⟨by decide⟩

private theorem augmented_star_perfect :
    ∃ M : (threeLeafStar ⊔ SimpleGraph.edge (some 0) (some 1)).Subgraph, M.IsPerfectMatching := by
  have hle : leafPairing ≤ threeLeafStar ⊔ SimpleGraph.edge (some 0) (some 1) := by
    intro v w h
    change leafPartner v = w at h
    subst w
    cases v with
    | none => exact Or.inl (by simp [threeLeafStar, leafPartner])
    | some i =>
      fin_cases i
      · right
        change (SimpleGraph.edge (some (0 : Fin 3)) (some 1)).Adj (some 0) (some 1)
        exact (SimpleGraph.edge_adj (s := some (0 : Fin 3)) (t := some 1) (some 0) (some 1)).mpr
          ⟨Or.inl ⟨rfl, rfl⟩, by decide⟩
      · right
        change (SimpleGraph.edge (some (0 : Fin 3)) (some 1)).Adj (some 1) (some 0)
        exact (SimpleGraph.edge_adj (s := some (0 : Fin 3)) (t := some 1) (some 1) (some 0)).mpr
          ⟨Or.inr ⟨rfl, rfl⟩, by decide⟩
      · left
        change false ≠ true
        decide
  refine ⟨SimpleGraph.toSubgraph leafPairing hle, SimpleGraph.Subgraph.isPerfectMatching_iff.mpr ?_⟩
  intro v
  refine ⟨leafPartner v, rfl, fun w hw => ?_⟩
  exact (show leafPartner v = w from hw).symm

private theorem threeLeafStar_matched_card_le_two {M : threeLeafStar.Subgraph} (hM : M.IsMatching) :
    M.verts.ncard ≤ 2 := by
  by_cases hcenter : none ∈ M.verts
  · obtain ⟨w, hw, _⟩ := hM hcenter
    have hsub : M.verts ⊆ ({none, w} : Set (Option (Fin 3))) := by
      intro v hv
      cases v with
      | none => exact Or.inl rfl
      | some i =>
        obtain ⟨p, hp, _⟩ := hM hv
        have hpcenter : p = none := by
          have h := M.adj_sub hp
          cases p <;> simp_all [threeLeafStar]
        subst p
        exact Or.inr (hM.eq_of_adj_right hp hw.symm)
    have hne : none ≠ w := (M.adj_sub hw).ne
    exact (Set.ncard_le_ncard hsub).trans_eq (Set.ncard_pair hne)
  · have he : M.verts = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro v hv
      obtain ⟨w, hw, _⟩ := hM hv
      have h := M.adj_sub hw
      cases v <;> cases w
      · exact hcenter hv
      · exact hcenter hv
      · exact hcenter (M.edge_vert hw.symm)
      · exact h rfl
    simp [he]

/-- The connected even-order three-leaf star has deficit two, which vanishes after joining two leaves.

Math Workspace anchor: h-210bef2e3b55bdad -/
theorem three_leaf_star_example : threeLeafStar.Connected ∧ Even (Nat.card (Option (Fin 3))) ∧
    deficiency threeLeafStar = 2 ∧ deficiency (threeLeafStar ⊔ SimpleGraph.edge (some 0) (some 1)) = 0 := by
  have hconnected : threeLeafStar.Connected := by
    refine ⟨fun a b => ?_⟩
    have h (v : Option (Fin 3)) : threeLeafStar.Reachable v none := by
      cases v
      · exact SimpleGraph.Reachable.rfl
      · exact (show threeLeafStar.Adj (some _) none by simp [threeLeafStar]).reachable
    exact (h a).trans (h b).symm
  obtain ⟨P, hp⟩ := augmented_star_perfect
  have hP : P.verts = Set.univ := Set.eq_univ_of_forall hp.2
  have hup := deficiency_le_unmatched hp.1
  have hzero : deficiency (threeLeafStar ⊔ SimpleGraph.edge (some 0) (some 1)) = 0 := by
    simp [unmatched, hP] at hup
    exact hup
  obtain ⟨M, hm, _, hMU, _⟩ := tutte_berge (G := threeLeafStar)
  have hc := threeLeafStar_matched_card_le_two hm
  have hpairs := Set.ncard_add_ncard_compl M.verts
  change M.verts.ncard + unmatched M = Nat.card (Option (Fin 3)) at hpairs
  have hcard : Nat.card (Option (Fin 3)) = 4 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_fin]
  have heven : Even (Nat.card (Option (Fin 3))) := by
    rw [hcard]
    exact ⟨2, rfl⟩
  have hchange := deficiency_add_edge threeLeafStar (some 0) (some 1)
  exact ⟨hconnected, heven, by omega, hzero⟩

end Star

end MathLibrary.NetworkFlow.TutteDeficiency
