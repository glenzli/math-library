import Mathlib.Combinatorics.SimpleGraph.Tutte

set_option autoImplicit false
set_option warningAsError true

open Set SimpleGraph

namespace MathLibrary.NetworkFlow.TutteDeficiency

variable {V D : Type*} (G : SimpleGraph V)

/-- The number of odd components in the induced graph left after deleting a vertex set. -/
noncomputable def oddCount (S : Set V) : ℕ := (G.induce Sᶜ).oddComponents.ncard

private theorem odd_component_count_eq_of_iso {A B : Type*} {H : SimpleGraph A} {K : SimpleGraph B}
    (e : H ≃g K) : H.oddComponents.ncard = K.oddComponents.ncard := by
  change Nat.card H.oddComponents = Nat.card K.oddComponents
  apply Nat.card_congr (e.connectedComponentEquiv.subtypeEquiv _)
  intro c
  have hc : c.supp.ncard = (e.connectedComponentEquiv c).supp.ncard := by
    simpa only [Nat.card_coe_set_eq] using Nat.card_congr (ConnectedComponent.isoEquivSupp e c)
  exact iff_of_eq (congrArg Odd hc)

private def deleteTopIso (S : Set V) : ((⊤ : G.Subgraph).deleteVerts S).coe ≃g G.induce Sᶜ where
  toFun a := ⟨a.val, a.property.2⟩
  invFun a := ⟨a.val, Set.mem_univ _, a.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := by
    intro a b
    change G.Adj a.val b.val ↔ ((⊤ : G.Subgraph).deleteVerts S).Adj a.val b.val
    simp

/-- Tutte's standard theorem stated for the induced complement of each deleted set.

Math Workspace anchor: h-2f92fd4df9155597 -/
theorem exists_perfect_matching_iff [Finite V] :
    (∃ M : G.Subgraph, M.IsPerfectMatching) ↔ ∀ S : Set V, oddCount G S ≤ S.ncard := by
  rw [SimpleGraph.tutte]
  simp only [SimpleGraph.IsTutteViolator, not_lt, oddCount]
  exact forall_congr' fun S => by rw [odd_component_count_eq_of_iso (deleteTopIso G S)]

/-- The signed odd-component deficit has the parity of the original vertex count.

Math Workspace anchor: h-1ae1b8bf5c872134 -/
theorem odd_deficit_parity [Finite V] (S : Set V) :
    ((oddCount G S : ℤ) - S.ncard) % 2 = (Nat.card V : ℤ) % 2 := by
  have ho : Odd (oddCount G S) ↔ Odd (Nat.card (Sᶜ : Set V)) := (G.induce Sᶜ).odd_ncard_oddComponents
  have hc := Set.ncard_add_ncard_compl S
  change Odd (oddCount G S) ↔ Odd Sᶜ.ncard at ho
  simp only [Nat.odd_iff] at ho
  omega

/-- Add a clique of new vertices, every one of which is adjacent to every original vertex. -/
def addUniversal (D : Type*) : SimpleGraph (V ⊕ D) where
  Adj
    | .inl x, .inl y => G.Adj x y
    | .inl _, .inr _ => True
    | .inr _, .inl _ => True
    | .inr x, .inr y => x ≠ y
  symm := by
    intro x y h
    cases x <;> cases y
    · exact G.symm h
    · trivial
    · trivial
    · exact Ne.symm h
  loopless := ⟨by
    intro x
    cases x
    · exact G.loopless.irrefl _
    · exact fun h => h rfl⟩

private def deleteUniversalIso (W : Set (V ⊕ D)) (hW : ∀ d, Sum.inr d ∈ W) :
    (addUniversal G D).induce Wᶜ ≃g G.induce (Sum.inl ⁻¹' W)ᶜ where
  toFun
    | ⟨.inl v, hv⟩ => ⟨v, hv⟩
    | ⟨.inr d, hd⟩ => (hd (hW d)).elim
  invFun := fun ⟨v, hv⟩ => ⟨.inl v, hv⟩
  left_inv := by
    rintro ⟨v | d, h⟩
    · rfl
    · exact (h (hW d)).elim
  right_inv := by rintro ⟨v, hv⟩; rfl
  map_rel_iff' := by
    rintro ⟨v | d, hv⟩ ⟨w | e, hw⟩
    · rfl
    · exact (hw (hW e)).elim
    · exact (hv (hW d)).elim
    · exact (hv (hW d)).elim

private theorem oddCount_all_new_deleted (W : Set (V ⊕ D)) (hW : ∀ d, Sum.inr d ∈ W) :
    oddCount (addUniversal G D) W = oddCount G (Sum.inl ⁻¹' W) :=
  odd_component_count_eq_of_iso (deleteUniversalIso G W hW)

private theorem deleted_count_all_new [Finite V] [Finite D] (W : Set (V ⊕ D))
    (hW : ∀ d, Sum.inr d ∈ W) : W.ncard = (Sum.inl ⁻¹' W).ncard + Nat.card D := by
  have hsplit : W = Sum.inl '' (Sum.inl ⁻¹' W) ∪ Sum.inr '' (Set.univ : Set D) := by
    ext x
    rcases x with v | d <;> simp [hW]
  have hdis : Disjoint (Sum.inl '' (Sum.inl ⁻¹' W)) (Sum.inr '' (Set.univ : Set D)) := by
    rw [Set.disjoint_left]
    rintro _ ⟨v, _, rfl⟩ ⟨d, _, h⟩
    exact Sum.inr_ne_inl h
  calc
    W.ncard = (Sum.inl '' (Sum.inl ⁻¹' W)).ncard + (Sum.inr '' (Set.univ : Set D)).ncard := by
      nth_rw 1 [hsplit]
      exact Set.ncard_union_eq hdis
    _ = _ := by rw [Set.ncard_image_of_injective _ Sum.inl_injective,
      Set.ncard_image_of_injective _ Sum.inr_injective, Set.ncard_univ]

private theorem preconnected_if_new_remaining (W : Set (V ⊕ D)) {d : D} (hd : Sum.inr d ∉ W) :
    ((addUniversal G D).induce Wᶜ).Preconnected := by
  let root : (Wᶜ : Set (V ⊕ D)) := ⟨.inr d, hd⟩
  have to_root (x : (Wᶜ : Set (V ⊕ D))) : ((addUniversal G D).induce Wᶜ).Reachable x root := by
    rcases x with ⟨v | e, hx⟩
    · exact SimpleGraph.Adj.reachable (G := (addUniversal G D).induce Wᶜ) trivial
    · by_cases he : e = d
      · subst e
        exact SimpleGraph.Reachable.rfl
      · exact SimpleGraph.Adj.reachable (G := (addUniversal G D).induce Wᶜ) he
  exact fun x y => (to_root x).trans (to_root y).symm

section Matching

variable {G}

/-- The real vertices left unmatched by a matching subgraph. -/
noncomputable def unmatched (M : G.Subgraph) : ℕ := M.vertsᶜ.ncard

private def extendedAdj (M : G.Subgraph) : (V ⊕ (M.vertsᶜ : Set V)) → (V ⊕ (M.vertsᶜ : Set V)) → Prop
  | .inl x, .inl y => M.Adj x y
  | .inl x, .inr y => x = y.val
  | .inr x, .inl y => y = x.val
  | .inr _, .inr _ => False

private def extendedMatching (M : G.Subgraph) : (addUniversal G (M.vertsᶜ : Set V)).Subgraph where
  verts := Set.univ
  Adj := extendedAdj M
  adj_sub := by
    intro x y h
    rcases x with x | x <;> rcases y with y | y
    · exact M.adj_sub h
    · trivial
    · trivial
    · exact h.elim
  edge_vert _ := Set.mem_univ _
  symm := by
    intro x y h
    rcases x with x | x <;> rcases y with y | y
    · exact M.symm h
    · exact h
    · exact h
    · exact h

private theorem extendedMatching_perfect {M : G.Subgraph} (hM : M.IsMatching) :
    (extendedMatching M).IsPerfectMatching := by
  rw [SimpleGraph.Subgraph.isPerfectMatching_iff]
  intro x
  rcases x with v | d
  · by_cases hv : v ∈ M.verts
    · obtain ⟨w, hw, hu⟩ := hM hv
      refine ⟨Sum.inl w, hw, fun y hy => ?_⟩
      rcases y with y | y
      · exact congrArg Sum.inl (hu y hy)
      · change v = y.val at hy
        exact (y.property (hy ▸ hv)).elim
    · refine ⟨Sum.inr ⟨v, hv⟩, rfl, fun y hy => ?_⟩
      rcases y with y | y
      · exact (hv (M.edge_vert hy)).elim
      · change v = y.val at hy
        exact congrArg Sum.inr (Subtype.ext hy.symm)
  · refine ⟨Sum.inl d.val, rfl, fun y hy => ?_⟩
    rcases y with y | y
    · exact congrArg Sum.inl hy
    · exact hy.elim

/-- Proposition 15.1, every matching leaves at least the signed odd-component deficit unmatched. -/
theorem odd_count_le_deleted_add_unmatched [Finite V] {M : G.Subgraph} (hM : M.IsMatching) (S : Set V) :
    oddCount G S ≤ S.ncard + unmatched M := by
  classical
  letI : Fintype V := Fintype.ofFinite V
  let W := Sum.inl '' S ∪ Sum.inr '' (Set.univ : Set (M.vertsᶜ : Set V))
  have hW (d : (M.vertsᶜ : Set V)) : Sum.inr d ∈ W := Or.inr ⟨d, trivial, rfl⟩
  have hpre : Sum.inl ⁻¹' W = S := by ext v; simp [W]
  have h := (exists_perfect_matching_iff (addUniversal G (M.vertsᶜ : Set V))).mp
    ⟨extendedMatching M, extendedMatching_perfect hM⟩ W
  rw [oddCount_all_new_deleted G W hW, deleted_count_all_new W hW, hpre] at h
  exact h

/-- Proposition 15.1 written with a signed deficit, including when the deficit is negative.

Math Workspace anchor: h-1ae1b8bf5c872134 -/
theorem odd_deficit_le_unmatched [Finite V] {M : G.Subgraph} (hM : M.IsMatching) (S : Set V) :
    (oddCount G S : ℤ) - S.ncard ≤ (unmatched M : ℤ) := by
  have h := odd_count_le_deleted_add_unmatched hM S
  omega

end Matching

section Maximum

variable [Fintype V]

/-- The greatest signed odd-component deficit is nonnegative, so it is natural-valued. -/
noncomputable def deficiency : ℕ :=
  (Finset.univ : Finset (Finset V)).sup (fun S => oddCount G S - S.card)

theorem odd_count_le_deleted_add_deficiency (S : Set V) : oddCount G S ≤ S.ncard + deficiency G := by
  classical
  have h : oddCount G (S.toFinset : Set V) - S.toFinset.card ≤ deficiency G :=
    Finset.le_sup (f := fun T : Finset V => oddCount G T - T.card) (Finset.mem_univ S.toFinset)
  rw [← Set.ncard_coe_finset S.toFinset, Set.coe_toFinset] at h
  omega

/-- There is a deleted set with signed deficit exactly equal to the maximum. -/
theorem deficiency_attained : ∃ S : Set V, (deficiency G : ℤ) = (oddCount G S : ℤ) - S.ncard := by
  classical
  by_cases hz : deficiency G = 0
  · have h := odd_count_le_deleted_add_deficiency G ∅
    simp [hz] at h
    exact ⟨∅, by simp [hz, h]⟩
  · obtain ⟨S, _, hs⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨∅, Finset.mem_univ _⟩
      (fun T : Finset V => oddCount G T - T.card)
    have he : deficiency G = oddCount G S - S.card := hs
    refine ⟨S, ?_⟩
    rw [Set.ncard_coe_finset]
    omega

private theorem completion_card_even : Nat.card (V ⊕ Fin (deficiency G)) % 2 = 0 := by
  obtain ⟨S, hS⟩ := deficiency_attained G
  have hp := odd_deficit_parity G S
  rw [Nat.card_sum, Nat.card_fin]
  omega

/-- Exactly `deficiency G` universal new vertices suffice to obtain a perfect matching.

Math Workspace anchor: h-5bfa78ada020e326 -/
theorem universal_completion_has_perfect_matching :
    ∃ M : (addUniversal G (Fin (deficiency G))).Subgraph, M.IsPerfectMatching := by
  apply (exists_perfect_matching_iff _).mpr
  intro W
  by_cases hW : ∀ d, Sum.inr d ∈ W
  · rw [oddCount_all_new_deleted G W hW, deleted_count_all_new W hW, Nat.card_fin]
    exact odd_count_le_deleted_add_deficiency G _
  · push Not at hW
    obtain ⟨d, hd⟩ := hW
    letI := (preconnected_if_new_remaining G W hd).subsingleton_connectedComponent
    have hle : oddCount (addUniversal G (Fin (deficiency G))) W ≤ 1 :=
      Set.ncard_le_one_of_subsingleton _
    by_cases he : W = ∅
    · have hp := odd_deficit_parity (addUniversal G (Fin (deficiency G))) W
      have hcard := completion_card_even G
      simp only [he, Set.ncard_empty, Nat.cast_zero, sub_zero] at hp hle ⊢
      omega
    · have hn := (Set.ncard_pos (s := W)).mpr (Set.nonempty_iff_ne_empty.mpr he)
      omega

end Maximum

section Restriction

variable {G}

private def restrictMatching (M : (addUniversal G D).Subgraph) : G.Subgraph where
  verts := {v | ∃ w : V, M.Adj (.inl v) (.inl w)}
  Adj := fun v w => M.Adj (.inl v) (.inl w)
  adj_sub := fun h => M.adj_sub h
  edge_vert := fun h => ⟨_, h⟩
  symm := by intro v w h; exact M.symm h

private theorem restrictMatching_isMatching {M : (addUniversal G D).Subgraph} (hM : M.IsMatching) :
    (restrictMatching M).IsMatching := by
  rintro v ⟨w, hw⟩
  refine ⟨w, hw, fun z hz => ?_⟩
  exact Sum.inl_injective (hM.eq_of_adj_left hz hw)

private theorem restrictMatching_unmatched_le [Finite V] [Finite D]
    {M : (addUniversal G D).Subgraph} (hM : M.IsPerfectMatching) :
    unmatched (restrictMatching M) ≤ Nat.card D := by
  have h (v : ((restrictMatching M).vertsᶜ : Set V)) : ∃ d : D, M.Adj (.inl v.val) (.inr d) := by
    obtain ⟨w, hw, _⟩ := SimpleGraph.Subgraph.isPerfectMatching_iff.mp hM (Sum.inl v.val)
    rcases w with w | d
    · exact (v.property ⟨w, hw⟩).elim
    · exact ⟨d, hw⟩
  choose f hf using h
  have hfInj : Function.Injective f := by
    intro x y he
    exact Subtype.ext (Sum.inl_injective (hM.1.eq_of_adj_right (hf x) (he.symm ▸ hf y)))
  exact Nat.card_le_card_of_injective f hfInj

/-- The number of edges in the actual matching subgraph. -/
noncomputable def matchingSize (M : G.Subgraph) : ℕ := M.coe.edgeSet.ncard

private theorem card_matched_eq_twice_size [Fintype V] {M : G.Subgraph} (hM : M.IsMatching) :
    M.verts.ncard = 2 * matchingSize M := by
  classical
  have hc : M.verts.toFinset.card = 2 * M.coe.edgeFinset.card := by
    rw [← M.coe.sum_degrees_eq_twice_card_edges]
    calc
      M.verts.toFinset.card = ∑ _ : M.verts, (1 : ℕ) := by simp
      _ = _ := by
        apply Finset.sum_congr rfl
        intro x _
        symm
        refine (@SimpleGraph.degree_eq_one_iff_existsUnique_adj _ M.coe x (M.coe.neighborSetFintype x)).mpr ?_
        obtain ⟨y, hy, huniq⟩ := hM x.property
        exact ⟨⟨y, M.edge_vert hy.symm⟩, hy, fun z hz => Subtype.ext (huniq z.val hz)⟩
  rw [← Set.ncard_coe_finset M.verts.toFinset, Set.coe_toFinset] at hc
  simpa only [SimpleGraph.edgeFinset_card, Fintype.card_eq_nat_card, Nat.card_coe_set_eq, matchingSize] using hc

theorem deficiency_le_unmatched [Fintype V] {M : G.Subgraph} (hM : M.IsMatching) :
    deficiency G ≤ unmatched M := by
  obtain ⟨S, hS⟩ := deficiency_attained G
  have h := odd_count_le_deleted_add_unmatched hM S
  omega

/-- Theorem 15.4, Tutte–Berge holds for an actual maximum matching and an attained odd deficit.

Math Workspace anchor: h-5bfa78ada020e326 -/
theorem tutte_berge [Fintype V] :
    ∃ M : G.Subgraph, M.IsMatching ∧
      (∀ N : G.Subgraph, N.IsMatching → matchingSize N ≤ matchingSize M) ∧
      unmatched M = deficiency G ∧ Nat.card V - 2 * matchingSize M = deficiency G := by
  obtain ⟨P, hP⟩ := universal_completion_has_perfect_matching G
  let M := restrictMatching P
  have hm : M.IsMatching := restrictMatching_isMatching hP.1
  have hlu : unmatched M ≤ deficiency G := (restrictMatching_unmatched_le hP).trans_eq (by simp)
  have hu := le_antisymm hlu (deficiency_le_unmatched hm)
  have hsum := Set.ncard_add_ncard_compl M.verts
  have hsize := card_matched_eq_twice_size hm
  change M.verts.ncard + unmatched M = Nat.card V at hsum
  refine ⟨M, hm, fun N hn => ?_, hu, by omega⟩
  have hncard := Set.ncard_add_ncard_compl N.verts
  change N.verts.ncard + unmatched N = Nat.card V at hncard
  have hnsize := card_matched_eq_twice_size hn
  have hnlow := deficiency_le_unmatched hn
  omega

/-- Equality with a deleted-set odd deficit certifies that the matching is maximum. -/
theorem maximum_of_odd_deficit_certificate [Fintype V] {M : G.Subgraph} (hM : M.IsMatching)
    {S : Set V} (hS : (unmatched M : ℤ) = (oddCount G S : ℤ) - S.ncard) :
    ∀ N : G.Subgraph, N.IsMatching → matchingSize N ≤ matchingSize M := by
  intro N hN
  have hbound := odd_count_le_deleted_add_unmatched hN S
  have hmcard := Set.ncard_add_ncard_compl M.verts
  have hncard := Set.ncard_add_ncard_compl N.verts
  change M.verts.ncard + unmatched M = Nat.card V at hmcard
  change N.verts.ncard + unmatched N = Nat.card V at hncard
  have hmsize := card_matched_eq_twice_size hM
  have hnsize := card_matched_eq_twice_size hN
  omega

end Restriction

end MathLibrary.NetworkFlow.TutteDeficiency
