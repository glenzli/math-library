import MathLibrary.NetworkFlow.TutteDeficiency

set_option autoImplicit false
set_option warningAsError true

open Set SimpleGraph

namespace MathLibrary.NetworkFlow.TutteDeficiency

variable {V : Type*} {G : SimpleGraph V}

private def componentEquivOfSameReachability {W : Type*} {H K : SimpleGraph W}
    (h : ∀ x y, H.Reachable x y ↔ K.Reachable x y) : H.ConnectedComponent ≃ K.ConnectedComponent where
  toFun := Quot.map id fun x y hxy => (h x y).mp hxy
  invFun := Quot.map id fun x y hxy => (h x y).mpr hxy
  left_inv c := ConnectedComponent.ind (fun _ => rfl) c
  right_inv c := ConnectedComponent.ind (fun _ => rfl) c

private theorem odd_component_count_eq_of_same_reachability {W : Type*} {H K : SimpleGraph W}
    (h : ∀ x y, H.Reachable x y ↔ K.Reachable x y) : H.oddComponents.ncard = K.oddComponents.ncard := by
  let e := componentEquivOfSameReachability h
  apply Set.ncard_congr' (e.subtypeEquiv _)
  intro c
  have hs : (e c).supp = c.supp := by
    ext v
    change K.connectedComponentMk v = e c ↔ H.connectedComponentMk v = c
    change e (H.connectedComponentMk v) = e c ↔ H.connectedComponentMk v = c
    exact e.injective.eq_iff
  change Odd c.supp.ncard ↔ Odd (e c).supp.ncard
  rw [hs]

private theorem reachability_preserved {W : Type*} {H K : SimpleGraph W} (hle : H ≤ K)
    (h : ∀ x y, K.Adj x y → H.Reachable x y) (x y : W) : H.Reachable x y ↔ K.Reachable x y := by
  refine ⟨SimpleGraph.Reachable.mono hle, ?_⟩
  rintro ⟨p⟩
  induction p with
  | nil => exact SimpleGraph.Reachable.rfl
  | cons he _ ih => exact (h _ _ he).trans ih

private theorem oddCount_eq_after_redundant_induced_edge (S : Set V) (x y : V)
    (hnew : ∀ a b : (Sᶜ : Set V), (SimpleGraph.edge x y).Adj a.val b.val → (G.induce Sᶜ).Reachable a b) :
    oddCount (G ⊔ SimpleGraph.edge x y) S = oddCount G S := by
  unfold oddCount
  symm
  apply odd_component_count_eq_of_same_reachability
  apply reachability_preserved
  · intro a b hab
    exact Or.inl hab
  · intro a b hab
    change G.Adj a.val b.val ∨ (SimpleGraph.edge x y).Adj a.val b.val at hab
    exact hab.elim (fun hadj => (show (G.induce Sᶜ).Adj a b from hadj).reachable) (hnew a b)

/-- A matching-free graph on a finite carrier extends to an edge-maximal matching-free graph. -/
theorem exists_edge_maximal_without_perfect [Finite V] (hG : G.IsMatchingFree) :
    ∃ H : SimpleGraph V, G ≤ H ∧ H.IsMatchingFree ∧
      ∀ x y, x ≠ y → ¬ H.Adj x y → ∃ M : (H ⊔ SimpleGraph.edge x y).Subgraph, M.IsPerfectMatching := by
  obtain ⟨H, hGH, hfree, hmax⟩ := SimpleGraph.exists_maximal_isMatchingFree hG
  refine ⟨H, hGH, hfree, fun x y hne hxy => hmax _ (left_lt_sup.mpr ?_)⟩
  simpa [SimpleGraph.edge_le_iff, hne] using hxy

/-- Lemma 15.2, deleting all universal vertices from an edge-maximal counterexample leaves cliques.

Math Workspace anchor: h-b2aa9db4dcf5c988 -/
theorem components_without_universal_are_cliques [Finite V] (hG : G.IsMatchingFree)
    (hmax : ∀ x y, x ≠ y → ¬ G.Adj x y → ∃ M : (G ⊔ SimpleGraph.edge x y).Subgraph, M.IsPerfectMatching) :
    ∀ C : (G.induce G.universalVertsᶜ).ConnectedComponent, (G.induce G.universalVertsᶜ).IsClique C.supp := by
  have hnot : ¬ ∀ S : Set V, oddCount G S ≤ S.ncard := by
    intro h
    obtain ⟨M, hM⟩ := (exists_perfect_matching_iff G).mpr h
    exact hG M hM
  obtain ⟨S, hS⟩ := not_forall.mp hnot
  have hnosplit (x y : V) (hne : x ≠ y)
      (heq : oddCount (G ⊔ SimpleGraph.edge x y) S = oddCount G S) : G.Adj x y := by
    by_contra hadj
    have hu := (exists_perfect_matching_iff _).mp (hmax x y hne hadj) S
    rw [heq] at hu
    exact hS hu
  have hsubset : S ⊆ G.universalVerts := by
    intro x hx y hne
    apply (hnosplit x y hne ?_).symm
    apply oddCount_eq_after_redundant_induced_edge
    intro a b hab
    rcases ((SimpleGraph.edge_adj (s := x) (t := y) a.val b.val).mp hab).1 with ⟨ha, _⟩ | ⟨_, hb⟩
    · exact (a.property (ha.symm ▸ hx)).elim
    · exact (b.property (hb.symm ▸ hx)).elim
  intro C x hx y hy hne
  let inclusion : G.induce G.universalVertsᶜ →g G.induce Sᶜ := {
    toFun a := ⟨a.val, fun ha => a.property (hsubset ha)⟩
    map_rel' := fun h => h }
  have hreach := (ConnectedComponent.exact (hx.trans hy.symm)).map inclusion
  have hxy : x.val ≠ y.val := fun he => hne (Subtype.ext he)
  apply hnosplit x.val y.val hxy
  apply oddCount_eq_after_redundant_induced_edge
  intro a b hab
  rcases ((SimpleGraph.edge_adj (s := x.val) (t := y.val) a.val b.val).mp hab).1 with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · have ea : a = inclusion x := Subtype.ext ha
    have eb : b = inclusion y := Subtype.ext hb
    simpa only [ea, eb] using hreach
  · have ea : a = inclusion y := Subtype.ext ha
    have eb : b = inclusion x := Subtype.ext hb
    simpa only [ea, eb] using hreach.symm

end MathLibrary.NetworkFlow.TutteDeficiency
