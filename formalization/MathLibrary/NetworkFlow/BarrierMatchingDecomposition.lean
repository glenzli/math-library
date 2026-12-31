import MathLibrary.NetworkFlow.DisjointSumDeficiency
import MathLibrary.NetworkFlow.MatchingDeficitEquality
import MathLibrary.NetworkFlow.MaximalDeficiencySets
import Mathlib.Data.Fintype.BigOperators

set_option autoImplicit false
set_option warningAsError true

open Set SimpleGraph

namespace MathLibrary.NetworkFlow.TutteDeficiency.BarrierMatching

variable {V : Type*} {G : SimpleGraph V} {S : Set V}

abbrev Components (G : SimpleGraph V) (S : Set V) := (G.induce Sᶜ).ConnectedComponent

abbrev Allocation (G : SimpleGraph V) (S : Set V) :=
  {f : S ↪ Components G S // ∀ s : S, ∃ v : (f s).supp, G.Adj s.val v.val.val}

abbrev Mark (f : Allocation G S) (C : Components G S) :=
  {v : C.supp // ∀ s : S, f.val s = C → G.Adj s.val v.val.val}

abbrev AdjacentMark (s : S) (C : Components G S) := {v : C.supp // G.Adj s.val v.val.val}

abbrev Unassigned (f : Allocation G S) := ((Set.range f.val)ᶜ : Set (Components G S))

abbrev Remaining {C : Components G S} (v : C.supp) := (({v} : Set C.supp)ᶜ : Set C.supp)

abbrev RemainingGraph {C : Components G S} (v : C.supp) :=
  ((G.induce Sᶜ).induce C.supp).induce ({v} : Set C.supp)ᶜ

abbrev PerfectCompletions {C : Components G S} (v : C.supp) :=
  {M : (RemainingGraph v).Subgraph // M.IsPerfectMatching}

/-- One marked vertex and one perfect matching after deleting it, independently in every component. -/
structure Completion (f : Allocation G S) where
  mark : ∀ C, Mark f C
  matching : ∀ C, PerfectCompletions (mark C).val

private theorem odd_component [Fintype V] (hS : IsMaximalDeficiencySet G S) (C : Components G S) :
    Odd C.supp.ncard := by
  simpa only [Nat.card_coe_set_eq] using (maximal_deficiency_components_factor_critical hS C).1

private theorem exists_allocation_of_maximum [Fintype V] (hS : IsMaximalDeficiencySet G S)
    (M : MaximumMatchings G) : ∃ f : Allocation G S,
      ∀ s : S, ∃ v : (f.val s).supp, M.val.Adj s.val v.val.val := by
  have hp := (maximum_iff_component_pattern M.property.1 hS.1).mp M.property.2
  obtain ⟨f, hf⟩ := odd_component_assignment M.property.1 hp
  exact ⟨⟨⟨fun s => (f s).val, fun s t h => f.injective (Subtype.ext h)⟩,
    fun s => (hf s).imp (fun _ h => M.val.adj_sub h)⟩, hf⟩

theorem allocation_exists [Fintype V] (hS : IsMaximalDeficiencySet G S) : Nonempty (Allocation G S) := by
  obtain ⟨M, hM, _, hopt, _⟩ := tutte_berge (G := G)
  obtain ⟨f, _⟩ := exists_allocation_of_maximum hS ⟨M, hM, hopt⟩
  exact ⟨f⟩

theorem completion_exists [Fintype V] (hS : IsMaximalDeficiencySet G S) (f : Allocation G S) :
    Nonempty (Completion f) := by
  classical
  have hMark (C : Components G S) : Nonempty (Mark f C) := by
    by_cases h : ∃ s : S, f.val s = C
    · obtain ⟨s, rfl⟩ := h
      obtain ⟨v, hv⟩ := f.property s
      refine ⟨⟨v, fun t ht => ?_⟩⟩
      exact f.val.injective ht ▸ hv
    · obtain ⟨v, hv⟩ := C.nonempty_supp
      exact ⟨⟨⟨v, hv⟩, fun s hs => (h ⟨s, hs⟩).elim⟩⟩
  let mark := fun C => Classical.choice (hMark C)
  have hPerfect (C : Components G S) : Nonempty (PerfectCompletions (mark C).val) := by
    obtain ⟨M, hM⟩ := (maximal_deficiency_components_factor_critical hS C).2 (mark C).val
    exact ⟨⟨M, hM⟩⟩
  exact ⟨⟨mark, fun C => Classical.choice (hPerfect C)⟩⟩

private def liftRemaining {C : Components G S} (v : C.supp) : RemainingGraph v →g G where
  toFun x := x.val.val.val
  map_rel' h := h

private theorem liftRemaining_injective {C : Components G S} (v : C.supp) :
    Function.Injective (liftRemaining v) := fun _ _ h => Subtype.ext (Subtype.ext (Subtype.ext h))

private theorem component_eq {C D : Components G S} {v : C.supp} {w : D.supp}
    (h : v.val.val = w.val.val) : C = D :=
  v.property.symm.trans ((congrArg (G.induce Sᶜ).connectedComponentMk (Subtype.ext h)).trans w.property)

private def insidePiece {f : Allocation G S} (a : Completion f) (C : Components G S) : G.Subgraph :=
  (a.matching C).val.map (liftRemaining (a.mark C).val)

private def crossingPiece {f : Allocation G S} (a : Completion f) (s : S) : G.Subgraph :=
  G.subgraphOfAdj ((a.mark (f.val s)).property s rfl)

private def assemble {f : Allocation G S} (a : Completion f) : G.Subgraph :=
  (⨆ C, insidePiece a C) ⊔ (⨆ s, crossingPiece a s)

private theorem insidePiece_matching {f : Allocation G S} (a : Completion f) (C : Components G S) :
    (insidePiece a C).IsMatching :=
  (a.matching C).property.1.map _ (liftRemaining_injective _)

private theorem crossingPiece_matching {f : Allocation G S} (a : Completion f) (s : S) :
    (crossingPiece a s).IsMatching := Subgraph.IsMatching.subgraphOfAdj _

private theorem insidePiece_disjoint {f : Allocation G S} (a : Completion f) :
    Pairwise fun C D => Disjoint (insidePiece a C).support (insidePiece a D).support := by
  intro C D hNe
  rw [(insidePiece_matching a C).support_eq_verts, (insidePiece_matching a D).support_eq_verts, Set.disjoint_left]
  rintro _ ⟨x, _, hx⟩ ⟨y, _, hy⟩
  exact hNe (component_eq (v := x.val) (w := y.val) (hx.trans hy.symm))

private theorem crossingPiece_disjoint {f : Allocation G S} (a : Completion f) :
    Pairwise fun s t => Disjoint (crossingPiece a s).support (crossingPiece a t).support := by
  intro s t hNe
  rw [(crossingPiece_matching a s).support_eq_verts, (crossingPiece_matching a t).support_eq_verts, Set.disjoint_left]
  rintro _ (hs | hs) (ht | ht)
  · exact hNe (Subtype.ext (hs.symm.trans ht))
  · exact (a.mark (f.val t)).val.val.property ((ht.symm.trans hs) ▸ s.property)
  · exact (a.mark (f.val s)).val.val.property ((hs.symm.trans ht) ▸ t.property)
  · exact hNe (f.val.injective (component_eq (v := (a.mark (f.val s)).val) (w := (a.mark (f.val t)).val)
      (hs.symm.trans ht)))

private theorem inside_crossing_disjoint {f : Allocation G S} (a : Completion f)
    (C : Components G S) (s : S) : Disjoint (insidePiece a C).verts (crossingPiece a s).verts := by
  rw [Set.disjoint_left]
  rintro _ ⟨x, _, hx⟩ (hs | hs)
  · have he : s.val = x.val.val.val := hs.symm.trans hx.symm
    exact x.val.val.property (he ▸ s.property)
  · have hC := component_eq (v := x.val) (w := (a.mark (f.val s)).val) (hx.trans hs)
    subst C
    exact x.property (Subtype.ext (Subtype.ext (hx.trans hs)))

private theorem assemble_isMatching {f : Allocation G S} (a : Completion f) : (assemble a).IsMatching := by
  have hI := Subgraph.IsMatching.iSup (insidePiece_matching a) (insidePiece_disjoint a)
  have hX := Subgraph.IsMatching.iSup (crossingPiece_matching a) (crossingPiece_disjoint a)
  apply hI.sup hX
  rw [hI.support_eq_verts, hX.support_eq_verts, Subgraph.verts_iSup, Subgraph.verts_iSup, Set.disjoint_left]
  intro v hv hw
  obtain ⟨C, hC⟩ := Set.mem_iUnion.mp hv
  obtain ⟨s, hs⟩ := Set.mem_iUnion.mp hw
  exact Set.disjoint_left.mp (inside_crossing_disjoint a C s) hC hs

private theorem cross_edge {f : Allocation G S} (a : Completion f) (s : S) :
    (assemble a).Adj s.val (a.mark (f.val s)).val.val.val :=
  Subgraph.sup_adj.mpr (Or.inr (Subgraph.iSup_adj.mpr ⟨s, rfl⟩))

private theorem crossing_adj_of_outside {f : Allocation G S} (a : Completion f) (s : S)
    {u v : V} (hu : u ∉ S) (hv : v ∉ S) : ¬ (crossingPiece a s).Adj u v := by
  intro h
  change s(s.val, (a.mark (f.val s)).val.val.val) = s(u, v) at h
  have he := Sym2.eq_iff.mp h.symm
  rcases he with ⟨h, _⟩ | ⟨_, h⟩
  · exact hu (h.symm ▸ s.property)
  · exact hv (h.symm ▸ s.property)

private theorem local_adj_iff {f : Allocation G S} (a : Completion f) (C : Components G S)
    (x y : Remaining (a.mark C).val) :
    (assemble a).Adj x.val.val.val y.val.val.val ↔ (a.matching C).val.Adj x y := by
  change ((⨆ D, insidePiece a D) ⊔ (⨆ s, crossingPiece a s)).Adj _ _ ↔ _
  rw [Subgraph.sup_adj, Subgraph.iSup_adj, Subgraph.iSup_adj]
  constructor
  · rintro (⟨D, u, v, huv, hu, hv⟩ | ⟨s, hs⟩)
    · have hDC := component_eq (v := u.val) (w := x.val) hu
      subst D
      have hux : u = x := liftRemaining_injective _ hu
      have hvy : v = y := liftRemaining_injective _ hv
      exact hvy ▸ hux ▸ huv
    · exact (crossing_adj_of_outside a s x.val.val.property y.val.val.property hs).elim
  · intro h
    exact Or.inl ⟨C, x, y, h, rfl, rfl⟩

private theorem marked_exceptional {f : Allocation G S} (a : Completion f) (C : Components G S) :
    (a.mark C).val.val ∈ exceptionalVertices (assemble a) S := by
  rintro ⟨w, h⟩
  change ((⨆ D, insidePiece a D) ⊔ (⨆ s, crossingPiece a s)).Adj _ _ at h
  rw [Subgraph.sup_adj, Subgraph.iSup_adj, Subgraph.iSup_adj] at h
  rcases h with ⟨D, u, _, _, hu, _⟩ | ⟨s, hs⟩
  · have hDC := component_eq (v := u.val) (w := (a.mark C).val) hu
    subst D
    exact u.property (Subtype.ext (Subtype.ext hu))
  · exact crossing_adj_of_outside a s (a.mark C).val.val.property w.property hs

private theorem exceptional_eq_mark {f : Allocation G S} (a : Completion f) (C : Components G S)
    {v : (Sᶜ : Set V)} (hv : v ∈ C.supp) (he : v ∈ exceptionalVertices (assemble a) S) :
    v = (a.mark C).val.val := by
  classical
  by_contra hne
  let x : Remaining (a.mark C).val := ⟨⟨v, hv⟩, fun h => hne (congrArg Subtype.val h)⟩
  obtain ⟨y, hy, _⟩ := SimpleGraph.Subgraph.isPerfectMatching_iff.mp (a.matching C).property x
  exact he ⟨y.val.val, (local_adj_iff a C x y).mpr hy⟩

private theorem assemble_pattern [Fintype V] (hS : IsMaximalDeficiencySet G S)
    {f : Allocation G S} (a : Completion f) : HasDeficitEqualityPattern (assemble a) S := by
  refine ⟨fun s => ⟨(a.mark (f.val s)).val.val, cross_edge a s⟩, ?_, ?_⟩
  · intro C _
    exact ⟨(a.mark C).val.val, ⟨(a.mark C).val.property, marked_exceptional a C⟩,
      fun v hv => exceptional_eq_mark a C hv.1 hv.2⟩
  · intro C he
    exact ((Nat.not_even_iff_odd.mpr (odd_component hS C)) he).elim

private def fromCompletion [Fintype V] (hS : IsMaximalDeficiencySet G S) {f : Allocation G S}
    (a : Completion f) : MaximumMatchings G :=
  ⟨assemble a, assemble_isMatching a,
    (maximum_iff_component_pattern (assemble_isMatching a) hS.1).mpr (assemble_pattern hS a)⟩

private def inheritedMatching (M : G.Subgraph) {C : Components G S} (v : C.supp) :
    (RemainingGraph v).Subgraph where
  verts := Set.univ
  Adj x y := M.Adj x.val.val.val y.val.val.val
  adj_sub h := M.adj_sub h
  edge_vert _ := Set.mem_univ _
  symm _ _ h := M.symm h

private theorem inheritedMatching_perfect {M : G.Subgraph} (hM : M.IsMatching)
    {C : Components G S} (v : C.supp) (he : v.val ∈ exceptionalVertices M S)
    (huniq : ∀ x ∈ C.supp, x ∈ exceptionalVertices M S → x = v.val) :
    (inheritedMatching M v).IsPerfectMatching := by
  apply Subgraph.isPerfectMatching_iff.mpr
  intro x
  have hx : x.val.val ∉ exceptionalVertices M S := by
    intro hx
    exact x.property (Subtype.ext (huniq x.val.val x.val.property hx))
  obtain ⟨w, hwC, hw, hn⟩ := internal_partner_of_nonexception C x.val.property hx
  have hwMark : (⟨w, hwC⟩ : C.supp) ≠ v := by
    intro h
    have hwEq : w = v.val := congrArg (fun z : C.supp => z.val) h
    exact hn (hwEq.symm ▸ he)
  refine ⟨⟨⟨w, hwC⟩, hwMark⟩, hw, ?_⟩
  intro y hy
  exact liftRemaining_injective v (hM.eq_of_adj_left hy hw)

private theorem matching_le_of_edges {M N : G.Subgraph} (hM : M.IsMatching)
    (h : ∀ ⦃x y : V⦄, M.Adj x y → N.Adj x y) : M ≤ N := by
  refine ⟨?_, fun _ _ hx => h hx⟩
  intro x hx
  obtain ⟨y, hy, _⟩ := hM hx
  exact N.edge_vert (h hy)

private theorem equal_of_maximum_le [Fintype V] (M N : MaximumMatchings G) (h : M.val ≤ N.val) : M = N := by
  have hM := Set.ncard_add_ncard_compl M.val.verts
  have hN := Set.ncard_add_ncard_compl N.val.verts
  change M.val.verts.ncard + unmatched M.val = Nat.card V at hM
  change N.val.verts.ncard + unmatched N.val = Nat.card V at hN
  have hu : unmatched M.val = unmatched N.val := M.property.2.trans N.property.2.symm
  have hc : N.val.verts.ncard ≤ M.val.verts.ncard := by omega
  have hv := Set.eq_of_subset_of_ncard_le h.1 hc
  apply Subtype.ext
  refine le_antisymm h (matching_le_of_edges N.property.1 ?_)
  intro x y hxy
  obtain ⟨z, hz, _⟩ := M.property.1 (hv.symm ▸ N.val.edge_vert hxy)
  exact (N.property.1.eq_of_adj_left (h.2 hz) hxy) ▸ hz

private theorem fromCompletion_surjective [Fintype V] (hS : IsMaximalDeficiencySet G S) :
    Function.Surjective (fun a : Σ f : Allocation G S, Completion f => fromCompletion hS a.2) := by
  classical
  intro M
  have hm := M.property.1
  have hPattern := (maximum_iff_component_pattern hm hS.1).mp M.property.2
  obtain ⟨f, hf⟩ := exists_allocation_of_maximum hS M
  have hSpecial (C : Components G S) : ∃! v, v ∈ C.supp ∧ v ∈ exceptionalVertices M.val S :=
    hPattern.unique_odd_exception C (odd_component hS C)
  let v := fun C => (hSpecial C).exists.choose
  have hv (C : Components G S) : v C ∈ C.supp ∧ v C ∈ exceptionalVertices M.val S :=
    (hSpecial C).exists.choose_spec
  have hu (C : Components G S) (x : (Sᶜ : Set V)) (hx : x ∈ C.supp) (he : x ∈ exceptionalVertices M.val S) :
      x = v C := (hSpecial C).unique ⟨hx, he⟩ (hv C)
  have hCross (s : S) : M.val.Adj s.val (v (f.val s)).val := by
    obtain ⟨x, hx⟩ := hf s
    have he : x.val ∈ exceptionalVertices M.val S :=
      (exceptional_iff_unmatched_or_crossing hm x.val).mpr (Or.inr ⟨s, M.val.symm hx⟩)
    exact hu (f.val s) x.val x.property he ▸ hx
  let mark : ∀ C, Mark f C := fun C => ⟨⟨v C, (hv C).1⟩, fun s hs => hs ▸ M.val.adj_sub (hCross s)⟩
  let a : Completion f := ⟨mark, fun C => ⟨inheritedMatching M.val (mark C).val,
    inheritedMatching_perfect hm (mark C).val (hv C).2 (hu C)⟩⟩
  refine ⟨⟨f, a⟩, equal_of_maximum_le (fromCompletion hS a) M (matching_le_of_edges (assemble_isMatching a) ?_)⟩
  intro x y h
  change ((⨆ C, insidePiece a C) ⊔ (⨆ s, crossingPiece a s)).Adj x y at h
  rw [Subgraph.sup_adj, Subgraph.iSup_adj, Subgraph.iSup_adj] at h
  rcases h with ⟨C, u, v, h, rfl, rfl⟩ | ⟨s, hs⟩
  · exact h
  · change s(s.val, (v (f.val s)).val) = s(x, y) at hs
    rcases Sym2.eq_iff.mp hs with ⟨hx, hy⟩ | ⟨hy, hx⟩
    · rw [← hx, ← hy]
      exact hCross s
    · rw [← hx, ← hy]
      exact M.val.symm (hCross s)

private theorem fromCompletion_injective [Fintype V] (hS : IsMaximalDeficiencySet G S) :
    Function.Injective (fun a : Σ f : Allocation G S, Completion f => fromCompletion hS a.2) := by
  rintro ⟨f, a⟩ ⟨g, b⟩ h
  have he : assemble a = assemble b := congrArg Subtype.val h
  have hfg : f = g := by
    apply Subtype.ext
    apply Function.Embedding.ext
    intro s
    have ha := cross_edge a s
    have hb := cross_edge b s
    rw [← he] at hb
    exact component_eq (v := (a.mark (f.val s)).val) (w := (b.mark (g.val s)).val)
      ((assemble_isMatching a).eq_of_adj_left ha hb)
  subst g
  have hmarks (C : Components G S) : a.mark C = b.mark C := by
    have hExc := marked_exceptional a C
    rw [he] at hExc
    exact Subtype.ext (Subtype.ext (exceptional_eq_mark b C (a.mark C).val.property hExc))
  apply congrArg (Sigma.mk f)
  rcases a with ⟨ma, pa⟩
  rcases b with ⟨mb, pb⟩
  have hMark : ma = mb := funext hmarks
  subst mb
  have hMatch : pa = pb := by
    funext C
    apply Subtype.ext
    apply Subgraph.ext ((Set.eq_univ_of_forall (pa C).property.2).trans (Set.eq_univ_of_forall (pb C).property.2).symm)
    funext x y
    apply propext
    calc
      _ ↔ (assemble (⟨ma, pa⟩ : Completion f)).Adj x.val.val.val y.val.val.val :=
        (local_adj_iff (⟨ma, pa⟩ : Completion f) C x y).symm
      _ ↔ (assemble (⟨ma, pb⟩ : Completion f)).Adj x.val.val.val y.val.val.val := by rw [he]
      _ ↔ _ := local_adj_iff (⟨ma, pb⟩ : Completion f) C x y
  subst pb
  rfl

/-- Every maximum matching is uniquely obtained by an allocation, marked vertices and
perfect matchings on the components with those vertices deleted.

Math Workspace anchor: h-81309239da41ed49 -/
noncomputable def completionEquivMaximum [Fintype V] (hS : IsMaximalDeficiencySet G S) :
    (Σ f : Allocation G S, Completion f) ≃ MaximumMatchings G :=
  Equiv.ofBijective _ ⟨fromCompletion_injective hS, fromCompletion_surjective hS⟩

private def completionEquivPi (f : Allocation G S) :
    Completion f ≃ ∀ C, Σ v : Mark f C, PerfectCompletions v.val where
  toFun a C := ⟨a.mark C, a.matching C⟩
  invFun f := ⟨fun C => (f C).1, fun C => (f C).2⟩
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

open scoped BigOperators in
/-- The maximum matching count is the sum over allocations of the products of local counts. -/
theorem maximum_matching_count [Fintype V] (hS : IsMaximalDeficiencySet G S)
    [Fintype (Allocation G S)] [Fintype (Components G S)] [∀ (f : Allocation G S) (C : Components G S), Fintype (Mark f C)] :
    Nat.card (MaximumMatchings G) =
      ∑ f : Allocation G S, ∏ C : Components G S, ∑ v : Mark f C, Nat.card (PerfectCompletions v.val) := by
  classical
  letI (f : Allocation G S) : Finite (Completion f) := Finite.of_injective _ (completionEquivPi f).injective
  rw [Nat.card_congr (completionEquivMaximum hS).symm, Nat.card_sigma]
  refine Finset.sum_congr rfl (fun f _ => ?_)
  rw [Nat.card_congr (completionEquivPi f), Nat.card_pi]
  exact Finset.prod_congr rfl (fun C _ => Nat.card_sigma)

/-- The auxiliary bipartite graph has a left vertex for each deleted vertex and a right vertex
for each residual component. An edge records adjacency to a vertex in the component. -/
def auxiliaryGraph (G : SimpleGraph V) (S : Set V) : SimpleGraph (S ⊕ Components G S) where
  Adj
    | .inl s, .inr C => ∃ v : C.supp, G.Adj s.val v.val.val
    | .inr C, .inl s => ∃ v : C.supp, G.Adj s.val v.val.val
    | .inl _, .inl _ | .inr _, .inr _ => False
  symm := by intro x y h; cases x <;> cases y <;> exact h
  loopless := ⟨by intro x h; cases x <;> exact h⟩

abbrev SaturatingMatchings (G : SimpleGraph V) (S : Set V) :=
  {M : (auxiliaryGraph G S).Subgraph // M.IsMatching ∧ ∀ s : S, Sum.inl s ∈ M.verts}

private def allocationEdge (f : Allocation G S) (s : S) : (auxiliaryGraph G S).Subgraph :=
  (auxiliaryGraph G S).subgraphOfAdj
    (show (auxiliaryGraph G S).Adj (Sum.inl s) (Sum.inr (f.val s)) from f.property s)

private theorem allocationEdge_matching (f : Allocation G S) (s : S) : (allocationEdge f s).IsMatching :=
  Subgraph.IsMatching.subgraphOfAdj _

private def allocationMatching (f : Allocation G S) : SaturatingMatchings G S := by
  refine ⟨⨆ s, allocationEdge f s, Subgraph.IsMatching.iSup (allocationEdge_matching f) ?_, ?_⟩
  · intro s t hn
    rw [(allocationEdge_matching f s).support_eq_verts, (allocationEdge_matching f t).support_eq_verts, Set.disjoint_left]
    rintro _ (hs | hs) (ht | ht)
    · exact hn (Sum.inl_injective (hs.symm.trans ht))
    · exact Sum.inl_ne_inr (hs.symm.trans ht)
    · exact Sum.inr_ne_inl (hs.symm.trans ht)
    · exact hn (f.val.injective (Sum.inr_injective (hs.symm.trans ht)))
  · intro s
    rw [Subgraph.verts_iSup]
    exact Set.mem_iUnion.mpr ⟨s, Or.inl rfl⟩

private theorem allocation_matching_edge (f : Allocation G S) (s : S) :
    (allocationMatching f).val.Adj (Sum.inl s) (Sum.inr (f.val s)) := Subgraph.iSup_adj.mpr ⟨s, rfl⟩

/-- Allocations as injective functions are in bijection with actual matchings saturating the left
side of the auxiliary graph. -/
noncomputable def allocationEquivSaturating : Allocation G S ≃ SaturatingMatchings G S := by
  classical
  refine Equiv.ofBijective allocationMatching ⟨?_, ?_⟩
  · intro f g h
    apply Subtype.ext
    apply Function.Embedding.ext
    intro s
    have hf := allocation_matching_edge f s
    have hg := allocation_matching_edge g s
    rw [← h] at hg
    exact Sum.inr_injective ((allocationMatching f).property.1.eq_of_adj_left hf hg)
  · intro M
    have hPartner (s : S) : ∃ C, M.val.Adj (Sum.inl s) (Sum.inr C) := by
      obtain ⟨x, hx, _⟩ := M.property.1 (M.property.2 s)
      cases x with
      | inl t => exact (M.val.adj_sub hx).elim
      | inr C => exact ⟨C, hx⟩
    choose f hf using hPartner
    let g : Allocation G S := ⟨⟨f, fun s t h => Sum.inl_injective
      (M.property.1.eq_of_adj_right (hf s) (h.symm ▸ hf t))⟩, fun s => M.val.adj_sub (hf s)⟩
    have hsub : (allocationMatching g).val ≤ M.val := by
      apply iSup_le
      intro s
      exact SimpleGraph.subgraphOfAdj_le_of_adj M.val (hf s)
    refine ⟨g, Subtype.ext (le_antisymm hsub (matching_le_of_edges M.property.1 ?_))⟩
    rintro (s | C) (t | D) h
    · exact (M.val.adj_sub h).elim
    · exact (M.property.1.eq_of_adj_left (hf s) h) ▸ allocation_matching_edge g s
    · exact (allocationMatching g).val.symm ((M.property.1.eq_of_adj_left (hf t) h.symm) ▸ allocation_matching_edge g t)
    · exact (M.val.adj_sub h).elim

theorem saturating_auxiliary_matching_exists [Fintype V] (hS : IsMaximalDeficiencySet G S) :
    Nonempty (SaturatingMatchings G S) := (allocation_exists hS).map allocationEquivSaturating

private def assignedMarkEquiv (f : Allocation G S) (s : S) : Mark f (f.val s) ≃ AdjacentMark s (f.val s) where
  toFun v := ⟨v.val, v.property s rfl⟩
  invFun v := ⟨v.val, fun _ ht => (f.val.injective ht).symm ▸ v.property⟩
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

private def unassignedMarkEquiv (f : Allocation G S) (C : Unassigned f) : Mark f C.val ≃ C.val.supp where
  toFun v := v.val
  invFun v := ⟨v, fun s hs => (C.property ⟨s, hs⟩).elim⟩
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

private noncomputable def assignedOrUnassigned (f : Allocation G S) :
    (S ⊕ Unassigned f) ≃ Components G S := by
  classical
  exact (Equiv.sumCongr (Equiv.ofInjective _ f.val.injective) (Equiv.refl (Unassigned f))).trans
    (Equiv.Set.sumCompl (Set.range f.val))

open scoped BigOperators in
/-- The counting formula of Theorem 17.4, with separate factors for assigned and unassigned components. -/
theorem maximum_matching_count_assigned_unassigned [Fintype V] (hS : IsMaximalDeficiencySet G S)
    [Fintype (Allocation G S)] [Fintype (Components G S)]
    [∀ (f : Allocation G S) (C : Components G S), Fintype (Mark f C)]
    [Fintype S] [∀ f : Allocation G S, Fintype (Unassigned f)]
    [∀ (s : S) (C : Components G S), Fintype (AdjacentMark s C)] [∀ C : Components G S, Fintype C.supp] :
    Nat.card (MaximumMatchings G) = ∑ f : Allocation G S,
      (∏ s : S, ∑ v : AdjacentMark s (f.val s), Nat.card (PerfectCompletions v.val)) *
      (∏ C : Unassigned f, ∑ v : C.val.supp, Nat.card (PerfectCompletions v)) := by
  classical
  rw [maximum_matching_count hS]
  refine Finset.sum_congr rfl (fun f _ => ?_)
  let m (C : Components G S) := ∑ v : Mark f C, Nat.card (PerfectCompletions v.val)
  calc
    _ = ∏ x : S ⊕ Unassigned f, m (assignedOrUnassigned f x) :=
      (Fintype.prod_equiv (assignedOrUnassigned f) _ _ (fun _ => rfl)).symm
    _ = (∏ s : S, m (f.val s)) * (∏ C : Unassigned f, m C.val) :=
      Fintype.prod_sum_type _
    _ = _ := by
      congr 1
      · exact Finset.prod_congr rfl (fun s _ => Fintype.sum_equiv (assignedMarkEquiv f s) _ _ (fun _ => rfl))
      · exact Finset.prod_congr rfl (fun C _ => Fintype.sum_equiv (unassignedMarkEquiv f C) _ _ (fun _ => rfl))

end MathLibrary.NetworkFlow.TutteDeficiency.BarrierMatching
