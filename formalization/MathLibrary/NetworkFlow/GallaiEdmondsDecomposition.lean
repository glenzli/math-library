import MathLibrary.NetworkFlow.GallaiEdmondsExposure

set_option autoImplicit false
set_option warningAsError true

open Set SimpleGraph

namespace MathLibrary.NetworkFlow.TutteDeficiency.GallaiEdmonds

open BarrierMatching AlternatingAllocation

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {S : Set V}

private theorem exposed_outside (hS : IsMaximalDeficiencySet G S) {v : V} (hv : v ∈ D G) : v ∉ S :=
  ((exposed_iff_component_free hS v).mp hv).choose

private theorem residual_exposed_iff (hS : IsMaximalDeficiencySet G S) (f : Allocation G S)
    (x : (Sᶜ : Set V)) : x.val ∈ D G ↔
      (G.induce Sᶜ).connectedComponentMk x ∈ rightReach (BarrierAdjacency G S) f.val := by
  rw [exposed_iff_reachable hS f]
  exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨x.property, h⟩⟩

theorem attachment_iff_left_reachable (hS : IsMaximalDeficiencySet G S) (f : Allocation G S) (v : V) :
    v ∈ A G ↔ ∃ hv : v ∈ S, (⟨v, hv⟩ : S) ∈ leftReach (BarrierAdjacency G S) f.val := by
  classical
  constructor
  · rintro ⟨hv, w, hw, hadj⟩
    let y : (Sᶜ : Set V) := ⟨w, exposed_outside hS hw⟩
    let Q := (G.induce Sᶜ).connectedComponentMk y
    have hr : Q ∈ rightReach (BarrierAdjacency G S) f.val := (residual_exposed_iff hS f y).mp hw
    have hS' : v ∈ S := by
      by_contra h
      let x : (Sᶜ : Set V) := ⟨v, h⟩
      have he : (G.induce Sᶜ).connectedComponentMk x = Q :=
        ConnectedComponent.sound (show (G.induce Sᶜ).Adj x y from hadj).reachable
      exact hv ((residual_exposed_iff hS f x).mpr (he.symm ▸ hr))
    exact ⟨hS', (left_reachable_iff_neighbor _ _ _).mpr ⟨Q, hr, ⟨⟨y, rfl⟩, hadj⟩⟩⟩
  · rintro ⟨hv, hReach⟩
    obtain ⟨Q, hQ, y, hy⟩ := (left_reachable_iff_neighbor _ _ _).mp hReach
    have hr : (G.induce Sᶜ).connectedComponentMk y.val ∈ rightReach (BarrierAdjacency G S) f.val :=
      y.property.symm ▸ hQ
    exact ⟨fun h => exposed_outside hS h hv, y.val.val, (residual_exposed_iff hS f y.val).mpr hr, hy⟩

private theorem left_core_iff (hS : IsMaximalDeficiencySet G S) (f : Allocation G S) (s : S) :
    s.val ∈ C G ↔ s ∉ leftReach (BarrierAdjacency G S) f.val := by
  have hD : s.val ∉ D G := fun hx => exposed_outside hS hx s.property
  have hA : s.val ∈ A G ↔ s ∈ leftReach (BarrierAdjacency G S) f.val :=
    (attachment_iff_left_reachable hS f s.val).trans ⟨fun ⟨_, h⟩ => h, fun h => ⟨s.property, h⟩⟩
  change ¬ (s.val ∈ D G ∨ s.val ∈ A G) ↔ _
  simp [hD, hA]

private theorem residual_core_iff (hS : IsMaximalDeficiencySet G S) (f : Allocation G S) (x : (Sᶜ : Set V)) :
    x.val ∈ C G ↔ (G.induce Sᶜ).connectedComponentMk x ∉ rightReach (BarrierAdjacency G S) f.val := by
  have hA : x.val ∉ A G := fun h => x.property ((attachment_iff_left_reachable hS f x.val).mp h).choose
  change ¬ (x.val ∈ D G ∨ x.val ∈ A G) ↔ _
  simp [hA, residual_exposed_iff hS f x]

private theorem actual_allocation (hS : IsMaximalDeficiencySet G S) (M : MaximumMatchings G) :
    ∃ f : Allocation G S, ∀ s : S, ∃ x : (f.val s).supp, M.val.Adj s.val x.val.val := by
  obtain ⟨f, hf⟩ := odd_component_assignment M.property.1
    ((maximum_iff_component_pattern M.property.1 hS.1).mp M.property.2)
  exact ⟨⟨⟨fun s => (f s).val, fun s t h => f.injective (Subtype.ext h)⟩,
    fun s => (hf s).imp (fun _ h => M.val.adj_sub h)⟩, hf⟩

/-- Restricting any maximum matching to the canonical core gives a perfect matching there. -/
theorem maximum_restricts_to_perfect_core (hS : IsMaximalDeficiencySet G S) (M : MaximumMatchings G) :
    ∃ P : (G.induce (C G)).Subgraph, P.IsPerfectMatching ∧
      ∀ x y, P.Adj x y ↔ M.val.Adj x.val y.val := by
  classical
  obtain ⟨f, hf⟩ := actual_allocation hS M
  have hAdj (s : S) {y : (Sᶜ : Set V)} (hy : M.val.Adj s.val y.val) :
      (G.induce Sᶜ).connectedComponentMk y = f.val s := by
    obtain ⟨x, hx⟩ := hf s
    have h : y = x.val := Subtype.ext (M.property.1.eq_of_adj_left hy hx)
    exact h.symm ▸ x.property
  have hClosed {x y : V} (hx : x ∈ C G) (hxy : M.val.Adj x y) : y ∈ C G := by
    by_cases hSx : x ∈ S
    · let s : S := ⟨x, hSx⟩
      obtain ⟨w, hw⟩ := hf s
      have h : y = w.val.val := M.property.1.eq_of_adj_left hxy hw
      rw [h]
      apply (residual_core_iff hS f w.val).mpr
      rw [hAdj s hw]
      exact fun hr => ((left_core_iff hS f s).mp hx) ((left_reachable_iff_partner _ _ s).mpr hr)
    · let u : (Sᶜ : Set V) := ⟨x, hSx⟩
      have hU := (residual_core_iff hS f u).mp hx
      by_cases hSy : y ∈ S
      · let s : S := ⟨y, hSy⟩
        apply (left_core_iff hS f s).mpr
        intro hs
        have he := hAdj s (y := u) (M.val.symm hxy)
        exact hU (he.symm ▸ (left_reachable_iff_partner _ _ s).mp hs)
      · let w : (Sᶜ : Set V) := ⟨y, hSy⟩
        apply (residual_core_iff hS f w).mpr
        have he : (G.induce Sᶜ).connectedComponentMk u = (G.induce Sᶜ).connectedComponentMk w :=
          ConnectedComponent.sound (show (G.induce Sᶜ).Adj u w from M.val.adj_sub hxy).reachable
        exact he ▸ hU
  let P : (G.induce (C G)).Subgraph :=
    { verts := Set.univ, Adj := fun x y => M.val.Adj x.val y.val,
      adj_sub := fun h => M.val.adj_sub h, edge_vert := fun _ => Set.mem_univ _, symm := fun _ _ h => M.val.symm h }
  refine ⟨P, Subgraph.isPerfectMatching_iff.mpr ?_, fun _ _ => Iff.rfl⟩
  intro x
  have hx : x.val ∈ M.val.verts := by
    by_contra hn
    exact x.property (Or.inl ⟨M, hn⟩)
  obtain ⟨y, hy, hu⟩ := M.property.1 hx
  exact ⟨⟨y, hClosed x.property hy⟩, hy, fun w hw => Subtype.ext (hu w.val hw)⟩

private def exposureHom (hS : IsMaximalDeficiencySet G S) : G.induce (D G) →g G.induce Sᶜ where
  toFun x := ⟨x.val, exposed_outside hS x.property⟩
  map_rel' h := h

private def chosenComponentHom (hS : IsMaximalDeficiencySet G S) (f : Allocation G S)
    {Q : Components G S} (hQ : Q ∈ rightReach (BarrierAdjacency G S) f.val) :
    (G.induce Sᶜ).induce Q.supp →g G.induce (D G) where
  toFun x := ⟨x.val.val, (residual_exposed_iff hS f x.val).mpr (x.property.symm ▸ hQ)⟩
  map_rel' h := h

private abbrev ReachableComponents (f : Allocation G S) := rightReach (BarrierAdjacency G S) f.val

private def exposedComponentMap (hS : IsMaximalDeficiencySet G S) (f : Allocation G S) :
    (G.induce (D G)).ConnectedComponent → ↥(ReachableComponents f) :=
  Quot.lift (fun x : D G => ⟨(G.induce Sᶜ).connectedComponentMk (exposureHom hS x),
    (residual_exposed_iff hS f (exposureHom hS x)).mp x.property⟩)
    (fun _ _ h => Subtype.ext (ConnectedComponent.sound (h.map (exposureHom hS))))

private theorem same_exposed_component (hS : IsMaximalDeficiencySet G S) (f : Allocation G S)
    {Q : Components G S} (hQ : Q ∈ ReachableComponents f) (x y : D G)
    (hx : exposureHom hS x ∈ Q.supp) (hy : exposureHom hS y ∈ Q.supp) :
    (G.induce (D G)).connectedComponentMk x = (G.induce (D G)).connectedComponentMk y :=
  ConnectedComponent.sound (((Q.connected_toSimpleGraph).preconnected ⟨exposureHom hS x, hx⟩
    ⟨exposureHom hS y, hy⟩).map (chosenComponentHom hS f hQ))

/-- The components on exposed vertices are exactly the reachable residual components. -/
noncomputable def exposedComponentEquiv (hS : IsMaximalDeficiencySet G S) (f : Allocation G S) :
    (G.induce (D G)).ConnectedComponent ≃ ↥(ReachableComponents f) where
  toFun := exposedComponentMap hS f
  invFun Q := (G.induce (D G)).connectedComponentMk (chosenComponentHom hS f Q.property
    ⟨(Q.val.nonempty_supp).choose, (Q.val.nonempty_supp).choose_spec⟩)
  left_inv C := C.ind (fun x => by
    let Q := exposedComponentMap hS f ((G.induce (D G)).connectedComponentMk x)
    let y := chosenComponentHom hS f Q.property ⟨Q.val.nonempty_supp.choose, Q.val.nonempty_supp.choose_spec⟩
    exact same_exposed_component hS f Q.property y x Q.val.nonempty_supp.choose_spec rfl)
  right_inv Q := Subtype.ext Q.val.nonempty_supp.choose_spec

private noncomputable def exposedSupportIso (hS : IsMaximalDeficiencySet G S) (f : Allocation G S)
    (P : (G.induce (D G)).ConnectedComponent) :
    (G.induce (D G)).induce P.supp ≃g (G.induce Sᶜ).induce ((exposedComponentEquiv hS f P).val.supp) := by
  let e := exposedComponentEquiv hS f
  let Q := e P
  refine ⟨⟨fun x => ⟨exposureHom hS x.val, ?_⟩,
      fun y => ⟨chosenComponentHom hS f Q.property y, ?_⟩, ?_, ?_⟩, Iff.rfl⟩
  · exact congrArg (fun p => (e p).val) x.property
  · apply e.injective
    exact Subtype.ext y.property
  · intro x
    rfl
  · intro y
    rfl

private def deleteVertexIso {X Y : Type*} {H : SimpleGraph X} {K : SimpleGraph Y} (e : H ≃g K) (v : X) :
    H.induce ({v} : Set X)ᶜ ≃g K.induce ({e v} : Set Y)ᶜ where
  toFun x := ⟨e x.val, fun h => x.property (e.injective h)⟩
  invFun y := ⟨e.symm y.val, fun h => y.property
    (e.symm.injective ((show e.symm y.val = v from h).trans (e.symm_apply_apply v).symm))⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.val)
  right_inv y := Subtype.ext (e.apply_symm_apply y.val)
  map_rel_iff' := e.map_rel_iff

private theorem factorCritical_of_iso {X Y : Type*} {H : SimpleGraph X} {K : SimpleGraph Y}
    (e : H ≃g K) (h : IsFactorCritical K) : IsFactorCritical H := by
  refine ⟨(Nat.card_congr e.toEquiv).symm ▸ h.1, ?_⟩
  intro v
  obtain ⟨M, hM⟩ := h.2 (e v)
  let f := (deleteVertexIso e v).symm
  refine ⟨M.map f.toHom, hM.1.map f.toHom f.toEquiv.injective, ?_⟩
  intro x
  exact ⟨f.symm x, hM.2 _, f.apply_symm_apply x⟩

theorem exposed_components_factor_critical (hS : IsMaximalDeficiencySet G S) (f : Allocation G S)
    (P : (G.induce (D G)).ConnectedComponent) : IsFactorCritical ((G.induce (D G)).induce P.supp) :=
  factorCritical_of_iso (exposedSupportIso hS f P)
    (maximal_deficiency_components_factor_critical hS (exposedComponentEquiv hS f P).val)

private def attachmentEquiv (hS : IsMaximalDeficiencySet G S) (f : Allocation G S) :
    (A G : Set V) ≃ leftReach (BarrierAdjacency G S) f.val where
  toFun a := ⟨⟨a.val, ((attachment_iff_left_reachable hS f a.val).mp a.property).choose⟩,
    ((attachment_iff_left_reachable hS f a.val).mp a.property).choose_spec⟩
  invFun s := ⟨s.val.val, (attachment_iff_left_reachable hS f s.val.val).mpr ⟨s.val.property, s.property⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem deficiency_eq_component_count_sub_attachments (hS : IsMaximalDeficiencySet G S) (f : Allocation G S) :
    deficiency G = Nat.card (G.induce (D G)).ConnectedComponent - (A G).ncard := by
  have hD := Nat.card_congr (exposedComponentEquiv hS f)
  have hA := Nat.card_congr (attachmentEquiv hS f)
  rw [Nat.card_coe_set_eq] at hD
  rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq] at hA
  rw [hD, hA]
  exact (barrier_reachable_rules hS f).2.2.symm

abbrev ExposedComponents (G : SimpleGraph V) := (G.induce (D G)).ConnectedComponent

/-- Adjacency in the canonical auxiliary graph from the attachment set to exposed components. -/
def CanonicalAdjacency (G : SimpleGraph V) (a : A G) (Q : ExposedComponents G) : Prop :=
  ∃ x : Q.supp, G.Adj a.val x.val.val

theorem maximum_assigns_attachments (hS : IsMaximalDeficiencySet G S) (M : MaximumMatchings G) :
    ∃ g : A G ↪ ExposedComponents G, ∀ a : A G, ∃ x : (g a).supp, M.val.Adj a.val x.val.val := by
  classical
  obtain ⟨f, hf⟩ := actual_allocation hS M
  let e := exposedComponentEquiv hS f
  let s (a : A G) := (attachmentEquiv hS f a).val
  let Q (a : A G) : ↥(ReachableComponents f) := ⟨f.val (s a),
    (left_reachable_iff_partner _ _ (s a)).mp (attachmentEquiv hS f a).property⟩
  let g : A G ↪ ExposedComponents G := ⟨fun a => e.symm (Q a), fun a b h =>
    (attachmentEquiv hS f).injective (Subtype.ext (f.val.injective (congrArg Subtype.val (e.symm.injective h))))⟩
  refine ⟨g, ?_⟩
  intro a
  obtain ⟨x, hx⟩ := hf (s a)
  have hQ : (e (g a)).val = f.val (s a) := congrArg Subtype.val (e.apply_symm_apply (Q a))
  let φ := (exposedSupportIso hS f (g a)).toEquiv
  let w : (e (g a)).val.supp := ⟨x.val, hQ.symm ▸ x.property⟩
  let y := φ.symm w
  have he : y.val.val = x.val.val := congrArg (fun z : (e (g a)).val.supp => z.val.val) (φ.apply_symm_apply w)
  exact ⟨y, he.symm ▸ hx⟩

/-- In each component on the exposed vertices, a maximum matching has exactly one vertex
that is not covered by an edge internal to that component. -/
theorem maximum_has_one_internal_gap (hS : IsMaximalDeficiencySet G S) (f : Allocation G S)
    (M : MaximumMatchings G) (P : ExposedComponents G) :
    ∃! v : P.supp, ¬ ∃ w : P.supp, M.val.Adj v.val.val w.val.val := by
  let Q := (exposedComponentEquiv hS f P).val
  let e : P.supp ≃ Q.supp := (exposedSupportIso hS f P).toEquiv
  have hOdd : Odd Q.supp.ncard := by
    simpa only [Nat.card_coe_set_eq] using (maximal_deficiency_components_factor_critical hS Q).1
  obtain ⟨x, ⟨hx, he⟩, hu⟩ := ((maximum_iff_component_pattern M.property.1 hS.1).mp M.property.2).unique_odd_exception Q hOdd
  have hGap (v : P.supp) : (¬ ∃ w : P.supp, M.val.Adj v.val.val w.val.val) ↔
      (e v).val ∈ exceptionalVertices M.val S := by
    constructor
    · intro h
      rintro ⟨w, hw⟩
      have hAdj : (G.induce Sᶜ).Adj (e v).val w := M.val.adj_sub hw
      have hW : w ∈ Q.supp := (Q.mem_supp_congr_adj hAdj).mp (e v).property
      let z : Q.supp := ⟨w, hW⟩
      let y := e.symm z
      have hx : y.val.val = w.val := congrArg (fun q : Q.supp => q.val.val) (e.apply_symm_apply z)
      change M.val.Adj v.val.val w.val at hw
      exact h ⟨y, hx.symm ▸ hw⟩
    · intro h
      rintro ⟨w, hw⟩
      exact h ⟨(e w).val, hw⟩
  let xQ : Q.supp := ⟨x, hx⟩
  refine ⟨e.symm xQ, (hGap _).mpr ?_, ?_⟩
  · rw [e.apply_symm_apply]
    exact he
  · intro y hy
    apply e.injective
    exact (Subtype.ext (hu _ ⟨(e y).property, (hGap y).mp hy⟩)).trans (e.apply_symm_apply xQ).symm

theorem each_exposed_component_can_be_avoided (hS : IsMaximalDeficiencySet G S) (f : Allocation G S)
    (P : ExposedComponents G) : ∃ g : A G ↪ ExposedComponents G,
    Covers (CanonicalAdjacency G) g ∧ P ∉ Set.range g := by
  obtain ⟨v, hv⟩ := P.nonempty_supp
  obtain ⟨M, hM⟩ := v.property
  obtain ⟨g, hg⟩ := maximum_assigns_attachments hS M
  refine ⟨g, fun a => (hg a).imp (fun _ h => M.val.adj_sub h), ?_⟩
  rintro ⟨a, ha⟩
  obtain ⟨y, hy⟩ := hg a
  let v' : P.supp := ⟨v, hv⟩
  let y' : P.supp := ⟨y.val, ha ▸ y.property⟩
  have hGapV : ¬ ∃ z : P.supp, M.val.Adj v'.val.val z.val.val :=
    fun ⟨_, h⟩ => hM (M.val.edge_vert h)
  have hGapY : ¬ ∃ z : P.supp, M.val.Adj y'.val.val z.val.val := by
    rintro ⟨z, hz⟩
    have he : z.val.val = a.val := M.property.1.eq_of_adj_left hz (M.val.symm hy)
    exact a.property.1 (he ▸ z.val.property)
  have he : y' = v' := (maximum_has_one_internal_gap hS f M P).unique hGapY hGapV
  have hv' : y.val.val = v.val := congrArg (fun z : P.supp => z.val.val) he
  exact hM (hv' ▸ M.val.edge_vert (M.val.symm hy))

private noncomputable def splitAfterAttachment (G : SimpleGraph V) :
    G.induce (D G) ⊕g G.induce (C G) ≃g G.induce (A G)ᶜ := by
  classical
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · rintro (x | x)
    · exact ⟨x.val, fun h => h.1 x.property⟩
    · exact ⟨x.val, fun h => x.property (Or.inr h)⟩
  · intro x
    exact if h : x.val ∈ D G then Sum.inl ⟨x.val, h⟩ else Sum.inr ⟨x.val, fun hc => hc.elim h x.property⟩
  · rintro (x | x)
    · simp [x.property]
    · have h : x.val ∉ D G := fun hd => x.property (Or.inl hd)
      simp [h]
  · intro x
    by_cases h : x.val ∈ D G <;> simp [h]
  · rintro (x | x) (y | y)
    · rfl
    · have h : ¬ G.Adj x.val y.val := fun h =>
        y.property (Or.inr ⟨fun hd => y.property (Or.inl hd), x.val, x.property, G.symm h⟩)
      simpa using h
    · have h : ¬ G.Adj x.val y.val := fun h =>
        x.property (Or.inr ⟨fun hd => x.property (Or.inl hd), y.val, y.property, h⟩)
      simpa using h
    · rfl

private theorem odd_component_count_iso {X Y : Type*} {H : SimpleGraph X} {K : SimpleGraph Y} (e : H ≃g K) :
    H.oddComponents.ncard = K.oddComponents.ncard :=
  Set.ncard_congr' (e.connectedComponentEquiv.subtypeEquiv fun Q =>
    iff_of_eq (congrArg Odd (Set.ncard_congr' (ConnectedComponent.isoEquivSupp e Q))))

theorem attachment_is_deficiency_set (hS : IsMaximalDeficiencySet G S) (f : Allocation G S) :
    IsDeficiencySet G (A G) := by
  obtain ⟨M, hM, _, hu, _⟩ := tutte_berge (G := G)
  let M₀ : MaximumMatchings G := ⟨M, hM, hu⟩
  obtain ⟨P, hP, _⟩ := maximum_restricts_to_perfect_core hS M₀
  have hZero := (exists_perfect_matching_iff (G.induce (C G))).mp ⟨P, hP⟩ ∅
  rw [oddCount, Set.compl_empty, Set.ncard_empty, odd_component_count_iso (induceUnivIso _)] at hZero
  have hAll : (G.induce (D G)).oddComponents = Set.univ := by
    apply Set.eq_univ_of_forall
    intro Q
    simpa only [Nat.card_coe_set_eq] using (exposed_components_factor_critical hS f Q).1
  have hCount : oddCount G (A G) = Nat.card (ExposedComponents G) := by
    unfold oddCount
    rw [← odd_component_count_iso (splitAfterAttachment G), ncard_oddComponents_graph_sum, hAll,
      Set.ncard_univ, Nat.eq_zero_of_le_zero hZero, add_zero]
  obtain ⟨g, _⟩ := maximum_assigns_attachments hS M₀
  have hLe : (A G).ncard ≤ Nat.card (ExposedComponents G) := by
    rw [← Nat.card_coe_set_eq]
    exact Nat.card_le_card_of_injective g g.injective
  have hDef : deficiency G = Nat.card (ExposedComponents G) - (A G).ncard :=
    deficiency_eq_component_count_sub_attachments hS f
  change (oddCount G (A G) : ℤ) - (A G).ncard = deficiency G
  rw [hCount, hDef, Nat.cast_sub hLe]

/-- The Gallai–Edmonds decomposition with the maximum-matching rules and strict Hall surplus.

Math Workspace anchor: h-ffbc35fae1e5dea0 -/
theorem gallai_edmonds (G : SimpleGraph V) :
    (∀ Q : ExposedComponents G, IsFactorCritical ((G.induce (D G)).induce Q.supp)) ∧
    (∃ P : (G.induce (C G)).Subgraph, P.IsPerfectMatching) ∧
    (∀ M : MaximumMatchings G,
      (∃ P : (G.induce (C G)).Subgraph, P.IsPerfectMatching ∧ ∀ x y, P.Adj x y ↔ M.val.Adj x.val y.val) ∧
      (∃ f : A G ↪ ExposedComponents G, ∀ a : A G, ∃ x : (f a).supp, M.val.Adj a.val x.val.val) ∧
      (∀ Q : ExposedComponents G, ∃! v : Q.supp, ¬ ∃ w : Q.supp, M.val.Adj v.val.val w.val.val)) ∧
    deficiency G = Nat.card (ExposedComponents G) - (A G).ncard ∧
    (∀ U : Set (A G : Set V), U.Nonempty → U.ncard + 1 ≤ (neighbors (CanonicalAdjacency G) U).ncard) := by
  obtain ⟨S, hS⟩ := exists_maximal_deficiency_set G
  obtain ⟨f⟩ := allocation_exists hS
  obtain ⟨M, hM, _, hu, _⟩ := tutte_berge (G := G)
  let M₀ : MaximumMatchings G := ⟨M, hM, hu⟩
  obtain ⟨P, hP, _⟩ := maximum_restricts_to_perfect_core hS M₀
  refine ⟨exposed_components_factor_critical hS f, ⟨P, hP⟩,
    fun M => ⟨maximum_restricts_to_perfect_core hS M, maximum_assigns_attachments hS M,
      maximum_has_one_internal_gap hS f M⟩, deficiency_eq_component_count_sub_attachments hS f, ?_⟩
  obtain ⟨g, hg⟩ := maximum_assigns_attachments hS M₀
  exact (robust_hall (CanonicalAdjacency G) g (fun a => (hg a).imp (fun _ h => M.adj_sub h))).mp
    (each_exposed_component_can_be_avoided hS f)

end MathLibrary.NetworkFlow.TutteDeficiency.GallaiEdmonds
