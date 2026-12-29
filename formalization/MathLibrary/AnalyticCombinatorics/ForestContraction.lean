import MathLibrary.AnalyticCombinatorics.PruferDegrees

namespace MathLibrary.AnalyticCombinatorics
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {V : Type}

/-- Math Workspace anchor: h-406b2b5d6ddb61ad -/
def contractForest (F T : SimpleGraph V) : SimpleGraph F.ConnectedComponent where
  Adj i j := i≠j ∧ ∃ a b, F.connectedComponentMk a=i ∧ F.connectedComponentMk b=j ∧ T.Adj a b
  symm i j := by
    rintro ⟨hne,a,b,ha,hb,hab⟩
    exact ⟨hne.symm,b,a,hb,ha,hab.symm⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Math Workspace anchor: h-406b2b5d6ddb61ad -/
theorem contractForest_adj {F T : SimpleGraph V} {i j : F.ConnectedComponent} :
    (contractForest F T).Adj i j ↔
      i≠j ∧ ∃ a b, F.connectedComponentMk a=i ∧ F.connectedComponentMk b=j ∧ T.Adj a b := Iff.rfl

/-- Math Workspace anchor: h-406b2b5d6ddb61ad -/
theorem contractForest_mono (F : SimpleGraph V) {T U : SimpleGraph V} (h : T≤U) :
    contractForest F T≤contractForest F U := by
  intro i j hij
  obtain ⟨hne,a,b,ha,hb,hab⟩ := hij
  exact ⟨hne,a,b,ha,hb,h hab⟩

/-- Math Workspace anchor: h-406b2b5d6ddb61ad -/
theorem contractForest_project_reachable (F T : SimpleGraph V) {a b : V} (h : T.Reachable a b) :
    (contractForest F T).Reachable (F.connectedComponentMk a) (F.connectedComponentMk b) := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact Reachable.rfl
  | @cons a b c hab p ih =>
    by_cases hne : F.connectedComponentMk a=F.connectedComponentMk b
    · rwa [hne]
    · exact (show (contractForest F T).Adj (F.connectedComponentMk a) (F.connectedComponentMk b) from
        ⟨hne,a,b,rfl,rfl,hab⟩).reachable.trans ih

/-- Math Workspace anchor: h-406b2b5d6ddb61ad -/
theorem contractForest_lift_walk {F T : SimpleGraph V} (hFT : F≤T)
    {i j : F.ConnectedComponent} (p : (contractForest F T).Walk i j) :
    ∀ a b : V, F.connectedComponentMk a=i → F.connectedComponentMk b=j → T.Reachable a b := by
  induction p with
  | nil =>
    intro a b ha hb
    exact (ConnectedComponent.exact (ha.trans hb.symm)).mono hFT
  | cons h p ih =>
    obtain ⟨_,c,d,hc,hd,hcd⟩ := h
    intro a b ha hb
    exact ((ConnectedComponent.exact (ha.trans hc.symm)).mono hFT).trans
      (hcd.reachable.trans (ih d b hd hb))

/-- Math Workspace anchor: h-406b2b5d6ddb61ad -/
theorem contractForest_lift_reachable {F T : SimpleGraph V} (hFT : F≤T) {a b : V}
    (h : (contractForest F T).Reachable (F.connectedComponentMk a) (F.connectedComponentMk b)) :
    T.Reachable a b := contractForest_lift_walk hFT h.some a b rfl rfl

/-- Math Workspace anchor: h-406b2b5d6ddb61ad -/
theorem contractForest_connected {F T : SimpleGraph V} (hT : T.Connected) :
    (contractForest F T).Connected := by
  letI := hT.nonempty
  letI : Nonempty F.ConnectedComponent := ⟨F.connectedComponentMk (Classical.choice hT.nonempty)⟩
  apply Connected.mk
  intro i j
  obtain ⟨a,rfl⟩ := i.exists_rep
  obtain ⟨b,rfl⟩ := j.exists_rep
  exact contractForest_project_reachable F T (hT a b)

/-- Math Workspace anchor: h-406b2b5d6ddb61ad -/
theorem contractForest_connected_back {F T : SimpleGraph V} (hFT : F≤T)
    (h : (contractForest F T).Connected) : T.Connected := by
  obtain ⟨i⟩ := h.nonempty
  obtain ⟨a,_⟩ := i.exists_rep
  letI : Nonempty V := ⟨a⟩
  exact Connected.mk (fun u v => contractForest_lift_reachable hFT (h (F.connectedComponentMk u) (F.connectedComponentMk v)))

/-- Math Workspace anchor: h-406b2b5d6ddb61ad -/
def restrictCross (F T : SimpleGraph V) (H : SimpleGraph F.ConnectedComponent) : SimpleGraph V where
  Adj a b := F.Adj a b ∨ T.Adj a b ∧ H.Adj (F.connectedComponentMk a) (F.connectedComponentMk b)
  symm a b := by
    rintro (h|⟨hab,hij⟩)
    · exact Or.inl h.symm
    · exact Or.inr ⟨hab.symm,hij.symm⟩
  loopless := ⟨fun _ h => h.elim (fun h => h.ne rfl) (fun h => h.1.ne rfl)⟩

/-- Math Workspace anchor: h-406b2b5d6ddb61ad -/
theorem forest_le_restrictCross (F T : SimpleGraph V) (H : SimpleGraph F.ConnectedComponent) :
    F≤restrictCross F T H := fun _ _ h => Or.inl h

/-- Math Workspace anchor: h-406b2b5d6ddb61ad -/
theorem restrictCross_le_tree {F T : SimpleGraph V} (hFT : F≤T)
    (H : SimpleGraph F.ConnectedComponent) :
    restrictCross F T H≤T := fun _ _ h => h.elim (fun h => hFT h) And.left

/-- Math Workspace anchor: h-406b2b5d6ddb61ad -/
theorem contract_restrictCross {F T : SimpleGraph V} {H : SimpleGraph F.ConnectedComponent}
    (hH : H≤contractForest F T) : contractForest F (restrictCross F T H)=H := by
  ext i j
  constructor
  · rintro ⟨hne,a,b,ha,hb,h|⟨_,hij⟩⟩
    · exact (hne (ha.symm.trans ((ConnectedComponent.sound h.reachable).trans hb))).elim
    · rwa [ha,hb] at hij
  · intro h
    obtain ⟨hne,a,b,ha,hb,hab⟩ := hH h
    exact ⟨hne,a,b,ha,hb,Or.inr ⟨hab,by rwa [ha,hb]⟩⟩

/-- Math Workspace anchor: h-406b2b5d6ddb61ad -/
theorem contractForest_isTree {F T : SimpleGraph V} (hFT : F≤T) (hT : T.IsTree) :
    (contractForest F T).IsTree := by
  apply isTree_of_minimal_connected
  refine ⟨contractForest_connected hT.connected,?_⟩
  intro H hHconn hH
  let U := restrictCross F T H
  have hc : contractForest F U=H := contract_restrictCross hH
  have hu : U.Connected := contractForest_connected_back (forest_le_restrictCross F T H) (hc.symm ▸ hHconn)
  have hUT : U≤T := restrictCross_le_tree hFT H
  have hTU : T≤U := (isTree_iff_minimal_connected.mp hT).2 hu hUT
  have hEq : U=T := le_antisymm hUT hTU
  rw [←hc,hEq]

/-- Math Workspace anchor: h-406b2b5d6ddb61ad -/
theorem tree_inside_component_edge {F T : SimpleGraph V} (hFT : F≤T) (hT : T.IsTree)
    {a b : V} (h : T.Adj a b) (hcomp : F.connectedComponentMk a=F.connectedComponentMk b) :
    F.Adj a b := by
  have he : F ⊔ fromEdgeSet {s(a,b)}≤T := sup_le hFT (by
    intro x y hxy
    have he := ((fromEdgeSet_adj _).mp hxy).1
    rcases Sym2.eq_iff.mp (Set.mem_singleton_iff.mp he) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact h
    · exact h.symm)
  have hA := hT.isAcyclic.anti he
  exact ((isAcyclic_sup_fromEdgeSet_iff.mp hA).2 (ConnectedComponent.exact hcomp)).resolve_left h.ne

/-- Math Workspace anchor: h-406b2b5d6ddb61ad -/
theorem tree_cross_edge_unique {F T : SimpleGraph V} (hFT : F≤T) (hT : T.IsTree)
    {a b c d : V} (hab : T.Adj a b) (hcd : T.Adj c d)
    (hne : F.connectedComponentMk a≠F.connectedComponentMk b)
    (ha : F.connectedComponentMk a=F.connectedComponentMk c)
    (hb : F.connectedComponentMk b=F.connectedComponentMk d) : a=c ∧ b=d := by
  by_contra h
  have hbr := (isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic) hab
  have hF : F≤T \ fromEdgeSet {s(a,b)} := by
    intro x y hxy
    refine (sdiff_adj _ _ _ _).mpr ⟨hFT hxy,?_⟩
    intro hh
    have he := ((fromEdgeSet_adj _).mp hh).1
    rcases Sym2.eq_iff.mp (Set.mem_singleton_iff.mp he) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact hne (ConnectedComponent.sound hxy.reachable)
    · exact hne (ConnectedComponent.sound hxy.reachable.symm)
  have he : (T \ fromEdgeSet {s(a,b)}).Adj c d := by
    refine (sdiff_adj _ _ _ _).mpr ⟨hcd,?_⟩
    intro hh
    have he := ((fromEdgeSet_adj _).mp hh).1
    rcases Sym2.eq_iff.mp (Set.mem_singleton_iff.mp he) with ⟨hc,hd⟩|⟨hc,hd⟩
    · exact h ⟨hc.symm,hd.symm⟩
    · exact hne (ha.trans (congrArg F.connectedComponentMk hc))
  have hu := (ConnectedComponent.exact ha).mono hF
  have hv := (ConnectedComponent.exact hb.symm).mono hF
  exact (isBridge_iff.mp hbr).2 (hu.trans (he.reachable.trans hv))


/-- Math Workspace anchor: h-406b2b5d6ddb61ad -/
def ForestCompletion (F : SimpleGraph V) := {T : LabelledTree V // F≤T.val}

/-- Math Workspace anchor: h-406b2b5d6ddb61ad -/
def EndpointChoices (F : SimpleGraph V) (H : SimpleGraph F.ConnectedComponent) :=
  (i : F.ConnectedComponent) → (j : H.neighborSet i) → ↥i.supp

/-- Math Workspace anchor: h-406b2b5d6ddb61ad -/
def ForestContractionChoice (F : SimpleGraph V) :=
  Σ H : LabelledTree F.ConnectedComponent, EndpointChoices F H.val

/-- Math Workspace anchor: h-406b2b5d6ddb61ad -/
def contractionEndpoint {F : SimpleGraph V} (T : ForestCompletion F) :
    EndpointChoices F (contractForest F T.val.val) := fun _i j =>
  ⟨j.property.2.choose,(ConnectedComponent.mem_supp_iff _ _).mpr j.property.2.choose_spec.choose_spec.1⟩

/-- Math Workspace anchor: h-406b2b5d6ddb61ad -/
theorem contractionEndpoint_eq {F : SimpleGraph V} (T : ForestCompletion F)
    (i j : F.ConnectedComponent) (h : (contractForest F T.val.val).Adj i j)
    {a b : V} (ha : F.connectedComponentMk a=i) (hb : F.connectedComponentMk b=j)
    (hab : T.val.val.Adj a b) :
    (contractionEndpoint T i ⟨j,h⟩).val=a := by
  let c := h.2.choose
  let d := h.2.choose_spec.choose
  have hc := h.2.choose_spec.choose_spec.1
  have hd := h.2.choose_spec.choose_spec.2.1
  have hcd := h.2.choose_spec.choose_spec.2.2
  exact (tree_cross_edge_unique T.property T.val.property hcd hab
    (fun he => h.1 (hc.symm.trans (he.trans hd))) (hc.trans ha.symm) (hd.trans hb.symm)).1

/-- Math Workspace anchor: h-406b2b5d6ddb61ad -/
theorem contractionEndpoint_adj {F : SimpleGraph V} (T : ForestCompletion F)
    (i j : F.ConnectedComponent) (h : (contractForest F T.val.val).Adj i j) :
    T.val.val.Adj (contractionEndpoint T i ⟨j,h⟩).val
      (contractionEndpoint T j ⟨i,h.symm⟩).val := by
  obtain ⟨_,a,b,ha,hb,hab⟩ := h
  rw [contractionEndpoint_eq T i j _ ha hb hab,
    contractionEndpoint_eq T j i _ hb ha hab.symm]
  exact hab

/-- Math Workspace anchor: h-406b2b5d6ddb61ad -/
def assembleForest {F : SimpleGraph V} {H : SimpleGraph F.ConnectedComponent}
    (E : EndpointChoices F H) : SimpleGraph V where
  Adj a b := F.Adj a b ∨ ∃ (i j : F.ConnectedComponent) (h : H.Adj i j),
    (E i ⟨j,h⟩).val=a ∧ (E j ⟨i,h.symm⟩).val=b
  symm a b := by
    rintro (h|⟨i,j,h,ha,hb⟩)
    · exact Or.inl h.symm
    · exact Or.inr ⟨j,i,h.symm,hb,ha⟩
  loopless := ⟨fun a h => by
    rcases h with h|⟨i,j,h,ha,hb⟩
    · exact h.ne rfl
    · have hi := (ConnectedComponent.mem_supp_iff _ _).mp (E i ⟨j,h⟩).property
      have hj := (ConnectedComponent.mem_supp_iff _ _).mp (E j ⟨i,h.symm⟩).property
      rw [ha] at hi
      rw [hb] at hj
      exact h.ne (hi.symm.trans hj)⟩

/-- Math Workspace anchor: h-406b2b5d6ddb61ad -/
theorem forest_le_assemble {F : SimpleGraph V} {H : SimpleGraph F.ConnectedComponent}
    (E : EndpointChoices F H) : F≤assembleForest E := fun _ _ h => Or.inl h

/-- Math Workspace anchor: h-406b2b5d6ddb61ad -/
theorem assembleForest_edge {F : SimpleGraph V} {H : SimpleGraph F.ConnectedComponent}
    (E : EndpointChoices F H) {i j : F.ConnectedComponent} (h : H.Adj i j) :
    (assembleForest E).Adj (E i ⟨j,h⟩).val (E j ⟨i,h.symm⟩).val :=
  Or.inr ⟨i,j,h,rfl,rfl⟩

/-- Math Workspace anchor: h-406b2b5d6ddb61ad -/
theorem assembleForest_contract {F : SimpleGraph V} {H : SimpleGraph F.ConnectedComponent}
    (E : EndpointChoices F H) : contractForest F (assembleForest E)=H := by
  ext i j
  constructor
  · rintro ⟨hne,a,b,ha,hb,h|⟨i',j',h,hE,hE'⟩⟩
    · exact (hne (ha.symm.trans ((ConnectedComponent.sound h.reachable).trans hb))).elim
    · have hi := (ConnectedComponent.mem_supp_iff _ _).mp (E i' ⟨j',h⟩).property
      have hj := (ConnectedComponent.mem_supp_iff _ _).mp (E j' ⟨i',h.symm⟩).property
      rw [hE,ha] at hi
      rw [hE',hb] at hj
      rwa [hi,hj]
  · intro h
    exact ⟨h.ne,(E i ⟨j,h⟩).val,(E j ⟨i,h.symm⟩).val,
      (ConnectedComponent.mem_supp_iff _ _).mp (E i ⟨j,h⟩).property,
      (ConnectedComponent.mem_supp_iff _ _).mp (E j ⟨i,h.symm⟩).property,
      assembleForest_edge E h⟩

/-- Math Workspace anchor: h-406b2b5d6ddb61ad -/
theorem assembleForest_cross_unique {F : SimpleGraph V} {H : SimpleGraph F.ConnectedComponent}
    (E : EndpointChoices F H) {i j : F.ConnectedComponent} (h : H.Adj i j)
    {a b : V} (ha : F.connectedComponentMk a=i) (hb : F.connectedComponentMk b=j)
    (hab : (assembleForest E).Adj a b) :
    a=(E i ⟨j,h⟩).val ∧ b=(E j ⟨i,h.symm⟩).val := by
  rcases hab with hf|⟨i',j',h',ha',hb'⟩
  · exact (h.ne (ha.symm.trans ((ConnectedComponent.sound hf.reachable).trans hb))).elim
  · have hi := (ConnectedComponent.mem_supp_iff _ _).mp (E i' ⟨j',h'⟩).property
    have hj := (ConnectedComponent.mem_supp_iff _ _).mp (E j' ⟨i',h'.symm⟩).property
    rw [ha',ha] at hi
    rw [hb',hb] at hj
    subst i'
    subst j'
    exact ⟨ha'.symm,hb'.symm⟩

/-- Math Workspace anchor: h-406b2b5d6ddb61ad -/
theorem assembleForest_isTree {F : SimpleGraph V} (hF : F.IsAcyclic)
    {H : SimpleGraph F.ConnectedComponent} (hH : H.IsTree) (E : EndpointChoices F H) :
    (assembleForest E).IsTree := by
  have hC : (assembleForest E).Connected := contractForest_connected_back (forest_le_assemble E)
    (by rw [assembleForest_contract E]; exact hH.connected)
  obtain ⟨T,hFT,hTE,hT⟩ := hC.exists_isTree_le_of_le_of_isAcyclic (forest_le_assemble E) hF
  have hc : contractForest F T ≤ H := by
    rw [←assembleForest_contract E]
    exact contractForest_mono F hTE
  have heq : contractForest F T=H :=
    le_antisymm hc ((isTree_iff_minimal_connected.mp hH).2 (contractForest_connected hT.connected) hc)
  have heT : assembleForest E≤T := by
    intro a b hab
    rcases hab with hf|⟨i,j,h,ha,hb⟩
    · exact hFT hf
    · have h' : (contractForest F T).Adj i j := heq.symm ▸ h
      obtain ⟨_,c,d,hc,hd,hcd⟩ := h'
      have he := assembleForest_cross_unique E h hc hd (hTE hcd)
      rw [ha,hb] at he
      rwa [←he.1,←he.2]
  exact (le_antisymm hTE heT) ▸ hT

/-- Math Workspace anchor: h-406b2b5d6ddb61ad -/
def forestChoiceToCompletion {F : SimpleGraph V} (hF : F.IsAcyclic) (X : ForestContractionChoice F) :
    ForestCompletion F :=
  ⟨⟨assembleForest X.2,assembleForest_isTree hF X.1.property X.2⟩,forest_le_assemble X.2⟩

/-- Math Workspace anchor: h-406b2b5d6ddb61ad -/
theorem forestChoiceToCompletion_injective {F : SimpleGraph V} (hF : F.IsAcyclic) :
    Function.Injective (forestChoiceToCompletion hF) := by
  intro X Y h
  have hE : assembleForest X.2=assembleForest Y.2 :=
    congrArg (fun T : ForestCompletion F => T.val.val) h
  have hH : X.1=Y.1 := by
    apply Subtype.ext
    rw [←assembleForest_contract X.2,←assembleForest_contract Y.2,hE]
  rcases X with ⟨H,E⟩
  rcases Y with ⟨K,D⟩
  change H=K at hH
  subst K
  apply congrArg (fun R : EndpointChoices F H.val => (⟨H,R⟩ : ForestContractionChoice F))
  funext i j
  apply Subtype.ext
  have ha : F.connectedComponentMk (E i j).val=i :=
    (ConnectedComponent.mem_supp_iff _ _).mp (E i j).property
  have hb : F.connectedComponentMk (E j.val ⟨i,j.property.symm⟩).val=j.val :=
    (ConnectedComponent.mem_supp_iff _ _).mp (E j.val ⟨i,j.property.symm⟩).property
  have hAdj := assembleForest_edge E j.property
  rw [hE] at hAdj
  exact (assembleForest_cross_unique D j.property ha hb hAdj).1

/-- Math Workspace anchor: h-406b2b5d6ddb61ad -/
theorem forestChoiceToCompletion_surjective {F : SimpleGraph V} (hF : F.IsAcyclic) :
    Function.Surjective (forestChoiceToCompletion hF) := by
  intro T
  let H : LabelledTree F.ConnectedComponent :=
    ⟨contractForest F T.val.val,contractForest_isTree T.property T.val.property⟩
  refine ⟨⟨H,contractionEndpoint T⟩,?_⟩
  apply Subtype.ext
  apply Subtype.ext
  ext a b
  change (assembleForest (contractionEndpoint T)).Adj a b ↔ T.val.val.Adj a b
  constructor
  · rintro (h|⟨i,j,h,ha,hb⟩)
    · exact T.property h
    · rw [←ha,←hb]
      exact contractionEndpoint_adj T i j h
  · intro h
    by_cases he : F.connectedComponentMk a=F.connectedComponentMk b
    · exact Or.inl (tree_inside_component_edge T.property T.val.property h he)
    · let i := F.connectedComponentMk a
      let j := F.connectedComponentMk b
      have hij : (contractForest F T.val.val).Adj i j := ⟨he,a,b,rfl,rfl,h⟩
      exact Or.inr ⟨i,j,hij,contractionEndpoint_eq T i j hij rfl rfl h,
        contractionEndpoint_eq T j i hij.symm rfl rfl h.symm⟩

/-- Math Workspace anchor: h-406b2b5d6ddb61ad -/
def forestCompletionEquiv {F : SimpleGraph V} (hF : F.IsAcyclic) :
    ForestCompletion F ≃ ForestContractionChoice F :=
  (Equiv.ofBijective (forestChoiceToCompletion hF)
    ⟨forestChoiceToCompletion_injective hF,forestChoiceToCompletion_surjective hF⟩).symm


/-- Math Workspace anchor: h-406b2b5d6ddb61ad -/
def componentSize {F : SimpleGraph V} (i : F.ConnectedComponent) : ℕ := Nat.card ↥i.supp

/-- Math Workspace anchor: h-406b2b5d6ddb61ad -/
@[implicit_reducible] def forestComponentFintype (F : SimpleGraph V) [Finite V] :
    Fintype F.ConnectedComponent := Fintype.ofFinite _

attribute [local instance] forestComponentFintype

/-- Math Workspace anchor: h-406b2b5d6ddb61ad -/
@[implicit_reducible] def forestComponentSupportFintype {F : SimpleGraph V} [Finite V]
    (i : F.ConnectedComponent) : Fintype ↥i.supp := Fintype.ofFinite _

attribute [local instance] forestComponentSupportFintype

/-- Math Workspace anchor: h-406b2b5d6ddb61ad -/
@[implicit_reducible] def contractionTreeFintype {F : SimpleGraph V} [Finite V] :
    Fintype (LabelledTree F.ConnectedComponent) :=
  @Fintype.ofFinite _ (labelledTree_finite _)

attribute [local instance] contractionTreeFintype pruferFintype

/-- Math Workspace anchor: h-406b2b5d6ddb61ad -/
def componentVertexEquiv (F : SimpleGraph V) : V ≃ (Σ i : F.ConnectedComponent, ↥i.supp) :=
  (Equiv.sigmaFiberEquiv F.connectedComponentMk).symm.trans (Equiv.sigmaCongrRight (fun i =>
    Equiv.subtypeEquiv (Equiv.refl V) (fun v => (ConnectedComponent.mem_supp_iff i v).symm)))

/-- Math Workspace anchor: h-406b2b5d6ddb61ad -/
theorem componentSize_sum (F : SimpleGraph V) [Finite V] :
    ∑ i : F.ConnectedComponent, componentSize i=Nat.card V := by
  rw [Nat.card_congr (componentVertexEquiv F),Nat.card_eq_fintype_card,Fintype.card_sigma]
  simp [componentSize,Nat.card_eq_fintype_card]

/-- Math Workspace anchor: h-406b2b5d6ddb61ad -/
theorem componentSize_pos {F : SimpleGraph V} [Finite V] (i : F.ConnectedComponent) :
    0<componentSize i := by
  obtain ⟨a,ha⟩ := i.nonempty_supp
  letI : Nonempty ↥i.supp := ⟨⟨a,ha⟩⟩
  exact Nat.card_pos

/-- Math Workspace anchor: h-406b2b5d6ddb61ad -/
def forestComponentCount (F : SimpleGraph V) : ℕ := Nat.card F.ConnectedComponent

/-- Math Workspace anchor: h-406b2b5d6ddb61ad -/
def forestComponentProduct (F : SimpleGraph V) [Finite V] : ℕ :=
  ∏ i : F.ConnectedComponent, componentSize i

/-- Math Workspace anchor: h-406b2b5d6ddb61ad -/
theorem endpointChoices_card {F : SimpleGraph V} [Finite V] (H : SimpleGraph F.ConnectedComponent) :
    Nat.card (EndpointChoices F H)=∏ i : F.ConnectedComponent, componentSize i ^ H.degree i := by
  unfold EndpointChoices
  rw [Nat.card_eq_fintype_card,Fintype.card_pi]
  apply Finset.prod_congr rfl
  intro i _
  rw [Fintype.card_fun,card_neighborSet_eq_degree]
  exact congrArg (fun x => x^H.degree i) (Nat.card_eq_fintype_card (α:=↥i.supp)).symm

/-- Math Workspace anchor: h-406b2b5d6ddb61ad -/
theorem forestCompletion_card_sum {F : SimpleGraph V} [Finite V] (hF : F.IsAcyclic) :
    Nat.card (ForestCompletion F)=
      ∑ H : LabelledTree F.ConnectedComponent, ∏ i : F.ConnectedComponent, componentSize i ^ H.val.degree i := by
  rw [Nat.card_congr (forestCompletionEquiv hF)]
  unfold ForestContractionChoice
  letI (H : LabelledTree F.ConnectedComponent) : Fintype (EndpointChoices F H.val) := by
    unfold EndpointChoices
    infer_instance
  rw [Nat.card_eq_fintype_card,Fintype.card_sigma]
  apply Finset.sum_congr rfl
  intro H _
  rw [←Nat.card_eq_fintype_card,endpointChoices_card]

/-- Math Workspace anchor: h-406b2b5d6ddb61ad -/
theorem prufer_full_degree_sum (n : ℕ) (hn : 2≤n) (x : Fin n → ℕ) :
    ∑ t : LabelledTree (Fin n), ∏ v : Fin n, x v^(t.val.degree v) =
      (∏ v : Fin n, x v)*(∑ v : Fin n, x v)^(n-2) := by
  have h (t : LabelledTree (Fin n)) :
      (∏ v : Fin n, x v^(t.val.degree v))=
      (∏ v : Fin n, x v)*(∏ v : Fin n, x v^(t.val.degree v-1)) := by
    rw [←Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro v _
    rw [←pow_succ']
    congr 1
    have hp := prufer_actualDegree_pos n hn t v
    omega
  simp_rw [h,←Finset.mul_sum,prufer_weighted_identity n hn x]

/-- Math Workspace anchor: h-406b2b5d6ddb61ad -/
theorem labelledTree_relabel_degree {U W : Type} [Fintype U] [Fintype W]
    (e : U ≃ W) (T : LabelledTree U) (i : U) :
    (labelledTree_relabel e T).val.degree (e i)=T.val.degree i := by
  let f : ↥(T.val.neighborSet i) ≃ ↥((labelledTree_relabel e T).val.neighborSet (e i)) :=
    Equiv.subtypeEquiv e (by intro j; change T.val.Adj i j ↔ T.val.Adj (e.symm (e i)) (e.symm (e j)); simp)
  rw [←card_neighborSet_eq_degree,←card_neighborSet_eq_degree]
  exact (Fintype.card_congr f).symm

/-- Math Workspace anchor: h-406b2b5d6ddb61ad -/
theorem forestCompletion_count {F : SimpleGraph V} [Finite V] (hF : F.IsAcyclic)
    (hc : 2≤forestComponentCount F) :
    Nat.card (ForestCompletion F) =
      (Nat.card V)^(forestComponentCount F-2)*forestComponentProduct F := by
  let n := Fintype.card F.ConnectedComponent
  let e : F.ConnectedComponent ≃ Fin n := Fintype.equivFin _
  let x : Fin n → ℕ := fun i => componentSize (e.symm i)
  have hn : n=forestComponentCount F := Nat.card_eq_fintype_card.symm
  have h2 : 2≤n := hn.symm ▸ hc
  have hprod (T : LabelledTree F.ConnectedComponent) :
      (∏ i : F.ConnectedComponent, componentSize i ^ T.val.degree i)=
      ∏ j : Fin n, x j ^ (labelledTree_relabel e T).val.degree j := by
    calc
      _ = ∏ i : F.ConnectedComponent, x (e i) ^ (labelledTree_relabel e T).val.degree (e i) := by
        apply Finset.prod_congr rfl
        intro i _
        rw [labelledTree_relabel_degree]
        simp [x]
      _ = _ := e.prod_comp (fun j : Fin n => x j ^ (labelledTree_relabel e T).val.degree j)
  rw [forestCompletion_card_sum hF]
  simp_rw [hprod]
  rw [(labelledTree_relabel e).sum_comp (fun T : LabelledTree (Fin n) => ∏ j : Fin n, x j ^ T.val.degree j),
    prufer_full_degree_sum n h2 x]
  have hs : ∑ i : Fin n, x i=Nat.card V := by
    rw [e.symm.sum_comp (fun i => componentSize i),componentSize_sum]
  have hp : ∏ i : Fin n, x i=forestComponentProduct F :=
    e.symm.prod_comp (fun i => componentSize i)
  rw [hs,hp,hn,mul_comm]

/-- Math Workspace anchor: h-406b2b5d6ddb61ad -/
theorem forestCompletion_connected_unique {F : SimpleGraph V} (hF : F.IsTree) (T : ForestCompletion F) :
    T.val.val=F := by
  exact le_antisymm ((isTree_iff_minimal_connected.mp T.val.property).2 hF.connected T.property) T.property

/-- Math Workspace anchor: h-406b2b5d6ddb61ad -/
theorem forestOneComponent_isTree {F : SimpleGraph V} [Finite V] (hF : F.IsAcyclic)
    (hc : forestComponentCount F=1) : F.IsTree := by
  have hpos : 0<Nat.card F.ConnectedComponent := by
    change 0<forestComponentCount F
    rw [hc]; decide
  letI : Nonempty F.ConnectedComponent := Nat.card_pos_iff.mp hpos |>.1
  obtain ⟨i⟩ := (inferInstance : Nonempty F.ConnectedComponent)
  obtain ⟨a,_⟩ := i.exists_rep
  letI : Nonempty V := ⟨a⟩
  have hsub : Subsingleton F.ConnectedComponent := Fintype.card_le_one_iff_subsingleton.mp (by
    rw [←Nat.card_eq_fintype_card]
    change forestComponentCount F≤1
    rw [hc])
  exact ⟨Connected.mk (fun a b => ConnectedComponent.exact (hsub.elim _ _)),hF⟩

/-- Math Workspace anchor: h-406b2b5d6ddb61ad -/
theorem forestCompletion_one_component {F : SimpleGraph V} [Finite V] (hF : F.IsAcyclic)
    (hc : forestComponentCount F=1) : Nat.card (ForestCompletion F)=1 := by
  have htree := forestOneComponent_isTree hF hc
  letI : Unique (ForestCompletion F) := ⟨⟨⟨⟨F,htree⟩,le_rfl⟩⟩,
    fun T => Subtype.ext (Subtype.ext (forestCompletion_connected_unique htree T))⟩
  exact Nat.card_unique

/-- Math Workspace anchor: h-406b2b5d6ddb61ad -/
theorem forestCompletion_cyclic {F : SimpleGraph V} (hF : ¬F.IsAcyclic) :
    IsEmpty (ForestCompletion F) :=
  ⟨fun T => hF (T.val.property.isAcyclic.anti T.property)⟩

/-- Math Workspace anchor: h-406b2b5d6ddb61ad -/
theorem forestCompletion_cyclic_count {F : SimpleGraph V} (hF : ¬F.IsAcyclic) :
    Nat.card (ForestCompletion F)=0 := by
  letI := forestCompletion_cyclic hF
  exact Nat.card_eq_zero.mpr (Or.inl inferInstance)


/-- Math Workspace anchor: h-406b2b5d6ddb61ad -/
def ForestExtraEdges {F : SimpleGraph V} (T : ForestCompletion F) :=
  {e : Sym2 V // e∈T.val.val.edgeSet ∧ e∉F.edgeSet}

/-- Math Workspace anchor: h-406b2b5d6ddb61ad -/
theorem forestExtraEdge_iff {F : SimpleGraph V} (T : ForestCompletion F) {a b : V} :
    s(a,b)∈T.val.val.edgeSet ∧ s(a,b)∉F.edgeSet ↔
      T.val.val.Adj a b ∧ F.connectedComponentMk a≠F.connectedComponentMk b := by
  change (T.val.val.Adj a b ∧ ¬F.Adj a b) ↔ _
  constructor
  · rintro ⟨hab,hf⟩
    exact ⟨hab,fun h => hf (tree_inside_component_edge T.property T.val.property hab h)⟩
  · rintro ⟨hab,hne⟩
    exact ⟨hab,fun hf => hne (ConnectedComponent.sound hf.reachable)⟩

/-- Math Workspace anchor: h-406b2b5d6ddb61ad -/
theorem contract_extraEdge_mem {F : SimpleGraph V} (T : ForestCompletion F) (e : Sym2 V)
    (he : e∈T.val.val.edgeSet ∧ e∉F.edgeSet) :
    Sym2.map F.connectedComponentMk e∈(contractForest F T.val.val).edgeSet := by
  revert he
  induction e using Sym2.inductionOn with
  | _ a b =>
    intro h
    obtain ⟨hab,hne⟩ := (forestExtraEdge_iff T).mp h
    exact ⟨hne,a,b,rfl,rfl,hab⟩

/-- Math Workspace anchor: h-406b2b5d6ddb61ad -/
def contractExtraEdgeMap {F : SimpleGraph V} (T : ForestCompletion F) :
    ForestExtraEdges T → (contractForest F T.val.val).edgeSet :=
  fun e => ⟨Sym2.map F.connectedComponentMk e.val,contract_extraEdge_mem T e.val e.property⟩

/-- Math Workspace anchor: h-406b2b5d6ddb61ad -/
theorem contractExtraEdge_injective {F : SimpleGraph V} (T : ForestCompletion F) :
    Function.Injective (contractExtraEdgeMap T) := by
  rintro ⟨e,he⟩ ⟨f,hf⟩ h
  have hh := congrArg Subtype.val h
  change Sym2.map F.connectedComponentMk e = Sym2.map F.connectedComponentMk f at hh
  apply Subtype.ext
  change e=f
  clear h
  revert he hf hh
  induction e using Sym2.inductionOn with
  | _ a b =>
    induction f using Sym2.inductionOn with
    | _ c d =>
      intro he hf hh
      obtain ⟨hab,habne⟩ := (forestExtraEdge_iff T).mp he
      obtain ⟨hcd,_⟩ := (forestExtraEdge_iff T).mp hf
      rw [Sym2.map_mk,Sym2.map_mk] at hh
      rcases Sym2.eq_iff.mp hh with ⟨hac,hbd⟩|⟨had,hbc⟩
      · exact Sym2.eq_iff.mpr (Or.inl (tree_cross_edge_unique T.property T.val.property hab hcd habne hac hbd))
      · exact Sym2.eq_iff.mpr (Or.inr (tree_cross_edge_unique T.property T.val.property hab hcd.symm habne had hbc))

/-- Math Workspace anchor: h-406b2b5d6ddb61ad -/
theorem contractExtraEdge_surjective {F : SimpleGraph V} (T : ForestCompletion F) :
    Function.Surjective (contractExtraEdgeMap T) := by
  rintro ⟨e,he⟩
  revert he
  induction e using Sym2.inductionOn with
  | _ i j =>
    intro h
    obtain ⟨hne,a,b,ha,hb,hab⟩ := h
    have hcross : F.connectedComponentMk a≠F.connectedComponentMk b := fun h => hne (ha.symm.trans (h.trans hb))
    refine ⟨⟨s(a,b),(forestExtraEdge_iff T).mpr ⟨hab,hcross⟩⟩,?_⟩
    apply Subtype.ext
    change Sym2.map F.connectedComponentMk s(a,b)=s(i,j)
    simp only [Sym2.map_mk,ha,hb]

/-- Math Workspace anchor: h-406b2b5d6ddb61ad -/
def contractExtraEdgeEquiv {F : SimpleGraph V} (T : ForestCompletion F) :
    ForestExtraEdges T ≃ (contractForest F T.val.val).edgeSet :=
  Equiv.ofBijective (contractExtraEdgeMap T) ⟨contractExtraEdge_injective T,contractExtraEdge_surjective T⟩

/-- Math Workspace anchor: h-406b2b5d6ddb61ad -/
theorem forestExtraEdge_count {F : SimpleGraph V} [Finite V] (T : ForestCompletion F) :
    Nat.card (ForestExtraEdges T)+1=forestComponentCount F := by
  rw [Nat.card_congr (contractExtraEdgeEquiv T)]
  exact (isTree_iff_connected_and_card.mp (contractForest_isTree T.property T.val.property)).2

/-- Math Workspace anchor: h-406b2b5d6ddb61ad -/
theorem forestExtraEdge_count_sub {F : SimpleGraph V} [Finite V] (T : ForestCompletion F) :
    Nat.card (ForestExtraEdges T)=forestComponentCount F-1 := by
  have h := forestExtraEdge_count T
  omega

/-- Math Workspace anchor: h-406b2b5d6ddb61ad -/
theorem forestEdge_count_of_completion {F : SimpleGraph V} [Finite V] (T : ForestCompletion F) :
    Nat.card F.edgeSet + forestComponentCount F = Nat.card V := by
  have hT := (isTree_iff_connected_and_card.mp T.val.property).2
  have hE := forestExtraEdge_count T
  have hS : Nat.card (ForestExtraEdges T) + Nat.card F.edgeSet = Nat.card T.val.val.edgeSet :=
    Set.ncard_diff_add_ncard_of_subset (edgeSet_mono T.property)
  omega

/-- Math Workspace anchor: h-406b2b5d6ddb61ad -/
theorem forestEdge_count {F : SimpleGraph V} [Finite V] [Nonempty V] (hF : F.IsAcyclic) :
    Nat.card F.edgeSet + forestComponentCount F = Nat.card V := by
  obtain ⟨T,hFT,_,hT⟩ := (connected_top (V:=V)).exists_isTree_le_of_le_of_isAcyclic (show F≤⊤ from le_top) hF
  exact forestEdge_count_of_completion (⟨⟨T,hT⟩,hFT⟩ : ForestCompletion F)

/-- Math Workspace anchor: h-406b2b5d6ddb61ad -/
theorem forestEdge_count_sub {F : SimpleGraph V} [Finite V] [Nonempty V] (hF : F.IsAcyclic) :
    Nat.card F.edgeSet=Nat.card V-forestComponentCount F := by
  have h := forestEdge_count hF
  omega

/-- Math Workspace anchor: h-406b2b5d6ddb61ad -/
theorem forestCompletion_count_fin (n : ℕ) (F : SimpleGraph (Fin n)) (hF : F.IsAcyclic)
    (hc : 2≤forestComponentCount F) :
    Nat.card (ForestCompletion F)=n^(forestComponentCount F-2)*forestComponentProduct F := by
  rw [forestCompletion_count hF hc,Nat.card_fin]

end
end MathLibrary.AnalyticCombinatorics
