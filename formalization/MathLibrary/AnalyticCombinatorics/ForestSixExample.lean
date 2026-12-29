import MathLibrary.AnalyticCombinatorics.ForestEdgeEvents

namespace MathLibrary.AnalyticCombinatorics
open Finset SimpleGraph
open scoped Classical
noncomputable section
attribute [local instance] forestComponentFintype forestComponentSupportFintype contractionTreeFintype

/-- Math Workspace anchor: h-5dbb397fef74b18e -/
def sixPrescribedForest : SimpleGraph (Fin 6) := edge 0 1 ⊔ edge 1 2 ⊔ edge 3 4

/-- Math Workspace anchor: h-5dbb397fef74b18e -/
theorem sixPrescribed_edgeSet :
    sixPrescribedForest.edgeSet=({s((0 : Fin 6),1),s(1,2),s(3,4)} : Set (Sym2 (Fin 6))) := by
  unfold sixPrescribedForest
  rw [edgeSet_sup,edgeSet_sup,edge_edgeSet_of_ne (by decide),edge_edgeSet_of_ne (by decide),
    edge_edgeSet_of_ne (by decide)]
  ext e
  simp only [Set.mem_union,Set.mem_singleton_iff,Set.mem_insert_iff]
  tauto

/-- Math Workspace anchor: h-5dbb397fef74b18e -/
def sixRep (v : Fin 6) : Fin 6 :=
  if v=1 ∨ v=2 then 0 else if v=4 then 3 else v

/-- Math Workspace anchor: h-5dbb397fef74b18e -/
theorem sixRep_adj (u v : Fin 6) (h : sixPrescribedForest.Adj u v) : sixRep u=sixRep v := by
  rcases h with (h|h)|h
  · rcases (edge_adj _ _ _ _).mp h |>.1 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide
  · rcases (edge_adj _ _ _ _).mp h |>.1 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide
  · rcases (edge_adj _ _ _ _).mp h |>.1 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide

/-- Math Workspace anchor: h-5dbb397fef74b18e -/
theorem sixRep_reachable (v : Fin 6) : sixPrescribedForest.Reachable v (sixRep v) := by
  have h10 : sixPrescribedForest.Adj 1 0 :=
    Or.inl (Or.inl ((edge_adj 0 1 1 0).mpr ⟨Or.inr ⟨rfl,rfl⟩,by decide⟩))
  have h21 : sixPrescribedForest.Adj 2 1 :=
    Or.inl (Or.inr ((edge_adj 1 2 2 1).mpr ⟨Or.inr ⟨rfl,rfl⟩,by decide⟩))
  have h43 : sixPrescribedForest.Adj 4 3 :=
    Or.inr ((edge_adj 3 4 4 3).mpr ⟨Or.inr ⟨rfl,rfl⟩,by decide⟩)
  fin_cases v
  · exact Reachable.rfl
  · exact h10.reachable
  · exact h21.reachable.trans h10.reachable
  · exact Reachable.rfl
  · exact h43.reachable
  · exact Reachable.rfl

/-- Math Workspace anchor: h-5dbb397fef74b18e -/
theorem sixPrescribedForest_acyclic : sixPrescribedForest.IsAcyclic := by
  unfold sixPrescribedForest
  apply (adjacentEdges_acyclic (a:=(0 : Fin 6)) (b:=1) (c:=2) (by decide) (by decide)
    (by decide)).isAcyclic_sup_fromEdgeSet_of_not_reachable
  intro h
  have hh := (representative_reachable (adjacentEdgeRep (0 : Fin 6) 1 2)
    (adjacentEdges_rep_adj (by decide) (by decide)) (adjacentEdges_rep_reach (by decide) (by decide)) 3 4).mp h
  exact (by decide : adjacentEdgeRep (0 : Fin 6) 1 2 3≠adjacentEdgeRep 0 1 2 4) hh

/-- Math Workspace anchor: h-5dbb397fef74b18e -/
abbrev SixComponents := sixPrescribedForest.ConnectedComponent

/-- Math Workspace anchor: h-5dbb397fef74b18e -/
def sixC0 : SixComponents := sixPrescribedForest.connectedComponentMk 0

/-- Math Workspace anchor: h-5dbb397fef74b18e -/
def sixC3 : SixComponents := sixPrescribedForest.connectedComponentMk 3

/-- Math Workspace anchor: h-5dbb397fef74b18e -/
def sixC5 : SixComponents := sixPrescribedForest.connectedComponentMk 5

/-- Math Workspace anchor: h-5dbb397fef74b18e -/
theorem sixComponent_03 : sixC0≠sixC3 := by
  intro h
  exact (by decide : sixRep 0≠sixRep 3) ((representative_component_eq sixRep sixRep_adj sixRep_reachable 0 3).mp h)

/-- Math Workspace anchor: h-5dbb397fef74b18e -/
theorem sixComponent_05 : sixC0≠sixC5 := by
  intro h
  exact (by decide : sixRep 0≠sixRep 5) ((representative_component_eq sixRep sixRep_adj sixRep_reachable 0 5).mp h)

/-- Math Workspace anchor: h-5dbb397fef74b18e -/
theorem sixComponent_35 : sixC3≠sixC5 := by
  intro h
  exact (by decide : sixRep 3≠sixRep 5) ((representative_component_eq sixRep sixRep_adj sixRep_reachable 3 5).mp h)

/-- Math Workspace anchor: h-5dbb397fef74b18e -/
theorem sixComponent_cases (i : SixComponents) : i=sixC0 ∨ i=sixC3 ∨ i=sixC5 := by
  obtain ⟨v,rfl⟩ := i.exists_rep
  have h := ConnectedComponent.sound (sixRep_reachable v)
  have hr : sixRep v=0 ∨ sixRep v=3 ∨ sixRep v=5 := by
    fin_cases v <;> decide
  rcases hr with hr|hr|hr
  · exact Or.inl (h.trans (congrArg sixPrescribedForest.connectedComponentMk hr))
  · exact Or.inr (Or.inl (h.trans (congrArg sixPrescribedForest.connectedComponentMk hr)))
  · exact Or.inr (Or.inr (h.trans (congrArg sixPrescribedForest.connectedComponentMk hr)))

/-- Math Workspace anchor: h-5dbb397fef74b18e -/
theorem sixC0_size : componentSize sixC0=3 := by
  unfold sixC0
  rw [representative_size sixRep sixRep_adj sixRep_reachable 0 {0,1,2}]
  · decide
  · intro v
    fin_cases v <;> decide

/-- Math Workspace anchor: h-5dbb397fef74b18e -/
theorem sixC3_size : componentSize sixC3=2 := by
  unfold sixC3
  rw [representative_size sixRep sixRep_adj sixRep_reachable 3 {3,4}]
  · decide
  · intro v
    fin_cases v <;> decide

/-- Math Workspace anchor: h-5dbb397fef74b18e -/
theorem sixC5_size : componentSize sixC5=1 := by
  unfold sixC5
  rw [representative_size sixRep sixRep_adj sixRep_reachable 5 {5}]
  · decide
  · intro v
    fin_cases v <;> decide

/-- Math Workspace anchor: h-5dbb397fef74b18e -/
theorem sixComponent_univ : (univ : Finset SixComponents)={sixC0,sixC3,sixC5} := by
  ext i
  simp only [mem_univ,mem_insert,mem_singleton,true_iff]
  exact sixComponent_cases i

/-- Math Workspace anchor: h-5dbb397fef74b18e -/
theorem sixComponents_card : Fintype.card SixComponents=3 := by
  rw [←card_univ,sixComponent_univ]
  simp [sixComponent_03,sixComponent_05,sixComponent_35]

/-- Math Workspace anchor: h-5dbb397fef74b18e -/
theorem sixComponents_count : forestComponentCount sixPrescribedForest=3 := by
  unfold forestComponentCount
  rw [Nat.card_eq_fintype_card,sixComponents_card]

/-- Math Workspace anchor: h-5dbb397fef74b18e -/
theorem sixComponents_product : forestComponentProduct sixPrescribedForest=6 := by
  unfold forestComponentProduct
  change (∏ i : SixComponents, componentSize i)=6
  rw [sixComponent_univ,prod_insert (by simp [sixComponent_03,sixComponent_05]),
    prod_insert (notMem_singleton.mpr sixComponent_35),prod_singleton,sixC0_size,sixC3_size,sixC5_size]
  decide

/-- Math Workspace anchor: h-5dbb397fef74b18e -/
theorem sixPrescribed_completion_count_formula :
    Nat.card (ForestCompletion sixPrescribedForest)=36 := by
  rw [forestCompletion_count_fin 6 sixPrescribedForest sixPrescribedForest_acyclic (by rw [sixComponents_count]; decide),
    sixComponents_count,sixComponents_product]
  decide


section ThreeLabels
variable {U : Type} [Fintype U] [DecidableEq U]

/-- Math Workspace anchor: h-5dbb397fef74b18e -/
theorem threeLabel_other_pair (hU : Fintype.card U=3) (i : U) :
    ∃ j k : U, j≠k ∧ j≠i ∧ k≠i ∧ (univ : Finset U).erase i={j,k} := by
  have hc : ((univ : Finset U).erase i).card=2 := by rw [card_erase_of_mem (mem_univ i),card_univ,hU]
  obtain ⟨j,k,hjk,hpair⟩ := card_eq_two.mp hc
  have hj : j∈(univ : Finset U).erase i := by rw [hpair]; simp
  have hk : k∈(univ : Finset U).erase i := by rw [hpair]; simp
  exact ⟨j,k,hjk,(mem_erase.mp hj).1,(mem_erase.mp hk).1,hpair⟩

/-- Math Workspace anchor: h-5dbb397fef74b18e -/
theorem threeLabel_center_neighbors (hU : Fintype.card U=3) (T : LabelledTree U) (i : U)
    (hi : T.val.degree i=2) : T.val.neighborFinset i=(univ : Finset U).erase i := by
  have hs : T.val.neighborFinset i ⊆ (univ : Finset U).erase i := by
    intro j hj
    exact mem_erase.mpr ⟨(mem_neighborFinset T.val i j |>.mp hj).ne.symm,mem_univ _⟩
  apply eq_of_subset_of_card_le hs
  rw [card_erase_of_mem (mem_univ _),card_univ,hU,card_neighborFinset_eq_degree,hi]

/-- Math Workspace anchor: h-5dbb397fef74b18e -/
theorem threeLabel_center_count (hU : Fintype.card U=3) (i : U) :
    Nat.card {T : LabelledTree U // T.val.degree i=2}=1 := by
  obtain ⟨j,k,hjk,hji,hki,hpair⟩ := threeLabel_other_pair hU i
  let H := edge j i ⊔ edge i k
  have hAdj (v : U) (hv : v≠i) : H.Adj i v := by
    have hm : v∈(univ : Finset U).erase i := mem_erase.mpr ⟨hv,mem_univ _⟩
    rw [hpair] at hm
    rcases mem_insert.mp hm with he|hm
    · rw [he]
      exact Or.inl ((edge_adj j i i j).mpr ⟨Or.inr ⟨rfl,rfl⟩,hji.symm⟩)
    · rw [mem_singleton.mp hm]
      exact Or.inr ((edge_adj i k i k).mpr ⟨Or.inl ⟨rfl,rfl⟩,hki.symm⟩)
  letI : Nonempty U := ⟨i⟩
  have hReach (v : U) : H.Reachable i v := by
    by_cases he : v=i
    · subst v; exact Reachable.rfl
    · exact (hAdj v he).reachable
  have hH : H.IsTree := ⟨Connected.mk (fun a b => (hReach a).symm.trans (hReach b)),
    adjacentEdges_acyclic hji hjk hki.symm⟩
  let t : LabelledTree U := ⟨H,hH⟩
  letI : DecidableRel t.val.Adj := fun a b => Classical.propDecidable (t.val.Adj a b)
  have hN : t.val.neighborFinset i=(univ : Finset U).erase i := by
    ext v
    rw [mem_neighborFinset,mem_erase]
    exact ⟨fun h => ⟨h.ne.symm,mem_univ _⟩,fun h => hAdj v h.1⟩
  have hdeg : t.val.degree i=2 := by
    rw [←card_neighborFinset_eq_degree,hN,card_erase_of_mem (mem_univ _),card_univ,hU]
  let D : {T : LabelledTree U // T.val.degree i=2} := ⟨t,hdeg⟩
  letI : Unique {T : LabelledTree U // T.val.degree i=2} := ⟨⟨D⟩,?_⟩
  · exact Nat.card_unique
  · intro T
    apply Subtype.ext
    apply Subtype.ext
    have hN' := threeLabel_center_neighbors hU T.val i T.property
    have hji' : T.val.val.Adj i j := (mem_neighborFinset T.val.val i j).mp (by
      rw [hN']; exact mem_erase.mpr ⟨hji,mem_univ _⟩)
    have hki' : T.val.val.Adj i k := (mem_neighborFinset T.val.val i k).mp (by
      rw [hN']; exact mem_erase.mpr ⟨hki,mem_univ _⟩)
    have hHT : H≤T.val.val := sup_le ((edge_le_iff T.val.val).mpr (Or.inr hji'.symm)) ((edge_le_iff T.val.val).mpr (Or.inr hki'))
    exact le_antisymm ((isTree_iff_minimal_connected.mp T.val.property).2 hH.connected hHT) hHT

/-- Math Workspace anchor: h-5dbb397fef74b18e -/
theorem threeLabel_degree_pos (hU : Fintype.card U=3) (T : LabelledTree U) (i : U) :
    0<T.val.degree i := by
  obtain ⟨j,_,_,hji,_,_⟩ := threeLabel_other_pair hU i
  obtain ⟨v,hv⟩ := (T.property.connected i j).nonempty_neighborSet_left hji.symm
  exact (degree_pos_iff_exists_adj T.val i).mpr ⟨v,hv⟩

omit [DecidableEq U] in
/-- Math Workspace anchor: h-5dbb397fef74b18e -/
theorem threeLabel_degree_le_two (hU : Fintype.card U=3) (T : LabelledTree U) (i : U) :
    T.val.degree i≤2 := by
  have h := T.val.degree_lt_card_verts i
  omega

omit [DecidableEq U] in
/-- Math Workspace anchor: h-5dbb397fef74b18e -/
theorem threeLabel_degree_sum (hU : Fintype.card U=3) (T : LabelledTree U) :
    ∑ i : U, T.val.degree i=4 := by
  letI : DecidableRel T.val.Adj := fun a b => Classical.propDecidable (T.val.Adj a b)
  have hE := (isTree_iff_connected_and_card.mp T.property).2
  rw [Nat.card_eq_fintype_card (α:=T.val.edgeSet),Nat.card_eq_fintype_card (α:=U),hU] at hE
  rw [T.val.sum_degrees_eq_twice_card_edges,edgeFinset_card]
  omega

end ThreeLabels

/-- Math Workspace anchor: h-5dbb397fef74b18e -/
def SixCenterTrees (i : SixComponents) := {H : LabelledTree SixComponents // H.val.degree i=2}

/-- Math Workspace anchor: h-5dbb397fef74b18e -/
theorem sixCenterTrees_count (i : SixComponents) : Nat.card (SixCenterTrees i)=1 :=
  threeLabel_center_count sixComponents_card i

/-- Math Workspace anchor: h-5dbb397fef74b18e -/
theorem sixTree_degrees (H : LabelledTree SixComponents) :
    0<H.val.degree sixC0 ∧ H.val.degree sixC0≤2 ∧
    0<H.val.degree sixC3 ∧ H.val.degree sixC3≤2 ∧
    0<H.val.degree sixC5 ∧ H.val.degree sixC5≤2 ∧
    H.val.degree sixC0+H.val.degree sixC3+H.val.degree sixC5=4 := by
  refine ⟨threeLabel_degree_pos sixComponents_card H _,threeLabel_degree_le_two sixComponents_card H _,
    threeLabel_degree_pos sixComponents_card H _,threeLabel_degree_le_two sixComponents_card H _,
    threeLabel_degree_pos sixComponents_card H _,threeLabel_degree_le_two sixComponents_card H _,?_⟩
  have h := threeLabel_degree_sum sixComponents_card H
  rw [sixComponent_univ,sum_insert (by simp [sixComponent_03,sixComponent_05]),
    sum_insert (notMem_singleton.mpr sixComponent_35),sum_singleton] at h
  omega

/-- Math Workspace anchor: h-5dbb397fef74b18e -/
theorem sixTree_center_exists_unique (H : LabelledTree SixComponents) :
    ∃! i : SixComponents, H.val.degree i=2 := by
  obtain ⟨ha,ha',hb,hb',hc,hc',hs⟩ := sixTree_degrees H
  by_cases h0 : H.val.degree sixC0=2
  · refine ⟨sixC0,h0,?_⟩
    intro i hi
    rcases sixComponent_cases i with rfl|rfl|rfl
    · rfl
    · omega
    · omega
  · by_cases h3 : H.val.degree sixC3=2
    · refine ⟨sixC3,h3,?_⟩
      intro i hi
      rcases sixComponent_cases i with rfl|rfl|rfl
      · omega
      · rfl
      · omega
    · refine ⟨sixC5,by omega,?_⟩
      intro i hi
      rcases sixComponent_cases i with rfl|rfl|rfl
      · omega
      · omega
      · rfl

/-- Math Workspace anchor: h-5dbb397fef74b18e -/
theorem sixTree_center_degree_other (H : LabelledTree SixComponents) (i j : SixComponents)
    (hi : H.val.degree i=2) (hij : i≠j) : H.val.degree j=1 := by
  have hpos := threeLabel_degree_pos sixComponents_card H j
  have hle := threeLabel_degree_le_two sixComponents_card H j
  have hne : H.val.degree j≠2 := by
    intro hj
    obtain ⟨k,hk,hu⟩ := sixTree_center_exists_unique H
    exact hij ((hu i hi).trans (hu j hj).symm)
  omega


/-- Math Workspace anchor: h-5dbb397fef74b18e -/
def SixCenterCompletion (i : SixComponents) :=
  {T : ForestCompletion sixPrescribedForest //
    (contractForest sixPrescribedForest T.val.val).degree i=2}

/-- Math Workspace anchor: h-5dbb397fef74b18e -/
def SixCenterChoices (i : SixComponents) :=
  Σ H : SixCenterTrees i, EndpointChoices sixPrescribedForest H.val.val

/-- Math Workspace anchor: h-5dbb397fef74b18e -/
def sixCenterChoiceSubtypeEquiv (i : SixComponents) :
    SixCenterChoices i ≃ {X : ForestContractionChoice sixPrescribedForest // X.1.val.degree i=2} where
  toFun X := ⟨⟨X.1.val,X.2⟩,X.1.property⟩
  invFun X := ⟨⟨X.val.1,X.property⟩,X.val.2⟩
  left_inv := by rintro ⟨⟨H,h⟩,E⟩; rfl
  right_inv := by rintro ⟨⟨H,E⟩,h⟩; rfl

/-- Math Workspace anchor: h-5dbb397fef74b18e -/
def sixCenterCompletionEquiv (i : SixComponents) : SixCenterChoices i ≃ SixCenterCompletion i :=
  (sixCenterChoiceSubtypeEquiv i).trans (Equiv.subtypeEquiv
    (forestCompletionEquiv sixPrescribedForest_acyclic).symm (by
      intro X
      change X.1.val.degree i=2 ↔ (contractForest sixPrescribedForest (assembleForest X.2)).degree i=2
      rw [assembleForest_contract X.2]))

/-- Math Workspace anchor: h-5dbb397fef74b18e -/
theorem sixCenter_endpoint_count (i : SixComponents) (H : SixCenterTrees i) :
    Nat.card (EndpointChoices sixPrescribedForest H.val.val)=6*componentSize i := by
  rw [endpointChoices_card]
  change (∏ j : SixComponents, componentSize j ^ H.val.val.degree j)=6*componentSize i
  have hpower (j : SixComponents) :
      componentSize j ^ H.val.val.degree j =
        componentSize j * (if j=i then componentSize i else 1) := by
    by_cases hj : j=i
    · subst j
      rw [if_pos rfl,H.property,pow_two]
    · rw [sixTree_center_degree_other H.val i j H.property (fun h => hj h.symm),pow_one,if_neg hj,mul_one]
  simp_rw [hpower,prod_mul_distrib]
  have hp : (∏ j : SixComponents, (if j=i then componentSize i else 1))=componentSize i := by
    rw [Finset.prod_eq_single i]
    · simp
    · intro b _ hb
      simp [hb]
    · simp
  rw [hp]
  change forestComponentProduct sixPrescribedForest*componentSize i=6*componentSize i
  rw [sixComponents_product]

/-- Math Workspace anchor: h-5dbb397fef74b18e -/
theorem sixCenterCompletion_count (i : SixComponents) :
    Nat.card (SixCenterCompletion i)=6*componentSize i := by
  rw [←Nat.card_congr (sixCenterCompletionEquiv i)]
  unfold SixCenterChoices
  letI : Fintype (SixCenterTrees i) := by
    unfold SixCenterTrees
    exact Fintype.ofFinite _
  letI (H : SixCenterTrees i) : Fintype (EndpointChoices sixPrescribedForest H.val.val) := by
    unfold EndpointChoices
    infer_instance
  rw [Nat.card_eq_fintype_card,Fintype.card_sigma]
  have h (H : SixCenterTrees i) : Fintype.card (EndpointChoices sixPrescribedForest H.val.val)=6*componentSize i := by
    rw [←Nat.card_eq_fintype_card,sixCenter_endpoint_count]
  simp only [h,sum_const,card_univ,nsmul_eq_mul,←Nat.card_eq_fintype_card,sixCenterTrees_count]
  norm_num

/-- Math Workspace anchor: h-5dbb397fef74b18e -/
theorem sixCenterCompletion_0_count : Nat.card (SixCenterCompletion sixC0)=18 := by
  rw [sixCenterCompletion_count,sixC0_size]

/-- Math Workspace anchor: h-5dbb397fef74b18e -/
theorem sixCenterCompletion_3_count : Nat.card (SixCenterCompletion sixC3)=12 := by
  rw [sixCenterCompletion_count,sixC3_size]

/-- Math Workspace anchor: h-5dbb397fef74b18e -/
theorem sixCenterCompletion_5_count : Nat.card (SixCenterCompletion sixC5)=6 := by
  rw [sixCenterCompletion_count,sixC5_size]

/-- Math Workspace anchor: h-5dbb397fef74b18e -/
def sixCompletion_centerEquiv : (Σ i : SixComponents, SixCenterCompletion i) ≃
    ForestCompletion sixPrescribedForest :=
  Equiv.ofBijective (fun p => p.2.val) (by
    constructor
    · rintro ⟨i,⟨T,hi⟩⟩ ⟨j,⟨S,hj⟩⟩ h
      change T=S at h
      subst S
      let H : LabelledTree SixComponents := ⟨contractForest sixPrescribedForest T.val.val,
        contractForest_isTree T.property T.val.property⟩
      obtain ⟨k,_,hu⟩ := sixTree_center_exists_unique H
      have hij : i=j := (hu i hi).trans (hu j hj).symm
      subst j
      rfl
    · intro T
      let H : LabelledTree SixComponents := ⟨contractForest sixPrescribedForest T.val.val,
        contractForest_isTree T.property T.val.property⟩
      obtain ⟨i,hi,_⟩ := sixTree_center_exists_unique H
      exact ⟨⟨i,⟨T,hi⟩⟩,rfl⟩)

/-- Math Workspace anchor: h-5dbb397fef74b18e -/
theorem sixPrescribed_completion_count_centers :
    Nat.card (ForestCompletion sixPrescribedForest)=18+12+6 := by
  rw [←Nat.card_congr sixCompletion_centerEquiv]
  letI : Finite (LabelledTree (Fin 6)) := labelledTree_finite _
  letI : Finite (ForestCompletion sixPrescribedForest) := by
    unfold ForestCompletion
    infer_instance
  letI (i : SixComponents) : Fintype (SixCenterCompletion i) := by
    unfold SixCenterCompletion
    exact Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card,Fintype.card_sigma,sixComponent_univ,
    sum_insert (by simp [sixComponent_03,sixComponent_05]),
    sum_insert (notMem_singleton.mpr sixComponent_35),sum_singleton]
  simp only [←Nat.card_eq_fintype_card,sixCenterCompletion_0_count,sixCenterCompletion_3_count,
    sixCenterCompletion_5_count]
  norm_num

/-- Math Workspace anchor: h-5dbb397fef74b18e -/
theorem sixPrescribed_completion_count_independent :
    Nat.card (ForestCompletion sixPrescribedForest)=36 :=
  sixPrescribed_completion_count_centers

end
end MathLibrary.AnalyticCombinatorics
