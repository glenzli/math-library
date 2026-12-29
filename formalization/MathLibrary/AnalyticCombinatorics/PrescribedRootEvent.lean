import MathLibrary.AnalyticCombinatorics.PrescribedRoots

namespace MathLibrary.AnalyticCombinatorics
open Finset SimpleGraph
open scoped Classical
noncomputable section

/-- Math Workspace anchor: h-937bcc331526b86d -/
def fiveRoots : Finset (Fin 5) := {0,3}

/-- Math Workspace anchor: h-937bcc331526b86d -/
def fiveOtherLabel := {v : Fin 5 // v≠0 ∧ v≠3}

/-- Math Workspace anchor: h-937bcc331526b86d -/
def fivePair (v : fiveOtherLabel) : Finset (Fin 5) := {0,v.val}

/-- Math Workspace anchor: h-937bcc331526b86d -/
theorem fivePair_card (v : fiveOtherLabel) : (fivePair v).card=2 := by
  simp [fivePair,v.property.1.symm]

/-- Math Workspace anchor: h-937bcc331526b86d -/
theorem fivePair_zero (v : fiveOtherLabel) : (0 : Fin 5) ∈ fivePair v := by simp [fivePair]

/-- Math Workspace anchor: h-937bcc331526b86d -/
theorem fivePair_three_notMem (v : fiveOtherLabel) : (3 : Fin 5) ∉ fivePair v := by
  simp [fivePair,v.property.2.symm]

/-- Math Workspace anchor: h-937bcc331526b86d -/
theorem fivePair_compl_card (v : fiveOtherLabel) : ((fivePair v)ᶜ).card=3 := by
  rw [card_compl,Fintype.card_fin,fivePair_card]

/-- Math Workspace anchor: h-937bcc331526b86d -/
theorem fivePair_ne_compl (v : fiveOtherLabel) : fivePair v≠(fivePair v)ᶜ := by
  intro h
  have hh := congrArg Finset.card h
  rw [fivePair_card,fivePair_compl_card] at hh
  omega

/-- Math Workspace anchor: h-937bcc331526b86d -/
def fivePairPartition (v : fiveOtherLabel) : Finpartition (univ : Finset (Fin 5)) where
  parts := {fivePair v,(fivePair v)ᶜ}
  supIndep := (supIndep_pair (fivePair_ne_compl v)).mpr (disjoint_left.mpr (fun _ ha hb => (mem_compl.mp hb) ha))
  sup_parts := by simp
  bot_notMem := by
    have ha : fivePair v≠∅ := by
      intro h
      have hh := congrArg Finset.card h
      rw [fivePair_card,card_empty] at hh
      omega
    have hb : (fivePair v)ᶜ≠∅ := by
      intro h
      have hh := congrArg Finset.card h
      rw [fivePair_compl_card,card_empty] at hh
      omega
    change (∅ : Finset (Fin 5)) ∉ _
    simp [ha.symm,hb.symm]

/-- Math Workspace anchor: h-937bcc331526b86d -/
theorem fivePairPartition_part_zero (v : fiveOtherLabel) :
    (fivePairPartition v).part 0=fivePair v :=
  (fivePairPartition v).part_eq_of_mem (by simp [fivePairPartition]) (fivePair_zero v)

/-- Math Workspace anchor: h-937bcc331526b86d -/
theorem fivePairPartition_part_three (v : fiveOtherLabel) :
    (fivePairPartition v).part 3=(fivePair v)ᶜ :=
  (fivePairPartition v).part_eq_of_mem (by simp [fivePairPartition])
    (mem_compl.mpr (fivePair_three_notMem v))

/-- Math Workspace anchor: h-937bcc331526b86d -/
def FivePairData := Σ v : fiveOtherLabel,
  LabelledTree ↥(fivePair v) × LabelledTree ↥((fivePair v)ᶜ : Finset (Fin 5))

/-- Math Workspace anchor: h-937bcc331526b86d -/
def FiveRootPartition :=
  {Q : RootedTreePartition (Fin 5) //
    treePartitionRoots Q.1 Q.2=fiveRoots ∧ (Q.1.part 0).card=2}

/-- Math Workspace anchor: h-937bcc331526b86d -/
def FiveRootEvent :=
  {A : FixedRootForest fiveRoots // ((forestPartition A.val.val.1).part 0).card=2}

/-- Math Workspace anchor: h-937bcc331526b86d -/
theorem fiveRootEvent_actual_component (A : FixedRootForest fiveRoots) (v : Fin 5) :
    v∈(forestPartition A.val.val.1).part 0 ↔
      v∈(A.val.val.1.connectedComponentMk 0).supp := by
  rw [forestPartition_mem_part,ConnectedComponent.mem_supp_iff]
  exact ⟨fun h => ConnectedComponent.sound h.symm,fun h => (ConnectedComponent.exact h).symm⟩

/-- Math Workspace anchor: h-937bcc331526b86d -/
theorem fiveRootEvent_component_card (A : FixedRootForest fiveRoots) :
    Nat.card ↥(A.val.val.1.connectedComponentMk 0).supp =
      ((forestPartition A.val.val.1).part 0).card := by
  let e : ↥((forestPartition A.val.val.1).part 0) ≃ ↥(A.val.val.1.connectedComponentMk 0).supp :=
    Equiv.subtypeEquiv (Equiv.refl (Fin 5)) (fiveRootEvent_actual_component A)
  rw [←Nat.card_congr e,Nat.card_eq_fintype_card,Fintype.card_coe]

/-- Math Workspace anchor: h-937bcc331526b86d -/
def fiveRootEvent_supportEquiv :
    FiveRootEvent ≃ {A : FixedRootForest fiveRoots //
      Nat.card ↥(A.val.val.1.connectedComponentMk 0).supp=2} :=
  Equiv.subtypeEquiv (Equiv.refl _) (by
    intro A
    rw [show (Equiv.refl (FixedRootForest fiveRoots)) A=A by rfl,fiveRootEvent_component_card])

/-- Math Workspace anchor: h-937bcc331526b86d -/
def fiveRootPartition_eventEquiv : FiveRootPartition ≃ FiveRootEvent :=
  Equiv.ofBijective (fun Q => ⟨⟨forestTreePartitionEquiv Q.val,Q.property.1⟩,by
    change ((forestPartition (treePartitionGraph Q.val.1 Q.val.2)).part 0).card=2
    rw [treePartitionGraph_partition]
    exact Q.property.2⟩) (by
    constructor
    · intro Q Q' h
      apply Subtype.ext
      apply forestTreePartitionEquiv.injective
      exact congrArg (fun A : FiveRootEvent => A.val.val) h
    · intro A
      let Q := forestTreePartitionEquiv.symm A.val.val
      have hQ : forestTreePartitionEquiv Q=A.val.val := Equiv.apply_symm_apply _ _
      have hr : treePartitionRoots Q.1 Q.2=fiveRoots := by
        change (forestTreePartitionEquiv Q).val.2=fiveRoots
        rw [hQ]
        exact A.val.property
      have hs : (Q.1.part 0).card=2 := by
        have hp : forestPartition (forestTreePartitionEquiv Q).val.1=Q.1 :=
          treePartitionGraph_partition Q.1 Q.2
        rw [hQ] at hp
        rw [←hp]
        exact A.property
      exact ⟨⟨Q,hr,hs⟩,Subtype.ext (Subtype.ext hQ)⟩)

/-- Math Workspace anchor: h-937bcc331526b86d -/
def fivePairDecoration (X : FivePairData) (t : (fivePairPartition X.1).parts) :
    RootedLabelledTree ↥t.val := by
  by_cases h : t.val=fivePair X.1
  · exact h.symm ▸ (⟨X.2.1,⟨0,fivePair_zero X.1⟩⟩ : RootedLabelledTree ↥(fivePair X.1))
  · have hh : t.val=(fivePair X.1)ᶜ := by
      have ht := t.property
      change t.val∈({fivePair X.1,(fivePair X.1)ᶜ} : Finset (Finset (Fin 5))) at ht
      exact (mem_insert.mp ht).resolve_left h |> mem_singleton.mp
    exact hh.symm ▸ (⟨X.2.2,⟨3,mem_compl.mpr (fivePair_three_notMem X.1)⟩⟩ : RootedLabelledTree ↥((fivePair X.1)ᶜ : Finset (Fin 5)))


/-- Math Workspace anchor: h-937bcc331526b86d -/
def fiveLeftPart (v : fiveOtherLabel) : (fivePairPartition v).parts :=
  ⟨fivePair v,by simp [fivePairPartition]⟩

/-- Math Workspace anchor: h-937bcc331526b86d -/
def fiveRightPart (v : fiveOtherLabel) : (fivePairPartition v).parts :=
  ⟨(fivePair v)ᶜ,by simp [fivePairPartition]⟩

/-- Math Workspace anchor: h-937bcc331526b86d -/
theorem fivePairPartition_cases (v : fiveOtherLabel) (t : (fivePairPartition v).parts) :
    t=fiveLeftPart v ∨ t=fiveRightPart v := by
  have ht := t.property
  change t.val∈({fivePair v,(fivePair v)ᶜ} : Finset (Finset (Fin 5))) at ht
  rcases mem_insert.mp ht with h|h
  · exact Or.inl (Subtype.ext h)
  · exact Or.inr (Subtype.ext (mem_singleton.mp h))

/-- Math Workspace anchor: h-937bcc331526b86d -/
theorem fivePairDecoration_left (X : FivePairData) :
    fivePairDecoration X (fiveLeftPart X.1)=
      (⟨X.2.1,⟨0,fivePair_zero X.1⟩⟩ : RootedLabelledTree ↥(fivePair X.1)) := by
  simp [fivePairDecoration,fiveLeftPart]

/-- Math Workspace anchor: h-937bcc331526b86d -/
theorem fivePairDecoration_right (X : FivePairData) :
    fivePairDecoration X (fiveRightPart X.1)=
      (⟨X.2.2,⟨3,mem_compl.mpr (fivePair_three_notMem X.1)⟩⟩ :
        RootedLabelledTree ↥((fivePair X.1)ᶜ : Finset (Fin 5))) := by
  simp [fivePairDecoration,fiveRightPart,(fivePair_ne_compl X.1).symm]

/-- Math Workspace anchor: h-937bcc331526b86d -/
theorem fivePairDecoration_roots (X : FivePairData) :
    treePartitionRoots (fivePairPartition X.1) (fivePairDecoration X)=fiveRoots := by
  ext u
  rw [treePartitionRoots_mem]
  constructor
  · rintro ⟨t,ht⟩
    rcases fivePairPartition_cases X.1 t with rfl|rfl
    · rw [fivePairDecoration_left] at ht
      simp [fiveRoots,←ht]
    · rw [fivePairDecoration_right] at ht
      simp [fiveRoots,←ht]
  · intro hu
    rcases mem_insert.mp hu with rfl|hu
    · exact ⟨fiveLeftPart X.1,by rw [fivePairDecoration_left]⟩
    · have he := mem_singleton.mp hu
      subst u
      exact ⟨fiveRightPart X.1,by rw [fivePairDecoration_right]⟩

/-- Math Workspace anchor: h-937bcc331526b86d -/
def fivePairToPartition (X : FivePairData) : FiveRootPartition :=
  ⟨⟨fivePairPartition X.1,fivePairDecoration X⟩,fivePairDecoration_roots X,by
    rw [fivePairPartition_part_zero,fivePair_card]⟩

/-- Math Workspace anchor: h-937bcc331526b86d -/
theorem fiveRootPart_cases (Q : FiveRootPartition) (u : Fin 5) :
    Q.val.1.part u=Q.val.1.part 0 ∨ Q.val.1.part u=Q.val.1.part 3 := by
  let t : Q.val.1.parts := ⟨Q.val.1.part u,Q.val.1.part_mem.mpr (mem_univ _)⟩
  have hr : (Q.val.2 t).2.val ∈ fiveRoots := by
    have h := (treePartitionRoots_mem Q.val.1 Q.val.2 _).mpr ⟨t,rfl⟩
    rw [Q.property.1] at h
    exact h
  have hrpart := Q.val.1.part_eq_of_mem t.property (Q.val.2 t).2.property
  change Q.val.1.part (Q.val.2 t).2.val=Q.val.1.part u at hrpart
  rcases mem_insert.mp hr with h|h
  · exact Or.inl (hrpart.symm.trans (congrArg Q.val.1.part h))
  · exact Or.inr (hrpart.symm.trans (congrArg Q.val.1.part (mem_singleton.mp h)))

/-- Math Workspace anchor: h-937bcc331526b86d -/
theorem fiveRootParts_distinct (Q : FiveRootPartition) :
    Q.val.1.part 0≠Q.val.1.part 3 := by
  intro h
  have hr : (treePartitionGraph Q.val.1 Q.val.2).Reachable 0 3 :=
    (treePartitionGraph_reachable _ _ _ _).mpr h
  have hd := treePartitionRoots_distinct Q.val.1 Q.val.2 0 (by rw [Q.property.1]; simp [fiveRoots])
    3 (by rw [Q.property.1]; simp [fiveRoots]) hr
  exact (by decide : (0 : Fin 5)≠3) hd

/-- Math Workspace anchor: h-937bcc331526b86d -/
theorem fiveRootPart_three_compl (Q : FiveRootPartition) :
    Q.val.1.part 3=(Q.val.1.part 0)ᶜ := by
  ext u
  rw [mem_compl]
  constructor
  · intro h3 h0
    have e3 := Q.val.1.part_eq_of_mem (Q.val.1.part_mem.mpr (mem_univ 3)) h3
    have e0 := Q.val.1.part_eq_of_mem (Q.val.1.part_mem.mpr (mem_univ 0)) h0
    exact fiveRootParts_distinct Q (e0.symm.trans e3)
  · intro h0
    rcases fiveRootPart_cases Q u with h|h
    · exact (h0 (h ▸ Q.val.1.mem_part (mem_univ u))).elim
    · rw [←h]
      exact Q.val.1.mem_part (mem_univ u)

/-- Math Workspace anchor: h-937bcc331526b86d -/
theorem fiveRootPart_zero_shape (Q : FiveRootPartition) :
    ∃ v : fiveOtherLabel, Q.val.1.part 0=fivePair v := by
  have h0 := Q.val.1.mem_part (mem_univ (0 : Fin 5))
  have h1 : ((Q.val.1.part 0).erase 0).card=1 := by rw [card_erase_of_mem h0,Q.property.2]
  obtain ⟨v,hv⟩ := card_eq_one.mp h1
  have hmem : v∈(Q.val.1.part 0).erase 0 := by rw [hv]; simp
  have hne := (mem_erase.mp hmem).1
  have h3 : v≠3 := by
    intro he
    subst v
    have h := Q.val.1.part_eq_of_mem (Q.val.1.part_mem.mpr (mem_univ 0)) (mem_erase.mp hmem).2
    exact fiveRootParts_distinct Q h.symm
  refine ⟨⟨v,hne,h3⟩,?_⟩
  rw [←insert_erase h0,hv]
  rfl

/-- Math Workspace anchor: h-937bcc331526b86d -/
theorem fiveRootPartition_shape (Q : FiveRootPartition) :
    ∃ v : fiveOtherLabel, Q.val.1=fivePairPartition v := by
  obtain ⟨v,hv⟩ := fiveRootPart_zero_shape Q
  have h3 := fiveRootPart_three_compl Q
  rw [hv] at h3
  refine ⟨v,?_⟩
  apply Finpartition.ext
  ext t
  constructor
  · intro ht
    obtain ⟨u,hu⟩ := Q.val.1.nonempty_of_mem_parts ht
    have he := Q.val.1.part_eq_of_mem ht hu
    rcases fiveRootPart_cases Q u with h|h
    · change t∈({fivePair v,(fivePair v)ᶜ} : Finset (Finset (Fin 5)))
      exact mem_insert.mpr (Or.inl (he.symm.trans (h.trans hv)))
    · change t∈({fivePair v,(fivePair v)ᶜ} : Finset (Finset (Fin 5)))
      exact mem_insert.mpr (Or.inr (mem_singleton.mpr (he.symm.trans (h.trans h3))))
  · intro ht
    change t∈({fivePair v,(fivePair v)ᶜ} : Finset (Finset (Fin 5))) at ht
    rcases mem_insert.mp ht with h|h
    · rw [h,←hv]
      exact Q.val.1.part_mem.mpr (mem_univ _)
    · rw [mem_singleton.mp h,←h3]
      exact Q.val.1.part_mem.mpr (mem_univ _)

/-- Math Workspace anchor: h-937bcc331526b86d -/
theorem fivePair_injective : Function.Injective fivePair := by
  intro v w h
  apply Subtype.ext
  have hh : v.val∈fivePair w := h ▸ (by simp [fivePair] : v.val∈fivePair v)
  exact (mem_insert.mp hh).resolve_left v.property.1 |> mem_singleton.mp


/-- Math Workspace anchor: h-937bcc331526b86d -/
theorem fivePairToPartition_injective : Function.Injective fivePairToPartition := by
  intro X Y h
  have hp := congrArg (fun Q : FiveRootPartition => Q.val.1.part 0) h
  change (fivePairPartition X.1).part 0=(fivePairPartition Y.1).part 0 at hp
  rw [fivePairPartition_part_zero,fivePairPartition_part_zero] at hp
  have hv := fivePair_injective hp
  rcases X with ⟨v,X⟩
  rcases Y with ⟨w,Y⟩
  change v=w at hv
  subst w
  have he : ((⟨fivePairPartition v,fivePairDecoration ⟨v,X⟩⟩ : RootedTreePartition (Fin 5))) =
      ⟨fivePairPartition v,fivePairDecoration ⟨v,Y⟩⟩ := congrArg Subtype.val h
  have hd : fivePairDecoration ⟨v,X⟩=fivePairDecoration ⟨v,Y⟩ := eq_of_heq (Sigma.mk.inj_iff.mp he).2
  apply congrArg (fun W : LabelledTree ↥(fivePair v) × LabelledTree ↥((fivePair v)ᶜ : Finset (Fin 5)) => (⟨v,W⟩ : FivePairData))
  apply Prod.ext
  · change X.1=Y.1
    have hleft := congrFun hd (fiveLeftPart v)
    rw [fivePairDecoration_left,fivePairDecoration_left] at hleft
    exact congrArg (fun t : RootedLabelledTree ↥(fivePair v) => t.1) hleft
  · change X.2=Y.2
    have hright := congrFun hd (fiveRightPart v)
    rw [fivePairDecoration_right,fivePairDecoration_right] at hright
    exact congrArg (fun t : RootedLabelledTree ↥((fivePair v)ᶜ : Finset (Fin 5)) => t.1) hright

/-- Math Workspace anchor: h-937bcc331526b86d -/
theorem fivePairDecoration_surj (Q : FiveRootPartition) : ∃ X, fivePairToPartition X=Q := by
  obtain ⟨v,hv⟩ := fiveRootPartition_shape Q
  rcases Q with ⟨⟨P,D⟩,hroot,hcard⟩
  change P=fivePairPartition v at hv
  subst P
  let X : FivePairData := ⟨v,(D (fiveLeftPart v)).1,(D (fiveRightPart v)).1⟩
  have hr (t : (fivePairPartition v).parts) : (D t).2.val∈fiveRoots := by
    rw [←hroot,treePartitionRoots_mem]
    exact ⟨t,rfl⟩
  have hl : (D (fiveLeftPart v)).2.val=0 := by
    rcases mem_insert.mp (hr (fiveLeftPart v)) with h|h
    · exact h
    · have he := mem_singleton.mp h
      have hm : (D (fiveLeftPart v)).2.val∈fivePair v := (D (fiveLeftPart v)).2.property
      rw [he] at hm
      exact (fivePair_three_notMem v hm).elim
  have ht : (D (fiveRightPart v)).2.val=3 := by
    rcases mem_insert.mp (hr (fiveRightPart v)) with h|h
    · have hm : (D (fiveRightPart v)).2.val∈(fivePair v)ᶜ := (D (fiveRightPart v)).2.property
      rw [h] at hm
      exact ((mem_compl.mp hm) (fivePair_zero v)).elim
    · exact mem_singleton.mp h
  refine ⟨X,?_⟩
  apply Subtype.ext
  change (⟨fivePairPartition v,fivePairDecoration X⟩ : RootedTreePartition (Fin 5)) =
    ⟨fivePairPartition v,D⟩
  congr 1
  funext t
  rcases fivePairPartition_cases v t with rfl|rfl
  · change fivePairDecoration X (fiveLeftPart X.1)=D (fiveLeftPart v)
    rw [fivePairDecoration_left]
    apply Prod.ext
    · rfl
    · exact Subtype.ext hl.symm
  · change fivePairDecoration X (fiveRightPart X.1)=D (fiveRightPart v)
    rw [fivePairDecoration_right]
    apply Prod.ext
    · rfl
    · exact Subtype.ext ht.symm

/-- Math Workspace anchor: h-937bcc331526b86d -/
def fivePairForestEquiv : FivePairData ≃ FiveRootEvent :=
  (Equiv.ofBijective fivePairToPartition ⟨fivePairToPartition_injective,fivePairDecoration_surj⟩).trans
    fiveRootPartition_eventEquiv

/-- Math Workspace anchor: h-937bcc331526b86d -/
theorem fiveOtherLabel_only (v : fiveOtherLabel) :
    v.val=1 ∨ v.val=2 ∨ v.val=4 := by
  have hv0 := v.property.1
  have hv3 := v.property.2
  obtain ⟨v,hv⟩ := v
  fin_cases v <;> simp_all

/-- Math Workspace anchor: h-937bcc331526b86d -/
theorem fiveOtherLabel_card : Nat.card fiveOtherLabel=3 := by
  letI : Fintype fiveOtherLabel := inferInstanceAs (Fintype {v : Fin 5 // v≠0 ∧ v≠3})
  rw [Nat.card_eq_fintype_card]
  change Fintype.card {v : Fin 5 // v≠0 ∧ v≠3}=3
  decide

/-- Math Workspace anchor: h-937bcc331526b86d -/
theorem fivePair_tree_edge (v : fiveOtherLabel) (T : LabelledTree ↥(fivePair v)) :
    T.val.Adj ⟨0,fivePair_zero v⟩ ⟨v.val,by simp [fivePair]⟩ := by
  let a : ↥(fivePair v) := ⟨0,fivePair_zero v⟩
  let b : ↥(fivePair v) := ⟨v.val,by simp [fivePair]⟩
  have hne : a≠b := fun h => v.property.1 (congrArg Subtype.val h).symm
  obtain ⟨c,hc⟩ := (T.property.connected a b).nonempty_neighborSet_left hne
  have hm : c.val∈({0,v.val} : Finset (Fin 5)) := c.property
  rcases mem_insert.mp hm with h|h
  · exact (hc.ne (Subtype.ext h.symm)).elim
  · have he : c=b := Subtype.ext (mem_singleton.mp h)
    change T.val.Adj a b
    rw [←he]
    exact hc

/-- Math Workspace anchor: h-937bcc331526b86d -/
theorem fivePair_tree_count (v : fiveOtherLabel) : Nat.card (LabelledTree ↥(fivePair v))=1 := by
  let e := Finset.equivFinOfCardEq (fivePair_card v)
  rw [Nat.card_congr (labelledTree_relabel e)]
  exact cayley_unrooted 2 (by decide)

/-- Math Workspace anchor: h-937bcc331526b86d -/
theorem fiveRest_tree_count (v : fiveOtherLabel) :
    Nat.card (LabelledTree ↥((fivePair v)ᶜ : Finset (Fin 5)))=3 := by
  let e := Finset.equivFinOfCardEq (fivePair_compl_card v)
  rw [Nat.card_congr (labelledTree_relabel e)]
  exact cayley_unrooted 3 (by decide)

/-- Math Workspace anchor: h-937bcc331526b86d -/
theorem fiveRootEvent_count : Nat.card FiveRootEvent=9 := by
  rw [←Nat.card_congr fivePairForestEquiv]
  unfold FivePairData
  letI : Fintype fiveOtherLabel := inferInstanceAs (Fintype {v : Fin 5 // v≠0 ∧ v≠3})
  letI (v : fiveOtherLabel) : Fintype (LabelledTree ↥(fivePair v)) :=
    @Fintype.ofFinite _ (labelledTree_finite _)
  letI (v : fiveOtherLabel) : Fintype (LabelledTree ↥((fivePair v)ᶜ : Finset (Fin 5))) :=
    @Fintype.ofFinite _ (labelledTree_finite _)
  rw [Nat.card_eq_fintype_card,Fintype.card_sigma]
  have hc (v : fiveOtherLabel) : Fintype.card (LabelledTree ↥(fivePair v) ×
      LabelledTree ↥((fivePair v)ᶜ : Finset (Fin 5)))=3 := by
    rw [←Nat.card_eq_fintype_card,Nat.card_prod,fivePair_tree_count,fiveRest_tree_count]
  simp only [hc,sum_const,card_univ,nsmul_eq_mul,←Nat.card_eq_fintype_card,fiveOtherLabel_card]
  decide

/-- Math Workspace anchor: h-937bcc331526b86d -/
theorem fiveRootEvent_actual_count :
    Nat.card {A : FixedRootForest fiveRoots //
      Nat.card ↥(A.val.val.1.connectedComponentMk 0).supp=2}=9 :=
  (Nat.card_congr fiveRootEvent_supportEquiv).symm.trans fiveRootEvent_count

/-- Math Workspace anchor: h-937bcc331526b86d -/
theorem fiveFixedRootForest_count : fixedRootForestCount fiveRoots=50 := by
  have hR : fiveRoots.Nonempty := ⟨0,by simp [fiveRoots]⟩
  have hc : fiveRoots.card=2 := by decide
  have h := fixedRootForest_formula 5 fiveRoots hR
  rw [hc] at h
  norm_num at h
  exact_mod_cast h

end
end MathLibrary.AnalyticCombinatorics
