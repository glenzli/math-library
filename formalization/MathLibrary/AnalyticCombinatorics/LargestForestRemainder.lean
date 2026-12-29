import MathLibrary.AnalyticCombinatorics.WeightedForestLimit

namespace MathLibrary.AnalyticCombinatorics
open Filter Asymptotics Finset SimpleGraph
open scoped Topology BigOperators ENNReal NNReal
noncomputable section

/-- Unrooted tree decorations on the blocks of an actual finite subset. Math Workspace anchor: h-4f7b69d212796771 -/
def ForestPartitionOn {V : Type} [DecidableEq V] (S : Finset V) :=
  Σ P : Finpartition S, (t : P.parts) → LabelledTree ↥t.val

/-- Math Workspace anchor: h-4f7b69d212796771 -/
def forestPartitionOnCompositeEquiv {V : Type} [DecidableEq V] (S : Finset V) :
    ForestPartitionOn S ≃ CompositeStructure unrootedTreeClass unitLabelledClass S where
  toFun p := ⟨p.1,p.2,PUnit.unit⟩
  invFun p := ⟨p.1,p.2.1⟩
  left_inv _ := rfl
  right_inv p := by rcases p with ⟨P,D,u⟩; rfl

/-- Math Workspace anchor: h-4f7b69d212796771 -/
instance forestPartitionOn_finite {V : Type} [Fintype V] [DecidableEq V] (S : Finset V) :
    Finite (ForestPartitionOn S) := by
  letI := compositeStructure_finite unrootedTreeClass unitLabelledClass S
  exact Finite.of_equiv _ (forestPartitionOnCompositeEquiv S).symm

/-- Math Workspace anchor: h-4f7b69d212796771 -/
theorem unrootedForestTotal_composite (n : ℕ) :
    Nat.card (UnrootedLabelledForest (Fin n)) = compositeCount unrootedTreeClass unitLabelledClass n := by
  classical
  calc
    _ = Nat.card (UnrootedTreePartition (Fin n)) := Nat.card_congr unrootedForestPartitionEquiv.symm
    _ = _ := Nat.card_congr (forestPartitionOnCompositeEquiv (univ : Finset (Fin n)))

/-- Math Workspace anchor: h-4f7b69d212796771 -/
theorem forestPartitionOn_card {V : Type} [Fintype V] [DecidableEq V] (S : Finset V) :
    Nat.card (ForestPartitionOn S) = Nat.card (UnrootedLabelledForest (Fin S.card)) := by
  rw [Nat.card_congr (forestPartitionOnCompositeEquiv S),
    compositeCount_label_invariant unrootedTreeClass unitLabelledClass unrootedTreeClass_zero,
    ←unrootedForestTotal_composite]

/-- Math Workspace anchor: h-4f7b69d212796771 -/
theorem forestPartition_avoid_block {V : Type} [DecidableEq V] {S B : Finset V}
    (P : Finpartition S) (hB : B∈P.parts) :
    (P.avoid B).parts=P.parts.erase B := by
  ext C
  rw [P.mem_avoid,Finset.mem_erase]
  constructor
  · rintro ⟨D,hD,hn,hDC⟩
    have hDB : D≠B := fun h => hn h.le
    have hd : Disjoint D B := P.disjoint hD hB hDB
    rw [Finset.sdiff_eq_self_of_disjoint hd] at hDC
    subst C
    exact ⟨hDB,hD⟩
  · rintro ⟨hCB,hC⟩
    have hd : Disjoint C B := P.disjoint hC hB hCB
    refine ⟨C,hC,?_ ,Finset.sdiff_eq_self_of_disjoint hd⟩
    intro hle
    obtain ⟨x,hx⟩ := P.nonempty_of_mem_parts hC
    exact (Finset.disjoint_left.mp hd) hx (hle hx)

/-- Math Workspace anchor: h-4f7b69d212796771 -/
def forestPartition_removeBlock {V : Type} [Fintype V] [DecidableEq V]
    (B : Finset V) (Q : UnrootedTreePartition V) (hB : B∈Q.1.parts) :
    ForestPartitionOn ((univ : Finset V) \ B) :=
  ⟨Q.1.avoid B, fun t => Q.2 ⟨t.val,mem_of_mem_erase
    (by simpa only [forestPartition_avoid_block Q.1 hB] using t.property)⟩⟩

/-- Math Workspace anchor: h-4f7b69d212796771 -/
def forestPartition_extendBlock {V : Type} [Fintype V] [DecidableEq V]
    (B : Finset V) (hB : B.Nonempty) (P : Finpartition ((univ : Finset V) \ B)) :
    Finpartition (univ : Finset V) :=
  P.extend hB.ne_empty Finset.disjoint_sdiff.symm (Finset.sdiff_union_of_subset (subset_univ B))

/-- Math Workspace anchor: h-4f7b69d212796771 -/
theorem forestPartition_extendBlock_parts {V : Type} [Fintype V] [DecidableEq V]
    (B : Finset V) (hB : B.Nonempty) (P : Finpartition ((univ : Finset V) \ B)) :
    (forestPartition_extendBlock B hB P).parts=insert B P.parts := rfl

/-- Math Workspace anchor: h-4f7b69d212796771 -/
theorem forestPartition_extendBlock_not_mem {V : Type} [Fintype V] [DecidableEq V]
    (B : Finset V) (hB : B.Nonempty) (P : Finpartition ((univ : Finset V) \ B)) :
    B∉P.parts := by
  intro h
  obtain ⟨x,hx⟩ := hB
  exact (Finset.mem_sdiff.mp (P.le h hx)).2 hx

/-- Assemble a genuine partition using one designated tree block and the other decorated blocks. Math Workspace anchor: h-4f7b69d212796771 -/
def forestPartition_addBlock {V : Type} [Fintype V] [DecidableEq V]
    (B : Finset V) (hB : B.Nonempty) (T : LabelledTree ↥B)
    (Q : ForestPartitionOn ((univ : Finset V) \ B)) :
    UnrootedTreePartition V :=
  ⟨forestPartition_extendBlock B hB Q.1, fun t =>
    if he : t.val=B then cast (congrArg (fun S : Finset V => LabelledTree ↥S) he.symm) T
    else Q.2 ⟨t.val,by
      have ht : t.val∈insert B Q.1.parts := by
        simpa only [forestPartition_extendBlock_parts] using t.property
      exact (Finset.mem_insert.mp ht).resolve_left he⟩⟩

/-- Math Workspace anchor: h-4f7b69d212796771 -/
theorem forestPartition_addBlock_member {V : Type} [Fintype V] [DecidableEq V]
    (B : Finset V) (hB : B.Nonempty) (T : LabelledTree ↥B)
    (Q : ForestPartitionOn ((univ : Finset V) \ B)) :
    B∈(forestPartition_addBlock B hB T Q).1.parts := by
  simp [forestPartition_addBlock,forestPartition_extendBlock_parts]

/-- Math Workspace anchor: h-4f7b69d212796771 -/
theorem forestPartition_addBlock_tree {V : Type} [Fintype V] [DecidableEq V]
    (B : Finset V) (hB : B.Nonempty) (T : LabelledTree ↥B)
    (Q : ForestPartitionOn ((univ : Finset V) \ B)) :
    (forestPartition_addBlock B hB T Q).2 ⟨B,forestPartition_addBlock_member B hB T Q⟩=T := by
  simp [forestPartition_addBlock]

/-- Math Workspace anchor: h-4f7b69d212796771 -/
theorem forestPartition_addBlock_other {V : Type} [Fintype V] [DecidableEq V]
    (B : Finset V) (hB : B.Nonempty) (T : LabelledTree ↥B)
    (Q : ForestPartitionOn ((univ : Finset V) \ B)) (t : Q.1.parts) :
    (forestPartition_addBlock B hB T Q).2 ⟨t.val,by
      simp [forestPartition_addBlock,forestPartition_extendBlock_parts,t.property]⟩=Q.2 t := by
  have hne : t.val≠B := fun he => forestPartition_extendBlock_not_mem B hB Q.1
    (Eq.mp (congrArg (fun S : Finset V => S∈Q.1.parts) he) t.property)
  simp [forestPartition_addBlock,hne]


/-- Math Workspace anchor: h-4f7b69d212796771 -/
def forestPartitionValueAt {V : Type} [Fintype V] [DecidableEq V]
    (Q : UnrootedTreePartition V) (S : Finset V) : Option (LabelledTree ↥S) :=
  if h : S∈Q.1.parts then some (Q.2 ⟨S,h⟩) else none

/-- Math Workspace anchor: h-4f7b69d212796771 -/
theorem forestPartitionValueAt_mem {V : Type} [Fintype V] [DecidableEq V]
    (Q : UnrootedTreePartition V) (S : Finset V) (hS : S∈Q.1.parts) :
    forestPartitionValueAt Q S = some (Q.2 ⟨S,hS⟩) := by
  simp [forestPartitionValueAt,hS]

/-- Math Workspace anchor: h-4f7b69d212796771 -/
theorem forestPartition_eq_of_values {V : Type} [Fintype V] [DecidableEq V]
    (P Q : UnrootedTreePartition V) (hP : P.1=Q.1)
    (h : ∀ S, forestPartitionValueAt P S=forestPartitionValueAt Q S) : P=Q := by
  rcases P with ⟨p,D⟩
  rcases Q with ⟨q,E⟩
  change p=q at hP
  subst q
  congr 1
  funext t
  have he := h t.val
  rw [forestPartitionValueAt_mem _ t.val t.property,forestPartitionValueAt_mem _ t.val t.property] at he
  exact Option.some.inj he

/-- Math Workspace anchor: h-4f7b69d212796771 -/
def forestPartition_blockEquiv {V : Type} [Fintype V] [DecidableEq V]
    (B : Finset V) (hB : B.Nonempty) :
    (LabelledTree ↥B × ForestPartitionOn ((univ : Finset V) \ B)) ≃
      {Q : UnrootedTreePartition V // B∈Q.1.parts} :=
  Equiv.ofBijective (fun D => ⟨forestPartition_addBlock B hB D.1 D.2,
    forestPartition_addBlock_member B hB D.1 D.2⟩) (by
    constructor
    · rintro ⟨T,⟨P,D⟩⟩ ⟨U,⟨Q,E⟩⟩ h
      have he := congrArg Subtype.val h
      have hp := congrArg (fun A : UnrootedTreePartition V => A.1.parts) he
      change insert B P.parts = insert B Q.parts at hp
      have hpq : P=Q := by
        apply Finpartition.ext
        have hh := congrArg (fun S : Finset (Finset V) => S.erase B) hp
        simpa [erase_insert,erase_eq_of_notMem (forestPartition_extendBlock_not_mem B hB P),
          erase_eq_of_notMem (forestPartition_extendBlock_not_mem B hB Q)] using hh
      subst Q
      have hT := congrArg (fun A : UnrootedTreePartition V => forestPartitionValueAt A B) he
      change forestPartitionValueAt (forestPartition_addBlock B hB T ⟨P,D⟩) B =
        forestPartitionValueAt (forestPartition_addBlock B hB U ⟨P,E⟩) B at hT
      rw [forestPartitionValueAt_mem _ _ (forestPartition_addBlock_member B hB T ⟨P,D⟩),
        forestPartitionValueAt_mem _ _ (forestPartition_addBlock_member B hB U ⟨P,E⟩),
        forestPartition_addBlock_tree,forestPartition_addBlock_tree] at hT
      have hTU := Option.some.inj hT
      subst U
      have hDE : D=E := by
        funext t
        have hr := congrArg (fun A : UnrootedTreePartition V => forestPartitionValueAt A t.val) he
        change forestPartitionValueAt (forestPartition_addBlock B hB T ⟨P,D⟩) t.val =
          forestPartitionValueAt (forestPartition_addBlock B hB T ⟨P,E⟩) t.val at hr
        have hmD : t.val∈(forestPartition_addBlock B hB T ⟨P,D⟩).1.parts := by
          simp [forestPartition_addBlock,forestPartition_extendBlock_parts,t.property]
        have hmE : t.val∈(forestPartition_addBlock B hB T ⟨P,E⟩).1.parts := by
          simp [forestPartition_addBlock,forestPartition_extendBlock_parts,t.property]
        rw [forestPartitionValueAt_mem _ _ hmD,forestPartitionValueAt_mem _ _ hmE,
          forestPartition_addBlock_other B hB T ⟨P,D⟩ t,
          forestPartition_addBlock_other B hB T ⟨P,E⟩ t] at hr
        exact Option.some.inj hr
      subst E
      rfl
    · intro A
      let T := A.val.2 ⟨B,A.property⟩
      let Q := forestPartition_removeBlock B A.val A.property
      refine ⟨(T,Q),?_⟩
      apply Subtype.ext
      have hp : (forestPartition_addBlock B hB T Q).1=A.val.1 := by
        apply Finpartition.ext
        change insert B (A.val.1.avoid B).parts=A.val.1.parts
        rw [forestPartition_avoid_block A.val.1 A.property,Finset.insert_erase A.property]
      apply forestPartition_eq_of_values _ _ hp
      intro S
      by_cases hs : S∈A.val.1.parts
      · have hs' : S∈(forestPartition_addBlock B hB T Q).1.parts := by rw [hp]; exact hs
        rw [forestPartitionValueAt_mem _ _ hs',forestPartitionValueAt_mem _ _ hs]
        by_cases hSB : S=B
        · subst S
          rw [forestPartition_addBlock_tree]
        · have ht : S∈Q.1.parts := by
            change S∈(A.val.1.avoid B).parts
            rw [forestPartition_avoid_block A.val.1 A.property]
            exact mem_erase.mpr ⟨hSB,hs⟩
          rw [forestPartition_addBlock_other B hB T Q ⟨S,ht⟩]
          rfl
      · have hs' : S∉(forestPartition_addBlock B hB T Q).1.parts := by rw [hp]; exact hs
        simp [forestPartitionValueAt,hs,hs'])


/-- Maximum size among the actual connected-component blocks of a forest. Math Workspace anchor: h-4f7b69d212796771 -/
def forestLargestSize (n : ℕ) (A : UnrootedLabelledForest (Fin n)) : ℕ :=
  (forestPartition A.val).parts.sup Finset.card

/-- Math Workspace anchor: h-4f7b69d212796771 -/
def forestRemainderSize (n : ℕ) (A : UnrootedLabelledForest (Fin n)) : ℕ :=
  n-forestLargestSize n A

/-- Math Workspace anchor: h-4f7b69d212796771 -/
theorem forestLargestSize_le (n : ℕ) (A : UnrootedLabelledForest (Fin n)) :
    forestLargestSize n A ≤ n := by
  apply Finset.sup_le
  intro B hB
  simpa using Finset.card_le_card ((forestPartition A.val).le hB)

/-- Math Workspace anchor: h-4f7b69d212796771 -/
theorem forestPartition_other_size {n : ℕ}
    (P : Finpartition (univ : Finset (Fin n))) {B C : Finset (Fin n)}
    (hB : B∈P.parts) (hC : C∈P.parts) (hBC : C≠B) :
    C.card ≤ n-B.card := by
  have hd : Disjoint C B := P.disjoint hC hB hBC
  have hsub : C⊆(univ : Finset (Fin n)) \ B := by
    intro x hx
    exact mem_sdiff.mpr ⟨mem_univ _,Finset.disjoint_left.mp hd hx⟩
  have hc := Finset.card_le_card hsub
  rw [←Finset.compl_eq_univ_sdiff,Finset.card_compl,Fintype.card_fin] at hc
  exact hc

/-- Math Workspace anchor: h-4f7b69d212796771 -/
theorem forestPartition_large_block_max {n s : ℕ} (hns : 2*s<n)
    (P : Finpartition (univ : Finset (Fin n))) {B : Finset (Fin n)}
    (hB : B∈P.parts) (hc : B.card=n-s) :
    P.parts.sup Finset.card=n-s := by
  apply le_antisymm
  · apply Finset.sup_le
    intro C hC
    by_cases hCB : C=B
    · simp [hCB,hc]
    · have h := forestPartition_other_size P hB hC hCB
      omega
  · rw [←hc]
    exact Finset.le_sup hB

/-- Math Workspace anchor: h-4f7b69d212796771 -/
theorem forestPartition_large_block_unique {n s : ℕ} (hns : 2*s<n)
    (P : Finpartition (univ : Finset (Fin n))) {B C : Finset (Fin n)}
    (hB : B∈P.parts) (hC : C∈P.parts) (hb : B.card=n-s) (hc : C.card=n-s) :
    B=C := by
  by_contra h
  have hsmall := forestPartition_other_size P hB hC (Ne.symm h)
  omega

/-- Math Workspace anchor: h-4f7b69d212796771 -/
theorem forestPartition_max_exists {n s : ℕ} (hns : 2*s<n)
    (P : Finpartition (univ : Finset (Fin n))) (hmax : P.parts.sup Finset.card=n-s) :
    ∃ B∈P.parts, B.card=n-s := by
  let x : Fin n := ⟨0,by omega⟩
  have hn : P.parts.Nonempty := ⟨P.part x, P.part_mem.mpr (mem_univ _)⟩
  obtain ⟨B,hB,h⟩ := Finset.exists_mem_eq_sup P.parts hn Finset.card
  exact ⟨B,hB,h.symm.trans hmax⟩

/-- Math Workspace anchor: h-4f7b69d212796771 -/
def LargeForestBlock (n s : ℕ) :=
  ↥((univ : Finset (Fin n)).powersetCard (n-s))

/-- Math Workspace anchor: h-4f7b69d212796771 -/
def LargestForestPartitionEvent (n s : ℕ) :=
  {Q : UnrootedTreePartition (Fin n) // Q.1.parts.sup Finset.card = n-s}

/-- Math Workspace anchor: h-4f7b69d212796771 -/
def LargestForestRemainderEvent (n s : ℕ) :=
  {A : UnrootedLabelledForest (Fin n) // forestRemainderSize n A = s}

/-- Math Workspace anchor: h-4f7b69d212796771 -/
def forestLargeBlockPartitionEquiv (n s : ℕ) (hns : 2*s<n) :
    (Σ B : LargeForestBlock n s, {Q : UnrootedTreePartition (Fin n) // B.val∈Q.1.parts}) ≃
      LargestForestPartitionEvent n s :=
  Equiv.ofBijective (fun X => ⟨X.2.val,
    forestPartition_large_block_max hns X.2.val.1 X.2.property (mem_powersetCard.mp X.1.property).2⟩) (by
    constructor
    · rintro ⟨B,Q⟩ ⟨C,R⟩ h
      have hQ := congrArg Subtype.val h
      change Q.val=R.val at hQ
      have hBC : B=C := by
        apply Subtype.ext
        apply forestPartition_large_block_unique hns Q.val.1 Q.property
          (by rw [hQ]; exact R.property) (mem_powersetCard.mp B.property).2 (mem_powersetCard.mp C.property).2
      subst C
      have hQR : Q=R := Subtype.ext hQ
      subst R
      rfl
    · intro Q
      obtain ⟨B,hB,hcard⟩ := forestPartition_max_exists hns Q.val.1 Q.property
      exact ⟨⟨⟨B,mem_powersetCard.mpr ⟨subset_univ _,hcard⟩⟩,⟨Q.val,hB⟩⟩,rfl⟩)

/-- Math Workspace anchor: h-4f7b69d212796771 -/
def forestLargePartitionRemainderEquiv (n s : ℕ) (hns : 2*s<n) :
    LargestForestPartitionEvent n s ≃ LargestForestRemainderEvent n s :=
  Equiv.subtypeEquiv unrootedForestPartitionEquiv (fun Q => by
    change Q.1.parts.sup Finset.card=n-s ↔
      forestRemainderSize n (unrootedPartition_toForest Q)=s
    unfold forestRemainderSize forestLargestSize
    change Q.1.parts.sup Finset.card=n-s ↔
      n-(forestPartition (unrootedPartitionGraph Q.1 Q.2)).parts.sup Finset.card=s
    rw [unrootedPartitionGraph_partition]
    have hbound : Q.1.parts.sup Finset.card ≤ n := by
      apply Finset.sup_le
      intro B hB
      simpa using Finset.card_le_card (Q.1.le hB)
    omega)

/-- Math Workspace anchor: h-4f7b69d212796771 -/
def LargeForestBlockData (n s : ℕ) :=
  Σ B : LargeForestBlock n s, LabelledTree ↥B.val × ForestPartitionOn ((univ : Finset (Fin n)) \ B.val)

/-- Math Workspace anchor: h-4f7b69d212796771 -/
def forestRemainder_eventEquiv (n s : ℕ) (hns : 2*s<n) :
    LargeForestBlockData n s ≃ LargestForestRemainderEvent n s :=
  (Equiv.sigmaCongrRight (fun B : LargeForestBlock n s =>
    forestPartition_blockEquiv B.val (by
      apply Finset.card_pos.mp
      rw [(mem_powersetCard.mp B.property).2]
      omega))).trans ((forestLargeBlockPartitionEquiv n s hns).trans
        (forestLargePartitionRemainderEquiv n s hns))

/-- Math Workspace anchor: h-4f7b69d212796771 -/
theorem forestLargeBlock_card (n s : ℕ) :
    Nat.card (LargeForestBlock n s) = n.choose (n-s) := by
  classical
  change Nat.card ↥((univ : Finset (Fin n)).powersetCard (n-s)) = _
  rw [Nat.card_eq_fintype_card,Fintype.card_coe,Finset.card_powersetCard,card_univ,Fintype.card_fin]

/-- Math Workspace anchor: h-4f7b69d212796771 -/
theorem forestLargeBlockData_card (n s : ℕ) (hns : 2*s<n) :
    Nat.card (LargeForestBlockData n s) =
      n.choose s * (labelledTreeCount (n-s) * Nat.card (UnrootedLabelledForest (Fin s))) := by
  classical
  letI : Fintype (LargeForestBlock n s) := inferInstanceAs
    (Fintype ↥((univ : Finset (Fin n)).powersetCard (n-s)))
  letI (B : LargeForestBlock n s) : Finite (LabelledTree ↥B.val) := labelledTree_finite _
  change Nat.card (Σ B : LargeForestBlock n s,
    LabelledTree ↥B.val × ForestPartitionOn ((univ : Finset (Fin n)) \ B.val)) = _
  rw [Nat.card_sigma]
  have he (B : LargeForestBlock n s) :
      Nat.card (LabelledTree ↥B.val × ForestPartitionOn ((univ : Finset (Fin n)) \ B.val)) =
        labelledTreeCount (n-s)*Nat.card (UnrootedLabelledForest (Fin s)) := by
    rw [Nat.card_prod,forestPartitionOn_card]
    have hB : B.val.card=n-s := (mem_powersetCard.mp B.property).2
    have hcomp : ((univ : Finset (Fin n)) \ B.val).card=s := by
      rw [←Finset.compl_eq_univ_sdiff,Finset.card_compl,Fintype.card_fin,hB]
      omega
    rw [hcomp]
    congr 1
    change Nat.card (unrootedTreeClass.obj ↥B.val)=unrootedTreeClass.count (n-s)
    rw [unrootedTreeClass.count_eq,Fintype.card_coe,hB]
  simp_rw [he]
  rw [Finset.sum_const,card_univ,nsmul_eq_mul,←Nat.card_eq_fintype_card,forestLargeBlock_card,
    Nat.choose_symm (by omega : s≤n)]
  rfl

/-- Math Workspace anchor: h-4f7b69d212796771 -/
theorem forestRemainder_event_count (n s : ℕ) (hns : 2*s<n) :
    Nat.card (LargestForestRemainderEvent n s) =
      n.choose s * (labelledTreeCount (n-s) * Nat.card (UnrootedLabelledForest (Fin s))) :=
  (Nat.card_congr (forestRemainder_eventEquiv n s hns)).symm.trans (forestLargeBlockData_card n s hns)


/-- The actual critical coefficient of the unweighted forest generating function. Math Workspace anchor: h-4f7b69d212796771 -/
def forestCriticalMass (n : ℕ) : ℝ := unrootedForestMarkedCoeff n 1

/-- Math Workspace anchor: h-4f7b69d212796771 -/
theorem forestCriticalMass_actual (n : ℕ) :
    forestCriticalMass n = (Nat.card (UnrootedLabelledForest (Fin n)):ℝ)*treeRho^n/(n.factorial:ℝ) := by
  rw [forestCriticalMass,unrootedForestMarkedCoeff,uniformForestTotal_count]

/-- Math Workspace anchor: h-4f7b69d212796771 -/
theorem forestCriticalMass_pos (n : ℕ) : 0<forestCriticalMass n :=
  unrootedForestMarkedCoeff_pos n (by norm_num)

/-- Math Workspace anchor: h-4f7b69d212796771 -/
theorem forestCriticalMass_tsum (n : ℕ) :
    forestCriticalMass n=∑' k, powerTailConvPow criticalUnrootedTreeWeight k n/(k.factorial:ℝ) := by
  rw [forestCriticalMass,unrootedForestMarkedCoeff_convolution]
  simp only [one_pow,one_div,inv_mul_eq_div]
  symm
  apply tsum_eq_sum
  intro k hk
  have h : n<k := by simpa only [Finset.mem_range,not_lt] using hk
  rw [←unrootedForestScaledCount_convolution,unrootedForestScaledCount_of_gt n k h]

/-- Math Workspace anchor: h-4f7b69d212796771 -/
theorem forestCriticalMass_total :
    Summable forestCriticalMass ∧ (∑' n,forestCriticalMass n)=Real.exp (1/2) := by
  let f : ℕ → ℕ → ℝ := fun k n => powerTailConvPow criticalUnrootedTreeWeight k n/(k.factorial:ℝ)
  have hnon : ∀ p : ℕ×ℕ, 0≤Function.uncurry f p := by
    intro p
    exact div_nonneg (powerTailConvPow_nonneg _ criticalUnrootedTreeWeight_nonneg p.1 p.2) (by positivity)
  have hcol (k : ℕ) : (∑' n,f k n)=(1/2:ℝ)^k/(k.factorial:ℝ) := by
    unfold f
    rw [tsum_div_const,powerTailConvPow_mass _ criticalUnrootedTreeWeight_nonneg
      criticalUnrootedTreeWeight_summable,criticalUnrootedTreeWeight_mass]
  have hs : Summable (Function.uncurry f) := (summable_prod_of_nonneg hnon).2 ⟨fun k => by
    change Summable (fun n => powerTailConvPow criticalUnrootedTreeWeight k n/(k.factorial:ℝ))
    exact (powerTailConvPow_summable _ criticalUnrootedTreeWeight_nonneg
      criticalUnrootedTreeWeight_summable k).div_const _, by
    simp_rw [show ∀ k, (∑' n,Function.uncurry f (k,n))=(1/2:ℝ)^k/(k.factorial:ℝ) from hcol]
    exact Real.summable_pow_div_factorial _⟩
  have hswap : Summable (fun p : ℕ×ℕ => f p.2 p.1) :=
    (Equiv.prodComm ℕ ℕ).summable_iff.mpr hs
  have he (n : ℕ) : forestCriticalMass n=∑' k,f k n := forestCriticalMass_tsum n
  have hfun : forestCriticalMass = (fun n => ∑' k,f k n) := funext he
  refine ⟨by rw [hfun]; exact hswap.prod,?_⟩
  simp_rw [he]
  rw [hs.tsum_comm]
  simp_rw [hcol]
  exact forestExpSeries _

/-- Math Workspace anchor: h-4f7b69d212796771 -/
theorem forestCriticalMass_limit :
    Tendsto (fun n => forestCriticalMass n/criticalUnrootedTreeWeight n) atTop
      (𝓝 (Real.exp (1/2))) := by
  simpa only [forestCriticalMass,one_mul] using forestMarkedCoeff_limit 1

/-- Math Workspace anchor: h-4f7b69d212796771 -/
theorem criticalUnrootedTreeWeight_count (n : ℕ) :
    criticalUnrootedTreeWeight n = (labelledTreeCount n:ℝ)/(n.factorial:ℝ)*treeRho^n := by
  rw [criticalUnrootedTreeWeight,unrootedTreeEGF,countEGF_coeff]
  push_cast
  rfl

/-- Actual probability of the remainder obtained from a uniform forest graph. Math Workspace anchor: h-4f7b69d212796771 -/
def forestRemainderPMF (n : ℕ) : PMF ℕ :=
  (weightedForestGraphPMF n 1 (by norm_num)).map (forestRemainderSize n)

/-- Math Workspace anchor: h-4f7b69d212796771 -/
theorem forestRemainderPMF_real_count (n s : ℕ) :
    (forestRemainderPMF n s).toReal =
      (Nat.card (LargestForestRemainderEvent n s):ℝ) /
        (Nat.card (UnrootedLabelledForest (Fin n)):ℝ) := by
  classical
  letI : Finite (LargestForestRemainderEvent n s) := by
    unfold LargestForestRemainderEvent
    infer_instance
  letI F : Fintype (LargestForestRemainderEvent n s) := Fintype.ofFinite _
  rw [forestRemainderPMF,PMF.map_apply,tsum_fintype,ENNReal.toReal_sum (by
    intro A hA
    split
    · exact PMF.apply_ne_top _ _
    · simp)]
  simp_rw [apply_ite ENNReal.toReal,ENNReal.toReal_zero,uniformForestGraphPMF_real]
  rw [← Finset.sum_filter]
  rw [Finset.sum_subtype (p:=fun A : UnrootedLabelledForest (Fin n) => forestRemainderSize n A=s)
    (F:=F) _ (fun A => by simp only [Finset.mem_filter,Finset.mem_univ,true_and]; exact eq_comm)]
  change (∑ A : LargestForestRemainderEvent n s, 1/(Nat.card (UnrootedLabelledForest (Fin n)):ℝ)) = _
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,←Nat.card_eq_fintype_card]
  ring

/-- Exact formula (15.2) derived from the actual graph event count. Math Workspace anchor: h-4f7b69d212796771 -/
theorem forestRemainderPMF_exact (n s : ℕ) (hns : 2*s<n) :
    (forestRemainderPMF n s).toReal =
      forestCriticalMass s * criticalUnrootedTreeWeight (n-s) / forestCriticalMass n := by
  rw [forestRemainderPMF_real_count,forestRemainder_event_count n s hns,
    forestCriticalMass_actual,forestCriticalMass_actual,criticalUnrootedTreeWeight_count,Nat.cast_mul,Nat.cast_mul]
  have hfact : (n.choose s:ℝ)*(s.factorial:ℝ)*((n-s).factorial:ℝ)=(n.factorial:ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial (by omega : s≤n)
  have hpow : treeRho^s*treeRho^(n-s)=treeRho^n := by rw [←pow_add,Nat.add_sub_of_le (by omega : s≤n)]
  have hden : (Nat.card (UnrootedLabelledForest (Fin n)):ℝ)≠0 := by
    rw [←uniformForestTotal_count]
    exact (unrootedForestWeightSum_pos n (by norm_num)).ne'
  have hρ : treeRho^n≠0 := (pow_pos treeRho_pos _).ne'
  have hs : (s.factorial:ℝ)≠0 := by positivity
  have ht : ((n-s).factorial:ℝ)≠0 := by positivity
  have hf : (n.factorial:ℝ)≠0 := by positivity
  rw [←hfact]
  field_simp
  rw [←hpow]
  ring

/-- Math Workspace anchor: h-4f7b69d212796771 -/
def forestRemainderLimitMass (s : ℕ) : ℝ := Real.exp (-1/2)*forestCriticalMass s

/-- Math Workspace anchor: h-4f7b69d212796771 -/
theorem forestRemainderLimitMass_hasSum : HasSum forestRemainderLimitMass 1 := by
  have hs := forestCriticalMass_total.1
  have he := hs.hasSum.mul_left (Real.exp (-1/2))
  rw [forestCriticalMass_total.2,show (-1/2:ℝ)=-(1/2) by ring,Real.exp_neg,inv_mul_cancel₀ (Real.exp_ne_zero _)] at he
  have hf : forestRemainderLimitMass = (fun i => (Real.exp (1/2))⁻¹ * forestCriticalMass i) := by
    funext i
    unfold forestRemainderLimitMass
    rw [show (-1/2:ℝ)=-(1/2) by ring,Real.exp_neg]
  rw [hf]
  exact he

/-- Math Workspace anchor: h-4f7b69d212796771 -/
def forestRemainderLimitPMF : PMF ℕ :=
  ⟨fun s => ENNReal.ofReal (forestRemainderLimitMass s),by
    have hs := forestRemainderLimitMass_hasSum
    have hsum : (∑' s, ENNReal.ofReal (forestRemainderLimitMass s))=1 := by
      rw [←ENNReal.ofReal_tsum_of_nonneg (fun s => (show 0≤forestRemainderLimitMass s from mul_nonneg (Real.exp_pos _).le
        (forestCriticalMass_pos s).le)) hs.summable,hs.tsum_eq]
      norm_num
    rw [←hsum]
    exact ENNReal.summable.hasSum⟩

/-- Math Workspace anchor: h-4f7b69d212796771 -/
theorem forestRemainderLimitPMF_real (s : ℕ) :
    (forestRemainderLimitPMF s).toReal=forestRemainderLimitMass s :=
  ENNReal.toReal_ofReal (mul_nonneg (Real.exp_pos _).le (forestCriticalMass_pos s).le)

/-- Math Workspace anchor: h-4f7b69d212796771 -/
theorem forestRemainderPMF_pointwise (s : ℕ) :
    Tendsto (fun n => (forestRemainderPMF n s).toReal) atTop
      (𝓝 (forestRemainderLimitPMF s).toReal) := by
  rw [forestRemainderLimitPMF_real]
  have htail : criticalUnrootedTreeWeight ~[atTop] (fun n : ℕ => 1/Real.sqrt (2*Real.pi)*(n:ℝ)^(-(5/2):ℝ)) := by
    have he : (fun n : ℕ => 1/Real.sqrt (2*Real.pi)*(n:ℝ)^(-(5/2):ℝ))=
        unrootedTreeStirlingMain := by
      funext n
      unfold unrootedTreeStirlingMain
      rw [show (-(5/2):ℝ)=(-5/2:ℝ) by ring]
    rw [he]
    exact criticalUnrootedTreeWeight_stirling
  have ht := powerTail_shift_ratio (by positivity : 0<1/Real.sqrt (2*Real.pi)) htail s
  have ht' := (ht.const_mul (forestCriticalMass s)).div forestCriticalMass_limit (Real.exp_ne_zero _)
  simp only [mul_one] at ht'
  have he : forestCriticalMass s/Real.exp (1/2)=forestRemainderLimitMass s := by
    unfold forestRemainderLimitMass
    rw [show (-1/2:ℝ)=-(1/2) by ring,Real.exp_neg,div_eq_mul_inv,mul_comm]
  rw [he] at ht'
  apply ht'.congr'
  filter_upwards [eventually_gt_atTop (2*s)] with n hn
  rw [forestRemainderPMF_exact n s hn]
  have hu := (criticalUnrootedTreeWeight_pos n (by omega)).ne'
  have ha := (forestCriticalMass_pos n).ne'
  change forestCriticalMass s * (criticalUnrootedTreeWeight (n-s) / criticalUnrootedTreeWeight n) /
    (forestCriticalMass n / criticalUnrootedTreeWeight n) = _
  field_simp


/-- Math Workspace anchor: h-4f7b69d212796771 -/
theorem forestRemainder_min_summable (n : ℕ) :
    Summable (fun s => min (forestRemainderPMF n s).toReal (forestRemainderLimitPMF s).toReal) := by
  exact Summable.of_nonneg_of_le (fun _ => le_min ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
    (fun _ => min_le_right _ _) (forestPMF_real_hasSum forestRemainderLimitPMF).summable

/-- Math Workspace anchor: h-4f7b69d212796771 -/
theorem forestRemainder_min_limit :
    Tendsto (fun n => ∑' s, min (forestRemainderPMF n s).toReal (forestRemainderLimitPMF s).toReal)
      atTop (𝓝 1) := by
  rw [←(forestPMF_real_hasSum forestRemainderLimitPMF).tsum_eq]
  apply tendsto_tsum_of_dominated_convergence
    (bound:=fun s => (forestRemainderLimitPMF s).toReal) (forestPMF_real_hasSum _).summable
  · intro s
    simpa only [min_self] using (forestRemainderPMF_pointwise s).min
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (forestRemainderLimitPMF s).toReal)
        atTop (𝓝 (forestRemainderLimitPMF s).toReal))
  · filter_upwards with n s
    rw [Real.norm_eq_abs,abs_of_nonneg (le_min ENNReal.toReal_nonneg ENNReal.toReal_nonneg)]
    exact min_le_right _ _

/-- Math Workspace anchor: h-4f7b69d212796771 -/
theorem forestRemainder_abs_summable (n : ℕ) :
    Summable (fun s => |(forestRemainderPMF n s).toReal-(forestRemainderLimitPMF s).toReal|) := by
  apply Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun s => ?_)
    ((forestPMF_real_hasSum (forestRemainderPMF n)).summable.add
      (forestPMF_real_hasSum forestRemainderLimitPMF).summable)
  simpa only [abs_of_nonneg ENNReal.toReal_nonneg] using
    abs_sub (forestRemainderPMF n s).toReal (forestRemainderLimitPMF s).toReal

/-- Math Workspace anchor: h-4f7b69d212796771 -/
theorem forestRemainder_abs_identity (n : ℕ) :
    (∑' s, |(forestRemainderPMF n s).toReal-(forestRemainderLimitPMF s).toReal|)=
      2-2*(∑' s, min (forestRemainderPMF n s).toReal (forestRemainderLimitPMF s).toReal) := by
  have hp := forestPMF_real_hasSum (forestRemainderPMF n)
  have hq := forestPMF_real_hasSum forestRemainderLimitPMF
  have hm := forestRemainder_min_summable n
  have he (s : ℕ) : |(forestRemainderPMF n s).toReal-(forestRemainderLimitPMF s).toReal|=
      (forestRemainderPMF n s).toReal+(forestRemainderLimitPMF s).toReal-
       2*min (forestRemainderPMF n s).toReal (forestRemainderLimitPMF s).toReal := by
    rcases le_total (forestRemainderPMF n s).toReal (forestRemainderLimitPMF s).toReal with h|h
    · rw [min_eq_left h,abs_of_nonpos (sub_nonpos.mpr h)]
      ring
    · rw [min_eq_right h,abs_of_nonneg (sub_nonneg.mpr h)]
      ring
  simp_rw [he]
  rw [(hp.summable.add hq.summable).tsum_sub (hm.mul_left 2),
    hp.summable.tsum_add hq.summable,tsum_mul_left,hp.tsum_eq,hq.tsum_eq]
  ring

/-- Math Workspace anchor: h-4f7b69d212796771 -/
theorem forestRemainder_distribution_L1 :
    Tendsto (fun n => ∑' s, |(forestRemainderPMF n s).toReal-(forestRemainderLimitPMF s).toReal|)
      atTop (𝓝 0) := by
  simp_rw [forestRemainder_abs_identity]
  have h := (tendsto_const_nhds : Tendsto (fun _ : ℕ => (2:ℝ)) atTop (𝓝 2)).sub
    ((tendsto_const_nhds : Tendsto (fun _ : ℕ => (2:ℝ)) atTop (𝓝 2)).mul forestRemainder_min_limit)
  norm_num at h
  exact h

/-- Math Workspace anchor: h-4f7b69d212796771 -/
theorem forestRemainder_event_error (n : ℕ) (S : Set ℕ) :
    |((forestRemainderPMF n).toMeasure S).toReal-(forestRemainderLimitPMF.toMeasure S).toReal| ≤
      ∑' s, |(forestRemainderPMF n s).toReal-(forestRemainderLimitPMF s).toReal| := by
  classical
  rw [forestPMF_event_real,forestPMF_event_real]
  simp only [Set.indicator]
  have hs : Summable (fun s => if s∈S then (forestRemainderPMF n s).toReal else 0) := by
    apply Summable.of_nonneg_of_le _ _ (forestPMF_real_hasSum (forestRemainderPMF n)).summable
    · intro s; split
      · exact ENNReal.toReal_nonneg
      · exact le_rfl
    · intro s; split
      · exact le_rfl
      · exact ENNReal.toReal_nonneg
  have ht : Summable (fun s => if s∈S then (forestRemainderLimitPMF s).toReal else 0) := by
    apply Summable.of_nonneg_of_le _ _ (forestPMF_real_hasSum forestRemainderLimitPMF).summable
    · intro s; split
      · exact ENNReal.toReal_nonneg
      · exact le_rfl
    · intro s; split
      · exact le_rfl
      · exact ENNReal.toReal_nonneg
  have hnorm := (hs.sub ht).norm
  rw [←hs.tsum_sub ht,←Real.norm_eq_abs]
  calc
    _ ≤ ∑' s, ‖(if s∈S then (forestRemainderPMF n s).toReal else 0)-
      (if s∈S then (forestRemainderLimitPMF s).toReal else 0)‖ := norm_tsum_le_tsum_norm hnorm
    _ ≤ _ := by
      apply Summable.tsum_le_tsum _ hnorm (forestRemainder_abs_summable n)
      intro s
      by_cases hs : s∈S <;> simp [hs,Real.norm_eq_abs]

/-- Math Workspace anchor: h-4f7b69d212796771 -/
theorem forestRemainder_event_limit (S : Set ℕ) :
    Tendsto (fun n => ((forestRemainderPMF n).toMeasure S).toReal)
      atTop (𝓝 ((forestRemainderLimitPMF.toMeasure S).toReal)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  apply squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) forestRemainder_distribution_L1
  simpa only [Real.norm_eq_abs] using forestRemainder_event_error n S

/-- Math Workspace anchor: h-4f7b69d212796771 -/
theorem forestRemainder_tight (ε : ℝ) (hε : 0<ε) :
    ∃ L : ℕ, ∀ᶠ n in atTop, 1-ε<((forestRemainderPMF n).toMeasure (range L : Set ℕ)).toReal := by
  have ht : Tendsto (fun L => ∑ s∈range L,(forestRemainderLimitPMF s).toReal) atTop (𝓝 1) :=
    (forestPMF_real_hasSum forestRemainderLimitPMF).tendsto_sum_nat
  obtain ⟨L,hL⟩ := (ht.eventually (eventually_gt_nhds (show 1-ε< (1:ℝ) by linarith))).exists
  have hL' : 1-ε < (forestRemainderLimitPMF.toMeasure (range L : Set ℕ)).toReal := by
    rw [PMF.toMeasure_apply_finset,ENNReal.toReal_sum (fun s _ => forestRemainderLimitPMF.apply_ne_top s)]
    exact hL
  exact ⟨L,(forestRemainder_event_limit (range L : Set ℕ)).eventually (eventually_gt_nhds hL')⟩

/-- The actual connected-component partition has a unique maximal-size block. Math Workspace anchor: h-4f7b69d212796771 -/
def forestUniqueLargest (n : ℕ) (A : UnrootedLabelledForest (Fin n)) : Prop :=
  ∃! B : Finset (Fin n), B∈(forestPartition A.val).parts ∧ B.card=forestLargestSize n A

/-- Math Workspace anchor: h-4f7b69d212796771 -/
theorem forestUniqueLargest_of_small (n : ℕ) (A : UnrootedLabelledForest (Fin n))
    (h : 2*forestRemainderSize n A<n) :
    forestUniqueLargest n A := by
  let s := forestRemainderSize n A
  let P := forestPartition A.val
  have hmax : forestLargestSize n A=n-s := by
    have hbound := forestLargestSize_le n A
    dsimp [s,forestRemainderSize]
    omega
  have he : P.parts.sup Finset.card=n-s := hmax
  obtain ⟨B,hB,hBc⟩ := forestPartition_max_exists h P he
  refine ⟨B,⟨hB,hBc.trans hmax.symm⟩,?_⟩
  intro C hC
  exact forestPartition_large_block_unique h P hC.1 hB (hC.2.trans hmax) hBc

open MeasureTheory in
/-- Math Workspace anchor: h-4f7b69d212796771 -/
def forestUniqueLargestProb (n : ℕ) : ℝ :=
  letI : MeasurableSpace (UnrootedLabelledForest (Fin n)) := ⊤
  ((weightedForestGraphPMF n 1 (by norm_num)).toMeasure {A | forestUniqueLargest n A}).toReal

open MeasureTheory in
/-- Math Workspace anchor: h-4f7b69d212796771 -/
theorem forestUniqueLargestProb_bound (n L : ℕ) (h : 2*L<n) :
    ((forestRemainderPMF n).toMeasure (range L : Set ℕ)).toReal ≤ forestUniqueLargestProb n := by
  letI : MeasurableSpace (UnrootedLabelledForest (Fin n)) := ⊤
  letI : MeasurableSingletonClass (UnrootedLabelledForest (Fin n)) := ⟨fun _ => trivial⟩
  have hm : Measurable (forestRemainderSize n) := measurable_from_top
  have hmeas : MeasurableSet (range L : Set ℕ) := (range L).finite_toSet.measurableSet
  rw [forestRemainderPMF,PMF.toMeasure_map_apply _ _ _ hm hmeas]
  unfold forestUniqueLargestProb
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono
  intro A hA
  apply forestUniqueLargest_of_small
  have hr : forestRemainderSize n A<L := mem_range.mp hA
  omega

open MeasureTheory in
/-- Math Workspace anchor: h-4f7b69d212796771 -/
theorem forestUniqueLargestProb_le_one (n : ℕ) : forestUniqueLargestProb n ≤ 1 := by
  letI : MeasurableSpace (UnrootedLabelledForest (Fin n)) := ⊤
  letI : MeasurableSingletonClass (UnrootedLabelledForest (Fin n)) := ⟨fun _ => trivial⟩
  unfold forestUniqueLargestProb
  have h := measure_mono (μ := (weightedForestGraphPMF n 1 (by norm_num)).toMeasure)
    (Set.subset_univ {A | forestUniqueLargest n A})
  rw [measure_univ] at h
  exact ENNReal.toReal_le_of_le_ofReal (by norm_num) (by simpa using h)

/-- Math Workspace anchor: h-4f7b69d212796771 -/
theorem forestUniqueLargestProb_limit : Tendsto forestUniqueLargestProb atTop (𝓝 1) := by
  apply tendsto_order.2
  constructor
  · intro a ha
    obtain ⟨L,hL⟩ := forestRemainder_tight (1-a) (by linarith)
    filter_upwards [hL,eventually_gt_atTop (2*L)] with n hn hbig
    have hr := forestUniqueLargestProb_bound n L hbig
    linarith
  · intro b hb
    filter_upwards with n
    exact (forestUniqueLargestProb_le_one n).trans_lt hb

end
end MathLibrary.AnalyticCombinatorics
