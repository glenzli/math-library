import MathLibrary.AnalyticCombinatorics.UnrootedTreeCriticalMass
import MathLibrary.AnalyticCombinatorics.ForestContraction
import MathLibrary.AnalyticCombinatorics.PowerTailConvolution

namespace MathLibrary.AnalyticCombinatorics
open SimpleGraph Finset PowerSeries
open scoped BigOperators
noncomputable section

/-- Actual unrooted labelled forests, without marking a representative per component. Math Workspace anchor: h-4c3207ec7df94408 -/
def UnrootedLabelledForest (U : Type) := {G : SimpleGraph U // G.IsAcyclic}

/-- Math Workspace anchor: h-4c3207ec7df94408 -/
def UnrootedForestWithK (U : Type) (k : ℕ) :=
  {G : UnrootedLabelledForest U // Nat.card G.val.ConnectedComponent = k}

/-- Math Workspace anchor: h-4c3207ec7df94408 -/
def UnrootedTreePartition (U : Type) [Fintype U] [DecidableEq U] :=
  Σ P : Finpartition (univ : Finset U), (t : P.parts) → LabelledTree ↥t.val

/-- The existing rooted partition assembly can be used with temporary arbitrary
roots. They are not retained or counted in the unrooted forest. Math Workspace anchor: h-4c3207ec7df94408 -/
def unrootedPartition_chooseRoots {U : Type} [Fintype U] [DecidableEq U]
    (P : Finpartition (univ : Finset U))
    (D : (t : P.parts) → LabelledTree ↥t.val) (t : P.parts) : RootedLabelledTree ↥t.val :=
  (D t, ⟨(P.nonempty_of_mem_parts t.property).choose, (P.nonempty_of_mem_parts t.property).choose_spec⟩)

/-- Math Workspace anchor: h-4c3207ec7df94408 -/
def unrootedPartitionGraph {U : Type} [Fintype U] [DecidableEq U]
    (P : Finpartition (univ : Finset U))
    (D : (t : P.parts) → LabelledTree ↥t.val) : SimpleGraph U :=
  treePartitionGraph P (unrootedPartition_chooseRoots P D)

/-- Math Workspace anchor: h-4c3207ec7df94408 -/
theorem unrootedPartitionGraph_induce {U : Type} [Fintype U] [DecidableEq U]
    (P : Finpartition (univ : Finset U)) (D : (t : P.parts) → LabelledTree ↥t.val)
    (t : P.parts) :
    (unrootedPartitionGraph P D).induce (t.val : Set U) = (D t).val :=
  treePartitionGraph_induce P (unrootedPartition_chooseRoots P D) t

/-- Math Workspace anchor: h-4c3207ec7df94408 -/
theorem unrootedPartitionGraph_partition {U : Type} [Fintype U] [DecidableEq U]
    (P : Finpartition (univ : Finset U)) (D : (t : P.parts) → LabelledTree ↥t.val) :
    forestPartition (unrootedPartitionGraph P D) = P :=
  treePartitionGraph_partition P (unrootedPartition_chooseRoots P D)

/-- Math Workspace anchor: h-4c3207ec7df94408 -/
def unrootedPartition_toForest {U : Type} [Fintype U] [DecidableEq U]
    (Q : UnrootedTreePartition U) : UnrootedLabelledForest U :=
  ⟨unrootedPartitionGraph Q.1 Q.2, treePartitionGraph_acyclic Q.1 (unrootedPartition_chooseRoots Q.1 Q.2)⟩

/-- Math Workspace anchor: h-4c3207ec7df94408 -/
def unrootedForest_asPartition {U : Type} [Fintype U] [DecidableEq U]
    (A : UnrootedLabelledForest U) : UnrootedTreePartition U :=
  ⟨forestPartition A.val, fun t => ⟨A.val.induce (t.val : Set U), forestPartition_induce_tree A.val A.property t⟩⟩

/-- Math Workspace anchor: h-4c3207ec7df94408 -/
theorem unrootedForest_asPartition_graph {U : Type} [Fintype U] [DecidableEq U]
    (A : UnrootedLabelledForest U) :
    unrootedPartitionGraph (unrootedForest_asPartition A).1 (unrootedForest_asPartition A).2 = A.val := by
  ext a b
  let P := forestPartition A.val
  change (∃ t : P.parts, ∃ ha : a∈t.val, ∃ hb : b∈t.val, A.val.Adj a b) ↔ A.val.Adj a b
  constructor
  · rintro ⟨t,ha,hb,h⟩
    exact h
  · intro h
    let t : P.parts := ⟨P.part a,P.part_mem.mpr (mem_univ _)⟩
    exact ⟨t,P.mem_part (mem_univ _),(forestPartition_mem_part A.val a b).mpr h.reachable,h⟩

/-- Forgetting the artificial roots recovers exactly the unrooted partition;
the graph components are precisely its blocks. Math Workspace anchor: h-4c3207ec7df94408 -/
def unrootedForestPartitionEquiv {U : Type} [Fintype U] [DecidableEq U] :
    UnrootedTreePartition U ≃ UnrootedLabelledForest U :=
  Equiv.ofBijective unrootedPartition_toForest (by
    constructor
    · intro A B h
      have hF : unrootedPartitionGraph A.1 A.2 = unrootedPartitionGraph B.1 B.2 :=
        congrArg (fun X : UnrootedLabelledForest U => X.val) h
      have hP : A.1=B.1 := by
        calc
          _ = forestPartition (unrootedPartitionGraph A.1 A.2) := (unrootedPartitionGraph_partition A.1 A.2).symm
          _ = forestPartition (unrootedPartitionGraph B.1 B.2) := congrArg forestPartition hF
          _ = _ := unrootedPartitionGraph_partition B.1 B.2
      rcases A with ⟨P,D⟩
      rcases B with ⟨Q,E⟩
      change P=Q at hP
      subst Q
      congr 1
      funext t
      apply Subtype.ext
      exact (unrootedPartitionGraph_induce P D t).symm.trans
        ((congrArg (fun G : SimpleGraph U => G.induce (t.val : Set U)) hF).trans (unrootedPartitionGraph_induce P E t))
    · intro A
      exact ⟨unrootedForest_asPartition A, Subtype.ext (unrootedForest_asPartition_graph A)⟩)

/-- Math Workspace anchor: h-4c3207ec7df94408 -/
theorem unrootedPartition_components_card {U : Type} [Fintype U] [DecidableEq U]
    (Q : UnrootedTreePartition U) :
    Nat.card (unrootedPartition_toForest Q).val.ConnectedComponent=Q.1.parts.card := by
  exact treePartition_toForest_components_card ⟨Q.1,unrootedPartition_chooseRoots Q.1 Q.2⟩

/-- Math Workspace anchor: h-4c3207ec7df94408 -/
def unrootedTreeClass : LabelledClass where
  obj := LabelledTree
  finite := labelledTree_finite
  relabel := labelledTree_relabel
  relabel_refl α := by
    intro _
    apply Equiv.ext
    intro a
    apply Subtype.ext
    ext u v
    rfl
  relabel_trans e f := by
    apply Equiv.ext
    intro a
    apply Subtype.ext
    ext u v
    rfl

/-- Math Workspace anchor: h-4c3207ec7df94408 -/
theorem unrootedTreeClass_zero : unrootedTreeClass.count 0 = 0 := labelledTreeCount_zero

/-- Math Workspace anchor: h-4c3207ec7df94408 -/
theorem unrootedTreeClass_egf : unrootedTreeClass.egf = unrootedTreeEGF := rfl

/-- Math Workspace anchor: h-4c3207ec7df94408 -/
def unrootedBlockPartition_equiv {U : Type} [Fintype U] [DecidableEq U] (k : ℕ) :
    UnorderedDecorated unrootedTreeClass (univ : Finset U) k ≃
      {Q : UnrootedTreePartition U // Q.1.parts.card=k} where
  toFun p := ⟨⟨p.1.val,p.2⟩,p.1.property⟩
  invFun Q := ⟨⟨Q.val.1,Q.property⟩,Q.val.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Math Workspace anchor: h-4c3207ec7df94408 -/
def unrootedForestWithK_equiv {U : Type} [Fintype U] [DecidableEq U] (k : ℕ) :
    UnorderedDecorated unrootedTreeClass (univ : Finset U) k ≃ UnrootedForestWithK U k :=
  (unrootedBlockPartition_equiv k).trans (Equiv.subtypeEquiv unrootedForestPartitionEquiv
    (fun Q => by change Q.1.parts.card=k ↔ Nat.card (unrootedPartition_toForest Q).val.ConnectedComponent=k
                 rw [unrootedPartition_components_card]))

/-- Math Workspace anchor: h-4c3207ec7df94408 -/
def unrootedForestByKCount (n k : ℕ) : ℕ :=
  Nat.card (UnrootedForestWithK (Fin n) k)

/-- Genuine coefficient identity from the unordered component decomposition. Math Workspace anchor: h-4c3207ec7df94408 -/
theorem unrootedForestWithK_egf (k : ℕ) :
    countEGF (fun n => unrootedForestByKCount n k) =
      unrootedTreeEGF^k * C ((k.factorial:ℚ)⁻¹) := by
  have h := unorderedBlock_egf unrootedTreeClass unrootedTreeClass_zero k
  rw [← unrootedTreeClass_egf]
  convert h using 1
  apply congrArg countEGF
  funext n
  classical
  exact (Nat.card_congr (unrootedForestWithK_equiv (U:=Fin n) k)).symm

/-- Math Workspace anchor: h-4c3207ec7df94408 -/
theorem unrootedForestWithK_coeff (n k : ℕ) :
    (unrootedForestByKCount n k : ℚ) / (n.factorial:ℚ) =
      coeff n (unrootedTreeEGF^k) / (k.factorial:ℚ) := by
  have h := congrArg (coeff n) (unrootedForestWithK_egf k)
  simpa [div_eq_mul_inv,coeff_mul_C] using h


/-- A simple graph with at most two edges cannot contain an actual cycle. Math Workspace anchor: h-4c3207ec7df94408 -/
theorem unrootedForest_two_edges_acyclic {V : Type} [Finite V] (G : SimpleGraph V)
    (h : Nat.card G.edgeSet ≤ 2) : G.IsAcyclic := by
  classical
  letI : Fintype G.edgeSet := Fintype.ofFinite _
  intro x p hp
  have hh : p.edges.toFinset ⊆ G.edgeFinset := by
    intro e he
    exact mem_edgeFinset.mpr (p.edges_subset_edgeSet (List.mem_toFinset.mp he))
  have hcard := Finset.card_le_card hh
  rw [List.toFinset_card_of_nodup hp.1.edges_nodup, Walk.length_edges, edgeFinset_card,
    ← Nat.card_eq_fintype_card] at hcard
  have hl := hp.three_le_length
  omega

/-- Actual edge selections of size m among the six possible edges on four labels. Math Workspace anchor: h-4c3207ec7df94408 -/
def FourForestEdgeSelection (m : ℕ) :=
  ↥((⊤ : SimpleGraph (Fin 4)).edgeFinset.powersetCard m)

/-- Math Workspace anchor: h-4c3207ec7df94408 -/
def fourForestSelectionGraph {m : ℕ} (S : FourForestEdgeSelection m) : SimpleGraph (Fin 4) :=
  fromEdgeSet (S.val : Set (Sym2 (Fin 4)))

/-- Math Workspace anchor: h-4c3207ec7df94408 -/
theorem fourForestSelectionGraph_edgeSet {m : ℕ} (S : FourForestEdgeSelection m) :
    (fourForestSelectionGraph S).edgeSet = (S.val : Set (Sym2 (Fin 4))) := by
  rw [fourForestSelectionGraph,edgeSet_fromEdgeSet]
  ext e
  constructor
  · intro he
    exact he.1
  · intro he
    refine ⟨he,?_⟩
    have he₁ := (Finset.mem_powersetCard.mp S.property).1 he
    have he₂ := (mem_edgeFinset.mp he₁ : e ∈ (⊤ : SimpleGraph (Fin 4)).edgeSet)
    rw [edgeSet_top] at he₂
    exact he₂

/-- Math Workspace anchor: h-4c3207ec7df94408 -/
theorem fourForestSelectionGraph_edgeCard {m : ℕ} (S : FourForestEdgeSelection m) :
    Nat.card (fourForestSelectionGraph S).edgeSet = m := by
  rw [fourForestSelectionGraph_edgeSet]
  change Nat.card ↥S.val = m
  rw [Nat.card_eq_fintype_card,Fintype.card_coe]
  exact (Finset.mem_powersetCard.mp S.property).2

/-- Math Workspace anchor: h-4c3207ec7df94408 -/
theorem fourForestSelectionGraph_isAcyclic {m : ℕ} (hm : m≤2) (S : FourForestEdgeSelection m) :
    (fourForestSelectionGraph S).IsAcyclic :=
  unrootedForest_two_edges_acyclic _ (by rw [fourForestSelectionGraph_edgeCard]; exact hm)

/-- Math Workspace anchor: h-4c3207ec7df94408 -/
def fourForestSelectionEquiv (k : ℕ) (hk : 2≤k) (hk' : k≤4) :
    FourForestEdgeSelection (4-k) ≃ UnrootedForestWithK (Fin 4) k :=
  Equiv.ofBijective
    (fun S => ⟨⟨fourForestSelectionGraph S, fourForestSelectionGraph_isAcyclic (by omega) S⟩, by
      have h := forestEdge_count (fourForestSelectionGraph_isAcyclic (by omega) S)
      rw [fourForestSelectionGraph_edgeCard, Nat.card_fin] at h
      change Nat.card (fourForestSelectionGraph S).ConnectedComponent = k
      unfold forestComponentCount at h
      omega⟩) (by
        constructor
        · intro S T h
          apply Subtype.ext
          apply Finset.coe_inj.mp
          rw [← fourForestSelectionGraph_edgeSet S, ← fourForestSelectionGraph_edgeSet T]
          exact congrArg (fun G : UnrootedForestWithK (Fin 4) k => G.val.val.edgeSet) h
        · intro A
          classical
          letI : Fintype A.val.val.edgeSet := Fintype.ofFinite _
          let S := A.val.val.edgeFinset
          have hc := forestEdge_count A.val.property
          rw [Nat.card_fin] at hc
          unfold forestComponentCount at hc
          have hA := A.property
          let T : FourForestEdgeSelection (4-k) := ⟨S,Finset.mem_powersetCard.mpr
            ⟨edgeFinset_mono (G₁:=A.val.val) (G₂:=⊤) le_top, by
              change A.val.val.edgeFinset.card=4-k
              rw [edgeFinset_card,← Nat.card_eq_fintype_card]
              omega⟩⟩
          refine ⟨T,?_⟩
          apply Subtype.ext
          apply Subtype.ext
          change fourForestSelectionGraph T = A.val.val
          apply edgeSet_injective
          rw [fourForestSelectionGraph_edgeSet]
          exact Set.coe_toFinset _)

/-- Math Workspace anchor: h-4c3207ec7df94408 -/
theorem fourForestEdgeSelection_count (m : ℕ) :
    Nat.card (FourForestEdgeSelection m) = (6:ℕ).choose m := by
  classical
  change Nat.card ↥((⊤ : SimpleGraph (Fin 4)).edgeFinset.powersetCard m) = _
  rw [Nat.card_eq_fintype_card, Fintype.card_coe, Finset.card_powersetCard,
    card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
  rfl

/-- Math Workspace anchor: h-4c3207ec7df94408 -/
theorem fourForestCount_by_edges (k : ℕ) (hk : 2≤k) (hk' : k≤4) :
    unrootedForestByKCount 4 k = (6:ℕ).choose (4-k) :=
  (Nat.card_congr (fourForestSelectionEquiv k hk hk')).symm.trans (fourForestEdgeSelection_count (4-k))

/-- Math Workspace anchor: h-4c3207ec7df94408 -/
def unrootedForestOneComponentEquiv (V : Type) [Finite V] :
    UnrootedForestWithK V 1 ≃ LabelledTree V where
  toFun A := ⟨A.val.val, forestOneComponent_isTree A.val.property A.property⟩
  invFun T := ⟨⟨T.val, T.property.isAcyclic⟩, by
    have hc := T.property.connected
    letI : Subsingleton T.val.ConnectedComponent := ⟨fun a b => by
      obtain ⟨x,hx⟩ := a.exists_rep
      obtain ⟨y,hy⟩ := b.exists_rep
      rw [←hx,←hy]
      exact ConnectedComponent.sound (hc x y)⟩
    letI : Nonempty V := hc.nonempty
    letI : Nonempty T.val.ConnectedComponent := ⟨T.val.connectedComponentMk (Classical.choice inferInstance)⟩
    letI : Unique T.val.ConnectedComponent := uniqueOfSubsingleton (Classical.choice (inferInstance : Nonempty T.val.ConnectedComponent))
    exact Nat.card_unique⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Math Workspace anchor: h-4c3207ec7df94408 -/
theorem unrootedForestCount_one_component (n : ℕ) :
    unrootedForestByKCount n 1 = labelledTreeCount n :=
  Nat.card_congr (unrootedForestOneComponentEquiv (Fin n))

/-- Math Workspace anchor: h-4c3207ec7df94408 -/
theorem fourForest_actual_counts :
    unrootedForestByKCount 4 1=16 ∧ unrootedForestByKCount 4 2=15 ∧
    unrootedForestByKCount 4 3=6 ∧ unrootedForestByKCount 4 4=1 := by
  rw [unrootedForestCount_one_component, unrootedTree_first_counts.2.2.2,
    fourForestCount_by_edges 2 (by decide) (by decide),
    fourForestCount_by_edges 3 (by decide) (by decide),
    fourForestCount_by_edges 4 (by decide) (by decide)]
  decide


/-- Coefficient recurrence independent of the finite graph enumeration. Math Workspace anchor: h-4c3207ec7df94408 -/
theorem unrootedTreePower_coeff_succ (n k : ℕ) :
    coeff n (unrootedTreeEGF^(k+1)) =
      ∑ i ∈ Finset.range (n+1), coeff i (unrootedTreeEGF^k) * coeff (n-i) unrootedTreeEGF := by
  rw [pow_succ,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => coeff i (unrootedTreeEGF^k) * coeff j unrootedTreeEGF)]

/-- Math Workspace anchor: h-4c3207ec7df94408 -/
theorem unrootedTree_coeff_zero : coeff 0 unrootedTreeEGF = 0 := by
  rw [PowerSeries.coeff_zero_eq_constantCoeff]
  exact unrootedTreeEGF_constant

/-- Independent expansion of U(z)^k/k! at degree four. Math Workspace anchor: h-4c3207ec7df94408 -/
theorem fourForest_power_coefficients :
    coeff 4 (unrootedTreeEGF^1)=2/3 ∧ coeff 4 (unrootedTreeEGF^2)=5/4 ∧
    coeff 4 (unrootedTreeEGF^3)=3/2 ∧ coeff 4 (unrootedTreeEGF^4)=1 := by
  have h0 := unrootedTree_coeff_zero
  obtain ⟨h1,h2,h3,h4⟩ := unrootedTree_first_coeffs
  constructor
  · simpa only [pow_one] using h4
  · constructor
    · rw [show (2:ℕ)=1+1 by rfl,unrootedTreePower_coeff_succ]
      norm_num [Finset.sum_range_succ,pow_one,h0,h1,h2,h3,h4]
    · constructor
      · rw [show (3:ℕ)=2+1 by rfl,unrootedTreePower_coeff_succ]
        norm_num [Finset.sum_range_succ,pow_one,h0,h1,h2,h3,h4,
          show (2:ℕ)=1+1 by rfl, unrootedTreePower_coeff_succ]
      · rw [show (4:ℕ)=3+1 by rfl,unrootedTreePower_coeff_succ]
        norm_num [Finset.sum_range_succ,pow_one,h0,h1,h2,h3,h4,
          show (3:ℕ)=2+1 by rfl,show (2:ℕ)=1+1 by rfl, unrootedTreePower_coeff_succ]

/-- Exact graph-independent coefficient calculation gives the four graph counts again. Math Workspace anchor: h-4c3207ec7df94408 -/
theorem fourForest_EGF_checks :
    ((4:ℕ).factorial:ℚ)*coeff 4 (unrootedTreeEGF^1)/((1:ℕ).factorial:ℚ)=16 ∧
    ((4:ℕ).factorial:ℚ)*coeff 4 (unrootedTreeEGF^2)/((2:ℕ).factorial:ℚ)=15 ∧
    ((4:ℕ).factorial:ℚ)*coeff 4 (unrootedTreeEGF^3)/((3:ℕ).factorial:ℚ)=6 ∧
    ((4:ℕ).factorial:ℚ)*coeff 4 (unrootedTreeEGF^4)/((4:ℕ).factorial:ℚ)=1 := by
  obtain ⟨h1,h2,h3,h4⟩ := fourForest_power_coefficients
  simp only [pow_one] at h1
  norm_num [h1,h2,h3,h4,Nat.factorial]

/-- Math Workspace anchor: h-4c3207ec7df94408 -/
def unrootedForestFourScaledWeight (y : ℝ) : ℝ :=
  ∑ k ∈ Finset.range 5, (unrootedForestByKCount 4 k:ℝ)*y^k * treeRho^4/((4:ℕ).factorial:ℝ)

/-- Math Workspace anchor: h-4c3207ec7df94408 -/
theorem fourForest_no_zero_components : unrootedForestByKCount 4 0 = 0 := by
  letI : IsEmpty (UnrootedForestWithK (Fin 4) 0) := ⟨fun A => by
    letI : Nonempty A.val.val.ConnectedComponent := ⟨A.val.val.connectedComponentMk 0⟩
    have h : 0<Nat.card A.val.val.ConnectedComponent := Nat.card_pos
    rw [A.property] at h
    omega⟩
  exact Nat.card_eq_zero.mpr (Or.inl inferInstance)

/-- Math Workspace anchor: h-4c3207ec7df94408 -/
theorem fourForest_scaled_polynomial (y : ℝ) :
    unrootedForestFourScaledWeight y =
      (16*y+15*y^2+6*y^3+y^4)*treeRho^4/((4:ℕ).factorial:ℝ) := by
  unfold unrootedForestFourScaledWeight
  obtain ⟨h1,h2,h3,h4⟩ := fourForest_actual_counts
  norm_num [Finset.sum_range_succ,fourForest_no_zero_components,h1,h2,h3,h4,Nat.factorial]
  ring


/-- Math Workspace anchor: h-4c3207ec7df94408 -/
theorem unrootedForest_component_bound {U : Type} [Fintype U] [DecidableEq U]
    (A : UnrootedLabelledForest U) :
    Nat.card A.val.ConnectedComponent ≤ Fintype.card U := by
  let Q := unrootedForestPartitionEquiv.symm A
  have hQ : unrootedPartition_toForest Q = A := unrootedForestPartitionEquiv.apply_symm_apply A
  have hcard := unrootedPartition_components_card Q
  rw [hQ] at hcard
  rw [hcard]
  simpa only [Finset.card_univ] using Q.1.card_parts_le_card

/-- Math Workspace anchor: h-4c3207ec7df94408 -/
theorem unrootedForest_count_of_gt (n k : ℕ) (h : n<k) : unrootedForestByKCount n k=0 := by
  classical
  letI : IsEmpty (UnrootedForestWithK (Fin n) k) := ⟨fun A => by
    have hA := unrootedForest_component_bound A.val
    rw [A.property,Fintype.card_fin] at hA
    omega⟩
  exact Nat.card_eq_zero.mpr (Or.inl inferInstance)

/-- Math Workspace anchor: h-4c3207ec7df94408 -/
theorem criticalUnrootedTreePower_coeff (k n : ℕ) :
    powerTailConvPow criticalUnrootedTreeWeight k n =
      (coeff n (unrootedTreeEGF^k):ℚ)*treeRho^n := by
  induction k generalizing n with
  | zero =>
      by_cases hn : n=0
      · simp [powerTailConvPow, hn]
      · simp [powerTailConvPow, hn, PowerSeries.coeff_one]
  | succ k ih =>
      rw [powerTailConvPow, powerTailConvolution_range, unrootedTreePower_coeff_succ]
      push_cast
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i hi
      have hsplit : i+(n-i)=n := by have := Finset.mem_range.mp hi; omega
      have hpow : treeRho^n=treeRho^i*treeRho^(n-i) := by rw [←pow_add,hsplit]
      rw [ih,criticalUnrootedTreeWeight,hpow]
      ring

/-- Actual graph count multiplied by the critical EGF normalization. Math Workspace anchor: h-4c3207ec7df94408 -/
def unrootedForestScaledCount (n k : ℕ) : ℝ :=
  (unrootedForestByKCount n k:ℝ) / (n.factorial:ℝ) * treeRho^n

/-- Math Workspace anchor: h-4c3207ec7df94408 -/
theorem unrootedForestScaledCount_convolution (n k : ℕ) :
    unrootedForestScaledCount n k =
      powerTailConvPow criticalUnrootedTreeWeight k n / (k.factorial:ℝ) := by
  rw [unrootedForestScaledCount,criticalUnrootedTreePower_coeff]
  have h := congrArg (fun x : ℚ => (x:ℝ)) (unrootedForestWithK_coeff n k)
  push_cast at h
  rw [h]
  ring

/-- Math Workspace anchor: h-4c3207ec7df94408 -/
theorem unrootedForestScaledCount_of_gt (n k : ℕ) (h : n<k) :
    unrootedForestScaledCount n k=0 := by
  simp [unrootedForestScaledCount, unrootedForest_count_of_gt n k h]


/-- Math Workspace anchor: h-4c3207ec7df94408 -/
instance unrootedLabelledForest_finite (U : Type) [Finite U] : Finite (UnrootedLabelledForest U) := by
  unfold UnrootedLabelledForest
  infer_instance

/-- Math Workspace anchor: h-4c3207ec7df94408 -/
instance unrootedForestWithK_finite (U : Type) [Finite U] (k : ℕ) : Finite (UnrootedForestWithK U k) := by
  unfold UnrootedForestWithK
  infer_instance

/-- Math Workspace anchor: h-4c3207ec7df94408 -/
noncomputable instance unrootedLabelledForest_fintype (U : Type) [Finite U] :
    Fintype (UnrootedLabelledForest U) := Fintype.ofFinite _

/-- Math Workspace anchor: h-4c3207ec7df94408 -/
noncomputable instance unrootedForestWithK_fintype (U : Type) [Finite U] (k : ℕ) :
    Fintype (UnrootedForestWithK U k) := Fintype.ofFinite _

/-- The actual finite collection is the disjoint union of its component-count fibers. Math Workspace anchor: h-4c3207ec7df94408 -/
def unrootedForestEnumerate (n : ℕ) :
    (Σ k : Fin (n+1), UnrootedForestWithK (Fin n) k.val) ≃ UnrootedLabelledForest (Fin n) where
  toFun A := A.2.val
  invFun A := by
    classical
    have h : Nat.card A.val.ConnectedComponent ≤ n := by
      simpa using unrootedForest_component_bound A
    exact ⟨⟨Nat.card A.val.ConnectedComponent,by omega⟩,⟨A,rfl⟩⟩
  left_inv A := by
    rcases A with ⟨k,G,hG⟩
    simp only
    apply Sigma.ext (Fin.ext hG)
    cases k with
    | mk k hk =>
      change Nat.card G.val.ConnectedComponent = k at hG
      subst k
      rfl
  right_inv _ := rfl

/-- Actual sum over every finite graph forest with the component marking. Math Workspace anchor: h-4c3207ec7df94408 -/
def unrootedForestWeightSum (n : ℕ) (y : ℝ) : ℝ :=
  ∑ A : UnrootedLabelledForest (Fin n), y ^ Nat.card A.val.ConnectedComponent

/-- Math Workspace anchor: h-4c3207ec7df94408 -/
theorem unrootedForestWeightSum_by_components (n : ℕ) (y : ℝ) :
    unrootedForestWeightSum n y =
      ∑ k ∈ Finset.range (n+1), (unrootedForestByKCount n k:ℝ)*y^k := by
  classical
  rw [unrootedForestWeightSum, ← (unrootedForestEnumerate n).sum_comp
    (fun A : UnrootedLabelledForest (Fin n) => y ^ Nat.card A.val.ConnectedComponent), Fintype.sum_sigma,
    ← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro k hk
  simp only [unrootedForestEnumerate, Equiv.coe_fn_mk]
  have he : (∑ A : UnrootedForestWithK (Fin n) k.val, y ^ Nat.card A.val.val.ConnectedComponent) =
      ∑ _A : UnrootedForestWithK (Fin n) k.val, y^k.val := by
    apply Finset.sum_congr rfl
    intro A hA
    rw [A.property]
  rw [he,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  rw [unrootedForestByKCount,Nat.card_eq_fintype_card]

/-- The exact coefficient mark A_n(y), from the true graph sum. Math Workspace anchor: h-4c3207ec7df94408 -/
def unrootedForestMarkedCoeff (n : ℕ) (y : ℝ) : ℝ :=
  unrootedForestWeightSum n y * treeRho^n/(n.factorial:ℝ)

/-- Math Workspace anchor: h-4c3207ec7df94408 -/
theorem unrootedForestMarkedCoeff_by_components (n : ℕ) (y : ℝ) :
    unrootedForestMarkedCoeff n y =
      ∑ k ∈ Finset.range (n+1), y^k * unrootedForestScaledCount n k := by
  rw [unrootedForestMarkedCoeff, unrootedForestWeightSum_by_components, Finset.sum_mul, div_eq_mul_inv,
    Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k hk
  unfold unrootedForestScaledCount
  ring

/-- Math Workspace anchor: h-4c3207ec7df94408 -/
theorem unrootedForestMarkedCoeff_convolution (n : ℕ) (y : ℝ) :
    unrootedForestMarkedCoeff n y =
      ∑ k ∈ Finset.range (n+1), y^k/(k.factorial:ℝ) * powerTailConvPow criticalUnrootedTreeWeight k n := by
  rw [unrootedForestMarkedCoeff_by_components]
  apply Finset.sum_congr rfl
  intro k hk
  rw [unrootedForestScaledCount_convolution]
  ring

/-- Math Workspace anchor: h-4c3207ec7df94408 -/
theorem fourForest_markedCoeff_actual (y : ℝ) :
    unrootedForestMarkedCoeff 4 y =
      (16*y+15*y^2+6*y^3+y^4)*treeRho^4/((4:ℕ).factorial:ℝ) := by
  rw [← fourForest_scaled_polynomial]
  unfold unrootedForestFourScaledWeight
  rw [unrootedForestMarkedCoeff_by_components]
  apply Finset.sum_congr rfl
  intro k hk
  unfold unrootedForestScaledCount
  ring


/-- Genuine formal series U(rho X), with the original rational series transported to R. Math Workspace anchor: h-4c3207ec7df94408 -/
def criticalUnrootedTreeSeries : PowerSeries ℝ :=
  PowerSeries.rescale treeRho (PowerSeries.map (Rat.castHom ℝ) unrootedTreeEGF)

/-- Math Workspace anchor: h-4c3207ec7df94408 -/
theorem criticalUnrootedTreeSeries_pow_coeff (n k : ℕ) :
    coeff n (criticalUnrootedTreeSeries^k) =
      powerTailConvPow criticalUnrootedTreeWeight k n := by
  rw [criticalUnrootedTreePower_coeff,criticalUnrootedTreeSeries,← map_pow,← map_pow,
    coeff_rescale,coeff_map]
  simp [mul_comm]

/-- Math Workspace anchor: h-4c3207ec7df94408 -/
theorem criticalUnrootedTreeSeries_const_zero :
    criticalUnrootedTreeSeries.constantCoeff=0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, ← pow_one criticalUnrootedTreeSeries,
    criticalUnrootedTreeSeries_pow_coeff, powerTailConvPow_one, criticalUnrootedTreeWeight_zero]

/-- Math Workspace anchor: h-4c3207ec7df94408 -/
def unrootedForestMarkedSeries (y : ℝ) : PowerSeries ℝ :=
  PowerSeries.mk fun n => unrootedForestMarkedCoeff n y

/-- Math Workspace anchor: h-4c3207ec7df94408 -/
theorem criticalUnrootedTree_marked_power_coeff (n k : ℕ) (y : ℝ) :
    coeff n ((C y*criticalUnrootedTreeSeries)^k) =
      y^k * powerTailConvPow criticalUnrootedTreeWeight k n := by
  rw [mul_pow,← map_pow,coeff_C_mul,criticalUnrootedTreeSeries_pow_coeff]

/-- Math Workspace anchor: h-4c3207ec7df94408 -/
theorem unrootedForestMarkedSeries_exp (y : ℝ) :
    unrootedForestMarkedSeries y = (PowerSeries.exp ℝ).subst (C y*criticalUnrootedTreeSeries) := by
  apply PowerSeries.ext
  intro n
  have harg : (C y * criticalUnrootedTreeSeries).constantCoeff=0 := by
    rw [map_mul,criticalUnrootedTreeSeries_const_zero,mul_zero]
  have hs := PowerSeries.HasSubst.of_constantCoeff_zero harg
  rw [unrootedForestMarkedSeries,PowerSeries.coeff_mk,unrootedForestMarkedCoeff_convolution,
    PowerSeries.coeff_subst' hs]
  rw [finsum_eq_sum_of_support_subset (s := range (n+1)) _ (by
    intro k hk
    simp only [Finset.mem_coe, Finset.mem_range]
    by_contra hn
    have hnk : n<k := by omega
    exact hk (by dsimp only; rw [PowerSeries.coeff_of_lt_order n
      ((ENat.coe_lt_coe.mpr hnk).trans_le
        (PowerSeries.le_order_pow_of_constantCoeff_eq_zero k harg)),smul_zero]))]
  apply Finset.sum_congr rfl
  intro k hk
  rw [criticalUnrootedTree_marked_power_coeff,PowerSeries.coeff_exp]
  simp [div_eq_mul_inv,map_inv₀,mul_comm,mul_left_comm,mul_assoc]

end
end MathLibrary.AnalyticCombinatorics
