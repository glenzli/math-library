import MathLibrary.AnalyticCombinatorics.LargestForestRemainder

namespace MathLibrary.AnalyticCombinatorics

open Filter Finset SimpleGraph
open scoped Topology BigOperators ENNReal
noncomputable section

/-- The actual set of all permissible edge subsets on n labels. Math Workspace anchor: h-4237109dae47fdd4 -/
def SmallForestEdgeSelection (n : ℕ) :=
  ↥((⊤ : SimpleGraph (Fin n)).edgeFinset.powerset)

/-- Math Workspace anchor: h-4237109dae47fdd4 -/
def smallForestSelectionGraph {n : ℕ} (S : SmallForestEdgeSelection n) :
    SimpleGraph (Fin n) := fromEdgeSet (S.val : Set (Sym2 (Fin n)))

/-- Math Workspace anchor: h-4237109dae47fdd4 -/
theorem smallForestSelectionGraph_edgeSet {n : ℕ} (S : SmallForestEdgeSelection n) :
    (smallForestSelectionGraph S).edgeSet=(S.val : Set (Sym2 (Fin n))) := by
  rw [smallForestSelectionGraph,edgeSet_fromEdgeSet]
  ext e
  constructor
  · intro he
    exact he.1
  · intro he
    refine ⟨he,?_⟩
    have he' := (Finset.mem_powerset.mp S.property) he
    have ht : e∈(⊤ : SimpleGraph (Fin n)).edgeSet := mem_edgeFinset.mp he'
    rw [edgeSet_top] at ht
    exact ht

/-- Math Workspace anchor: h-4237109dae47fdd4 -/
theorem smallForestSelectionGraph_acyclic {n : ℕ} (hn : n≤2) (S : SmallForestEdgeSelection n) :
    (smallForestSelectionGraph S).IsAcyclic := by
  apply unrootedForest_two_edges_acyclic
  rw [smallForestSelectionGraph_edgeSet]
  change Nat.card ↥S.val≤2
  rw [Nat.card_eq_fintype_card,Fintype.card_coe]
  have hcard := Finset.card_le_card (Finset.mem_powerset.mp S.property)
  rw [card_edgeFinset_top_eq_card_choose_two,Fintype.card_fin] at hcard
  have hc : n.choose 2≤2 := by
    interval_cases n <;> decide
  exact hcard.trans hc

/-- For n≤2 every one of the genuine possible edge selections is an acyclic graph,
and every such forest is reconstructed by its edge set. Math Workspace anchor: h-4237109dae47fdd4 -/
def smallForestSelectionEquiv (n : ℕ) (hn : n≤2) :
    SmallForestEdgeSelection n ≃ UnrootedLabelledForest (Fin n) :=
  Equiv.ofBijective (fun S => ⟨smallForestSelectionGraph S,smallForestSelectionGraph_acyclic hn S⟩)
    (by
      constructor
      · intro S T h
        apply Subtype.ext
        apply Finset.coe_inj.mp
        rw [←smallForestSelectionGraph_edgeSet S,←smallForestSelectionGraph_edgeSet T]
        exact congrArg (fun A : UnrootedLabelledForest (Fin n) => A.val.edgeSet) h
      · intro A
        classical
        letI : Fintype A.val.edgeSet := Fintype.ofFinite _
        let S : SmallForestEdgeSelection n := ⟨A.val.edgeFinset,
          Finset.mem_powerset.mpr (edgeFinset_mono le_top)⟩
        refine ⟨S,?_⟩
        apply Subtype.ext
        change smallForestSelectionGraph S=A.val
        apply edgeSet_injective
        rw [smallForestSelectionGraph_edgeSet]
        exact Set.coe_toFinset _)

/-- Math Workspace anchor: h-4237109dae47fdd4 -/
theorem smallForest_actual_count (n : ℕ) (hn : n≤2) :
    Nat.card (UnrootedLabelledForest (Fin n))=2^(n.choose 2) := by
  rw [←Nat.card_congr (smallForestSelectionEquiv n hn)]
  classical
  change Nat.card ↥((⊤ : SimpleGraph (Fin n)).edgeFinset.powerset)=_
  rw [Nat.card_eq_fintype_card,Fintype.card_coe,Finset.card_powerset,
    card_edgeFinset_top_eq_card_choose_two,Fintype.card_fin]

/-- Math Workspace anchor: h-4237109dae47fdd4 -/
theorem smallForest_zero_one_two_counts :
    Nat.card (UnrootedLabelledForest (Fin 0))=1 ∧
    Nat.card (UnrootedLabelledForest (Fin 1))=1 ∧
    Nat.card (UnrootedLabelledForest (Fin 2))=2 := by
  rw [smallForest_actual_count 0 (by decide),smallForest_actual_count 1 (by decide),
    smallForest_actual_count 2 (by decide)]
  decide

/-- Math Workspace anchor: h-4237109dae47fdd4 -/
theorem smallForest_critical_coeffs :
    forestCriticalMass 0=1 ∧ forestCriticalMass 1=treeRho ∧ forestCriticalMass 2=treeRho^2 := by
  obtain ⟨h0,h1,h2⟩ := smallForest_zero_one_two_counts
  simp only [forestCriticalMass_actual,h0,h1,h2]
  norm_num [Nat.factorial]

/-- Math Workspace anchor: h-4237109dae47fdd4 -/
theorem forestRemainder_zero_one_two_exact (n : ℕ) (hn : 5≤n) :
    (forestRemainderPMF n 0).toReal=criticalUnrootedTreeWeight n/forestCriticalMass n ∧
    (forestRemainderPMF n 1).toReal=treeRho*criticalUnrootedTreeWeight (n-1)/forestCriticalMass n ∧
    (forestRemainderPMF n 2).toReal=treeRho^2*criticalUnrootedTreeWeight (n-2)/forestCriticalMass n := by
  obtain ⟨h0,h1,h2⟩ := smallForest_critical_coeffs
  rw [forestRemainderPMF_exact n 0 (by omega),forestRemainderPMF_exact n 1 (by omega),
    forestRemainderPMF_exact n 2 (by omega),h0,h1,h2,one_mul,Nat.sub_zero]
  exact ⟨rfl,rfl,rfl⟩

/-- Math Workspace anchor: h-4237109dae47fdd4 -/
theorem forestRemainder_zero_one_two_limit_mass :
    (forestRemainderLimitPMF 0).toReal=Real.exp (-1/2) ∧
    (forestRemainderLimitPMF 1).toReal=Real.exp (-3/2) ∧
    (forestRemainderLimitPMF 2).toReal=Real.exp (-5/2) := by
  obtain ⟨h0,h1,h2⟩ := smallForest_critical_coeffs
  simp only [forestRemainderLimitPMF_real,forestRemainderLimitMass,h0,h1,h2,mul_one]
  refine ⟨True.intro,?_,?_⟩
  · rw [treeRho,←Real.exp_add]
    congr 1
    ring
  · rw [treeRho,pow_two,←Real.exp_add,←Real.exp_add]
    congr 1
    ring

/-- The exact three probabilities and their genuine limits in the uniform forest model. Math Workspace anchor: h-4237109dae47fdd4 -/
theorem forestRemainder_zero_one_two_limits :
    Tendsto (fun n => (forestRemainderPMF n 0).toReal) atTop (𝓝 (Real.exp (-1/2))) ∧
    Tendsto (fun n => (forestRemainderPMF n 1).toReal) atTop (𝓝 (Real.exp (-3/2))) ∧
    Tendsto (fun n => (forestRemainderPMF n 2).toReal) atTop (𝓝 (Real.exp (-5/2))) := by
  obtain ⟨h0,h1,h2⟩ := forestRemainder_zero_one_two_limit_mass
  exact ⟨by simpa only [h0] using forestRemainderPMF_pointwise 0,
    by simpa only [h1] using forestRemainderPMF_pointwise 1,
    by simpa only [h2] using forestRemainderPMF_pointwise 2⟩

end
end MathLibrary.AnalyticCombinatorics
