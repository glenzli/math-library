import MathLibrary.NetworkFlow.MaximalDeficiencySets

set_option autoImplicit false
set_option warningAsError true

open Set SimpleGraph

namespace MathLibrary.NetworkFlow.TutteDeficiency.GallaiEdmonds

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

/-- Vertices that can be left unmatched in a maximum matching.

Math Workspace anchor: h-3777c351fcb4da04 -/
def D (G : SimpleGraph V) : Set V := {v | ∃ M : MaximumMatchings G, v ∉ M.val.verts}

/-- Neighbors of `D` lying outside `D`. -/
def A (G : SimpleGraph V) : Set V := {v | v ∉ D G ∧ ∃ w ∈ D G, G.Adj v w}

/-- The remaining vertices after removing `D` and `A`. -/
def C (G : SimpleGraph V) : Set V := (D G ∪ A G)ᶜ

theorem deficiency_zero_of_perfect {M : G.Subgraph} (hM : M.IsPerfectMatching) : deficiency G = 0 := by
  have hverts : M.verts = Set.univ := Set.eq_univ_of_forall hM.2
  have h := deficiency_le_unmatched hM.1
  simpa [unmatched, hverts] using h

/-- Exercise 18.3, a graph with a perfect matching has empty `D` and `A`.

Math Workspace anchor: h-d8224fb4dec36f2e -/
theorem partition_of_perfect {M : G.Subgraph} (hM : M.IsPerfectMatching) : D G = ∅ ∧ A G = ∅ ∧ C G = Set.univ := by
  have hd := deficiency_zero_of_perfect hM
  have hD : D G = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro v ⟨N, hv⟩
    exact Set.ncard_ne_zero_of_mem (s := N.val.vertsᶜ) hv (Set.toFinite _) (N.property.2.trans hd)
  have hA : A G = ∅ := by ext v; simp [A, hD]
  exact ⟨hD, hA, by simp [C, hD, hA]⟩

omit [Fintype V] in
private theorem odd_count_le_order_of_remaining [Finite V] (G : SimpleGraph V) (S : Set V) :
    oddCount G S ≤ Sᶜ.ncard := by
  let H := G.induce Sᶜ
  have hs : Function.Surjective H.connectedComponentMk := fun C => C.ind (fun v => ⟨v, rfl⟩)
  calc
    _ ≤ Nat.card H.ConnectedComponent := Set.ncard_le_card _
    _ ≤ Nat.card (Sᶜ : Set V) := Nat.card_le_card_of_surjective _ hs
    _ = _ := Nat.card_coe_set_eq _

private abbrev edge := (⊤ : SimpleGraph Bool)

private theorem edge_perfect : (⊤ : edge.Subgraph).IsPerfectMatching := by
  apply Subgraph.isPerfectMatching_iff.mpr
  intro v
  refine ⟨!v, ?_, ?_⟩
  · cases v <;> simp
  · intro w h
    cases v <;> cases w <;> simp_all

private theorem odd_count_edge_singleton (v : Bool) : oddCount edge ({v} : Set Bool) = 1 := by
  let S : Set Bool := {v}
  have hsize := Set.ncard_add_ncard_compl S
  have hS : S.ncard = 1 := Set.ncard_singleton v
  have hb : Nat.card Bool = 2 := by simp
  rw [hS, hb] at hsize
  have hr : Sᶜ.ncard = 1 := by omega
  have hUpper := (odd_count_le_order_of_remaining edge S).trans_eq hr
  have hOdd := (edge.induce Sᶜ).odd_ncard_oddComponents.mpr (by
    rw [Nat.card_coe_set_eq, hr]
    decide)
  change Odd (oddCount edge S) at hOdd
  change oddCount edge S = 1
  rw [Nat.odd_iff] at hOdd
  omega

theorem edge_singletons_maximal (v : Bool) : IsMaximalDeficiencySet (⊤ : SimpleGraph Bool) ({v} : Set Bool) := by
  have hd := deficiency_zero_of_perfect edge_perfect
  refine ⟨by simp [IsDeficiencySet, hd, odd_count_edge_singleton v], ?_⟩
  intro T ht hEq
  have hT := Set.ncard_lt_ncard ht
  rw [Set.ncard_singleton] at hT
  have hsize := Set.ncard_add_ncard_compl T
  have hb : Nat.card Bool = 2 := by simp
  rw [hb] at hsize
  have hu := odd_count_le_order_of_remaining edge T
  change (oddCount edge T : ℤ) - T.ncard = deficiency edge at hEq
  omega

theorem edge_has_distinct_maximal_sets :
    D (⊤ : SimpleGraph Bool) = ∅ ∧ A (⊤ : SimpleGraph Bool) = ∅ ∧ C (⊤ : SimpleGraph Bool) = Set.univ ∧
      IsMaximalDeficiencySet (⊤ : SimpleGraph Bool) ({false} : Set Bool) ∧
      IsMaximalDeficiencySet (⊤ : SimpleGraph Bool) ({true} : Set Bool) ∧
      ({false} : Set Bool) ≠ {true} := by
  obtain ⟨hd, ha, hc⟩ := partition_of_perfect edge_perfect
  exact ⟨hd, ha, hc, edge_singletons_maximal false, edge_singletons_maximal true, by simp⟩

end MathLibrary.NetworkFlow.TutteDeficiency.GallaiEdmonds
