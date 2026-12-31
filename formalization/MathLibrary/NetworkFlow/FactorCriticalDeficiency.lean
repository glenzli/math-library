import MathLibrary.NetworkFlow.TutteDeficiency

set_option autoImplicit false
set_option warningAsError true

open Set SimpleGraph

namespace MathLibrary.NetworkFlow.TutteDeficiency

variable {V : Type*} (G : SimpleGraph V)

/-- Definition 17.2, an odd-order graph whose deletion of any one vertex admits a perfect matching.

Math Workspace anchor: h-80a3ac7278789b9b -/
def IsFactorCritical : Prop :=
    Odd (Nat.card V) ∧ ∀ v, ∃ M : (G.induce ({v} : Set V)ᶜ).Subgraph, M.IsPerfectMatching

theorem factor_critical_of_unique_vertex [Unique V] : IsFactorCritical G := by
  classical
  letI : Fintype V := Fintype.ofFinite V
  refine ⟨⟨0, by simp⟩, fun v => ⟨⊥, SimpleGraph.Subgraph.isPerfectMatching_iff.mpr ?_⟩⟩
  intro x
  exact (x.property (Subsingleton.elim x.val v)).elim

/-- A deleted set attaining the graph's maximum signed odd-component deficit. -/
def IsDeficiencySet [Fintype V] (S : Set V) : Prop := (oddCount G S : ℤ) - S.ncard = (deficiency G : ℤ)

private def deleteAfterSingleIso {v : V} {S : Set V} (hv : v ∈ S) :
    (G.induce ({v} : Set V)ᶜ).induce (Subtype.val ⁻¹' S)ᶜ ≃g G.induce Sᶜ where
  toFun a := ⟨a.val.val, a.property⟩
  invFun a := ⟨⟨a.val, fun h => a.property (h.symm ▸ hv)⟩, a.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

private theorem oddCount_deleteAfterSingle {v : V} {S : Set V} (hv : v ∈ S) :
    oddCount (G.induce ({v} : Set V)ᶜ) (Subtype.val ⁻¹' S) = oddCount G S := by
  let e := deleteAfterSingleIso G hv
  apply Set.ncard_congr' (e.connectedComponentEquiv.subtypeEquiv _)
  intro C
  have h := Set.ncard_congr' (ConnectedComponent.isoEquivSupp e C)
  exact iff_of_eq (congrArg Odd h)

private theorem deleted_card_after_single [Finite V] {v : V} {S : Set V} (hv : v ∈ S) :
    (Subtype.val ⁻¹' S : Set (({v} : Set V)ᶜ : Set V)).ncard + 1 = S.ncard := by
  let T : Set (({v} : Set V)ᶜ : Set V) := Subtype.val ⁻¹' S
  have himage : Subtype.val '' T = S \ {v} := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨hy, y.property⟩
    · intro hx
      exact ⟨⟨x, hx.2⟩, hx.1, rfl⟩
  calc
    T.ncard + 1 = (Subtype.val '' T).ncard + 1 := by rw [Set.ncard_image_of_injective _ Subtype.val_injective]
    _ = _ := by rw [himage, Set.ncard_diff_singleton_add_one hv]

/-- For a factor-critical graph, every nonempty deletion set has a strictly negative signed deficit.

Math Workspace anchor: h-56d6f6ce6c17770c -/
theorem factor_critical_odd_count_lt_deleted [Finite V] (hf : IsFactorCritical G) {S : Set V} (hne : S.Nonempty) :
    oddCount G S < S.ncard := by
  obtain ⟨v, hv⟩ := hne
  have hb := (exists_perfect_matching_iff (G.induce ({v} : Set V)ᶜ)).mp (hf.2 v) (Subtype.val ⁻¹' S)
  rw [oddCount_deleteAfterSingle G hv] at hb
  have hs := deleted_card_after_single hv
  omega

private theorem deficiency_le_one_of_perfect_single_deletion [Fintype V] (v : V)
    {M : (G.induce ({v} : Set V)ᶜ).Subgraph} (hm : M.IsPerfectMatching) : deficiency G ≤ 1 := by
  let f : G.induce ({v} : Set V)ᶜ →g G := ⟨Subtype.val, fun h => h⟩
  let N := M.map f
  have hn : N.IsMatching := SimpleGraph.Subgraph.IsMatching.map f Subtype.val_injective hm.1
  have hs : N.verts = ({v} : Set V)ᶜ := by
    ext x
    constructor
    · rintro ⟨y, _, rfl⟩
      exact y.property
    · intro hx
      exact ⟨⟨x, hx⟩, hm.2 _, rfl⟩
  have hu : unmatched N = 1 := by simp [unmatched, hs]
  exact (deficiency_le_unmatched hn).trans_eq hu

/-- Exercise 17.2, a factor-critical graph has deficiency one and the empty set is its only witness.

Math Workspace anchor: h-3d3b5ed214146a3c -/
theorem factor_critical_deficiency_one_and_unique [Fintype V] (hf : IsFactorCritical G) :
    deficiency G = 1 ∧ ∀ S, IsDeficiencySet G S ↔ S = ∅ := by
  obtain ⟨v⟩ : Nonempty V := by
    by_contra h
    letI := not_nonempty_iff.mp h
    have hodd := hf.1
    simp at hodd
  obtain ⟨M, hm⟩ := hf.2 v
  have hupper := deficiency_le_one_of_perfect_single_deletion G v hm
  obtain ⟨T, ht⟩ := deficiency_attained G
  have hpar := odd_deficit_parity G T
  have hodd := Nat.odd_iff.mp hf.1
  have hd : deficiency G = 1 := by omega
  have htEmpty : T = ∅ := by
    by_contra hne
    have hlt := factor_critical_odd_count_lt_deleted G hf (Set.nonempty_iff_ne_empty.mpr hne)
    omega
  refine ⟨hd, fun S => ⟨fun h => ?_, fun he => ?_⟩⟩
  · by_contra hne
    have hlt := factor_critical_odd_count_lt_deleted G hf (Set.nonempty_iff_ne_empty.mpr hne)
    change (oddCount G S : ℤ) - S.ncard = (deficiency G : ℤ) at h
    omega
  · rw [he, ← htEmpty]
    exact ht.symm

end MathLibrary.NetworkFlow.TutteDeficiency
