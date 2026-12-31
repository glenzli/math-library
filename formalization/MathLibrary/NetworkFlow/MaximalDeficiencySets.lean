import MathLibrary.NetworkFlow.DisjointSumDeficiency
import Mathlib.Logic.Equiv.Set

set_option autoImplicit false
set_option warningAsError true

open Set SimpleGraph

namespace MathLibrary.NetworkFlow.TutteDeficiency

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- A deficiency witness maximal under inclusion.

Math Workspace anchor: h-1011fcf4d447ad92 -/
def IsMaximalDeficiencySet [Fintype V] (G : SimpleGraph V) (S : Set V) : Prop :=
  IsDeficiencySet G S ∧ ∀ T, S ⊂ T → ¬ IsDeficiencySet G T

theorem exists_maximal_deficiency_set [Fintype V] (G : SimpleGraph V) : ∃ S, IsMaximalDeficiencySet G S := by
  obtain ⟨S, hS⟩ := deficiency_attained G
  have hd : IsDeficiencySet G S := hS.symm
  obtain ⟨T, _, hT⟩ := Finite.exists_le_maximal hd
  exact ⟨T, hT.prop, fun U hU => hT.not_prop_of_gt hU⟩

private theorem ncard_oddComponents_iso (e : G ≃g H) : G.oddComponents.ncard = H.oddComponents.ncard :=
  Set.ncard_congr' (e.connectedComponentEquiv.subtypeEquiv fun C =>
    iff_of_eq (congrArg Odd (Set.ncard_congr' (ConnectedComponent.isoEquivSupp e C))))

private def deletedImageIso (e : G ≃g H) (S : Set V) : G.induce Sᶜ ≃g H.induce (e '' S)ᶜ where
  toFun a := ⟨e a.val, fun ⟨x, hx, he⟩ => a.property (e.injective he ▸ hx)⟩
  invFun b := ⟨e.symm b.val, fun h => b.property ⟨_, h, e.toEquiv.apply_symm_apply _⟩⟩
  left_inv a := Subtype.ext (e.toEquiv.symm_apply_apply a.val)
  right_inv b := Subtype.ext (e.toEquiv.apply_symm_apply b.val)
  map_rel_iff' := by intro a b; exact e.map_rel_iff

private theorem oddCount_image_of_iso (e : G ≃g H) (S : Set V) : oddCount H (e '' S) = oddCount G S :=
  (ncard_oddComponents_iso (deletedImageIso e S)).symm

private def nestedDeleteIso (S : Set V) (T : Set (Sᶜ : Set V)) :
    (G.induce Sᶜ).induce Tᶜ ≃g G.induce (S ∪ Subtype.val '' T)ᶜ where
  toFun a := ⟨a.val.val, fun h => by
    rcases h with hs | ⟨b, hb, he⟩
    · exact a.val.property hs
    · exact a.property (Subtype.ext he ▸ hb)⟩
  invFun b := ⟨⟨b.val, fun hb => b.property (Or.inl hb)⟩, fun hb => b.property (Or.inr ⟨_, hb, rfl⟩)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

private theorem oddCount_nested (S : Set V) (T : Set (Sᶜ : Set V)) :
    oddCount G (S ∪ Subtype.val '' T) = oddCount (G.induce Sᶜ) T :=
  (ncard_oddComponents_iso (nestedDeleteIso (G := G) S T)).symm

private theorem ncard_nested [Finite V] (S : Set V) (T : Set (Sᶜ : Set V)) :
    (S ∪ Subtype.val '' T).ncard = S.ncard + T.ncard := by
  have hd : Disjoint S (Subtype.val '' T) := by
    rw [Set.disjoint_left]
    rintro _ hx ⟨y, _, rfl⟩
    exact y.property hx
  rw [Set.ncard_union_eq hd, Set.ncard_image_of_injective _ Subtype.val_injective]

private noncomputable def componentSplitIso (C : G.ConnectedComponent) :
    G.induce C.supp ⊕g G.induce C.suppᶜ ≃g G := by
  classical
  refine ⟨Equiv.Set.sumCompl C.supp, ?_⟩
  rintro (a | a) (b | b)
  · rfl
  · constructor
    · intro h
      exact (b.property ((ConnectedComponent.sound h.reachable).symm.trans a.property)).elim
    · intro h
      simp at h
  · constructor
    · intro h
      exact (a.property ((ConnectedComponent.sound h.reachable).trans b.property)).elim
    · intro h
      simp at h
  · rfl

private theorem oddCount_empty : oddCount G ∅ = G.oddComponents.ncard := by
  unfold oddCount
  rw [Set.compl_empty]
  exact ncard_oddComponents_iso (SimpleGraph.induceUnivIso G)

private theorem oddCount_delete_in_component [Finite V] (C : G.ConnectedComponent) (T : Set C.supp) :
    oddCount G (Subtype.val '' T) = oddCount (G.induce C.supp) T + (G.induce C.suppᶜ).oddComponents.ncard := by
  let e := componentSplitIso C
  have he : e '' (Sum.inl '' T : Set (C.supp ⊕ (C.suppᶜ : Set V))) = Subtype.val '' T := by
    rw [Set.image_image]
    rfl
  have hl : Sum.inl ⁻¹' (Sum.inl '' T : Set (C.supp ⊕ (C.suppᶜ : Set V))) = T := by ext x; simp
  have hr : Sum.inr ⁻¹' (Sum.inl '' T : Set (C.supp ⊕ (C.suppᶜ : Set V))) = ∅ := by ext x; simp
  rw [← he, oddCount_image_of_iso, oddCount_sum, hl, hr, oddCount_empty]

private theorem ncard_oddComponents_of_connected [Finite V] (hc : G.Connected) :
    G.oddComponents.ncard = if Odd (Nat.card V) then 1 else 0 := by
  classical
  letI := hc.preconnected.subsingleton_connectedComponent
  letI := hc.nonempty
  obtain ⟨x⟩ := hc.nonempty
  have hs (C : G.ConnectedComponent) : C.supp = Set.univ :=
    Set.eq_univ_of_forall fun _ => Subsingleton.elim _ _
  by_cases hodd : Odd (Nat.card V)
  · have he : G.oddComponents = {G.connectedComponentMk x} := by
      ext C
      simp [SimpleGraph.oddComponents, hs, hodd, Subsingleton.elim C (G.connectedComponentMk x)]
    simp [he, hodd]
  · have he : G.oddComponents = ∅ := by
      ext C
      simp [SimpleGraph.oddComponents, hs, hodd]
    simp [he, hodd]

private theorem ncard_oddComponents_split_at [Finite V] (C : G.ConnectedComponent) :
    G.oddComponents.ncard = (if Odd C.supp.ncard then 1 else 0) + (G.induce C.suppᶜ).oddComponents.ncard := by
  rw [← ncard_oddComponents_iso (componentSplitIso C), ncard_oddComponents_graph_sum]
  rw [ncard_oddComponents_of_connected (show (G.induce C.supp).Connected from C.connected_toSimpleGraph)]
  by_cases h : Odd C.supp.ncard <;> simp [Nat.card_coe_set_eq, h]

/-- Further deletion within one component of a maximal deficiency set produces fewer odd
components than its original contribution plus the number of newly deleted vertices. -/
theorem localized_deletion_lt_of_maximal [Fintype V] {S : Set V} (hS : IsMaximalDeficiencySet G S)
    (C : (G.induce Sᶜ).ConnectedComponent) (T : Set C.supp) (hT : T.Nonempty) :
    oddCount ((G.induce Sᶜ).induce C.supp) T < T.ncard + (if Odd C.supp.ncard then 1 else 0) := by
  classical
  let R : Set (Sᶜ : Set V) := Subtype.val '' T
  let U : Set V := S ∪ Subtype.val '' R
  have hR : R.ncard = T.ncard := Set.ncard_image_of_injective _ Subtype.val_injective
  have hnewCard : U.ncard = S.ncard + T.ncard := (ncard_nested S R).trans (congrArg (S.ncard + ·) hR)
  have hnewCount : oddCount G U =
      oddCount ((G.induce Sᶜ).induce C.supp) T + ((G.induce Sᶜ).induce C.suppᶜ).oddComponents.ncard :=
    (oddCount_nested S R).trans (oddCount_delete_in_component C T)
  have holdCount : oddCount G S =
      (if Odd C.supp.ncard then 1 else 0) + ((G.induce Sᶜ).induce C.suppᶜ).oddComponents.ncard :=
    ncard_oddComponents_split_at C
  have hstrict : S ⊂ U := by
    apply lt_of_le_of_ne (fun _ hx => Or.inl hx)
    intro heq
    obtain ⟨x, hx⟩ := hT
    have hxU : x.val.val ∈ U := Or.inr ⟨x.val, ⟨x, hx, rfl⟩, rfl⟩
    rw [← heq] at hxU
    exact x.val.property hxU
  have hup := odd_count_le_deleted_add_deficiency G U
  have hbase := hS.1
  change (oddCount G S : ℤ) - S.ncard = (deficiency G : ℤ) at hbase
  by_contra! h
  apply hS.2 U hstrict
  change (oddCount G U : ℤ) - U.ncard = (deficiency G : ℤ)
  omega

/-- Theorem 17.3, each component left by deleting an inclusion-maximal deficiency witness
is odd and factor-critical.

Math Workspace anchor: h-081d21fb561fffd1 -/
theorem maximal_deficiency_components_factor_critical [Fintype V] {S : Set V} (hS : IsMaximalDeficiencySet G S)
    (C : (G.induce Sᶜ).ConnectedComponent) : IsFactorCritical ((G.induce Sᶜ).induce C.supp) := by
  classical
  let Q := (G.induce Sᶜ).induce C.supp
  have hOdd : Odd C.supp.ncard := by
    by_contra hEven
    obtain ⟨v, hv⟩ := C.nonempty_supp
    let x : C.supp := ⟨v, hv⟩
    have hb := localized_deletion_lt_of_maximal hS C ({x} : Set C.supp) ⟨x, rfl⟩
    have hp := odd_deficit_parity Q ({x} : Set C.supp)
    simp only [hEven, if_false, Set.ncard_singleton, add_zero] at hb
    simp only [Set.ncard_singleton, Nat.cast_one, Nat.card_coe_set_eq] at hp
    change oddCount Q ({x} : Set C.supp) < 1 at hb
    rw [Nat.odd_iff] at hEven
    omega
  refine ⟨by simpa only [Nat.card_coe_set_eq] using hOdd, fun v => ?_⟩
  by_contra hperfect
  have hnot : ¬ ∀ T : Set (({v} : Set C.supp)ᶜ : Set C.supp),
      oddCount (Q.induce ({v} : Set C.supp)ᶜ) T ≤ T.ncard :=
    fun h => hperfect ((exists_perfect_matching_iff _).mpr h)
  obtain ⟨T, hT⟩ := not_forall.mp hnot
  let U : Set C.supp := {v} ∪ Subtype.val '' T
  have hUCard : U.ncard = 1 + T.ncard := by
    have h := ncard_nested ({v} : Set C.supp) T
    simpa only [U, Set.ncard_singleton] using h
  have hUCount : oddCount Q U = oddCount (Q.induce ({v} : Set C.supp)ᶜ) T := oddCount_nested _ _
  have hb := localized_deletion_lt_of_maximal hS C U ⟨v, Or.inl rfl⟩
  have hp := odd_deficit_parity Q U
  simp only [if_pos hOdd] at hb
  rw [Nat.odd_iff] at hOdd
  rw [Nat.card_coe_set_eq] at hp
  change oddCount Q U < U.ncard + 1 at hb
  omega

end MathLibrary.NetworkFlow.TutteDeficiency
