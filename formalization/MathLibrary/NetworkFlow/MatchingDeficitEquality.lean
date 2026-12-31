import MathLibrary.NetworkFlow.FactorCriticalDeficiency
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Sum

set_option autoImplicit false
set_option warningAsError true

open Set SimpleGraph

namespace MathLibrary.NetworkFlow.TutteDeficiency

variable {V : Type*} {G : SimpleGraph V} {M : G.Subgraph} {S : Set V}

/-- Residual vertices that are unmatched or matched to a deleted vertex. -/
def exceptionalVertices (M : G.Subgraph) (S : Set V) : Set (Sᶜ : Set V) :=
  {v | ¬ ∃ w : (Sᶜ : Set V), M.Adj v.val w.val}

/-- The equality pattern of a matching relative to deletion. In each odd component the exceptional
vertex is either unmatched or the endpoint of the single edge crossing to the deleted set. -/
structure HasDeficitEqualityPattern (M : G.Subgraph) (S : Set V) : Prop where
  deleted_has_residual_partner : ∀ s : S, ∃ v : (Sᶜ : Set V), M.Adj s.val v.val
  unique_odd_exception : ∀ C : (G.induce Sᶜ).ConnectedComponent, Odd C.supp.ncard →
    ∃! v : (Sᶜ : Set V), v ∈ C.supp ∧ v ∈ exceptionalVertices M S
  even_internal : ∀ C : (G.induce Sᶜ).ConnectedComponent, Even C.supp.ncard →
    ∀ v ∈ C.supp, v ∉ exceptionalVertices M S

private theorem exceptional_of_crossing (hM : M.IsMatching) {v : (Sᶜ : Set V)} {s : S}
    (h : M.Adj v.val s.val) : v ∈ exceptionalVertices M S := by
  rintro ⟨w, hw⟩
  exact w.property ((hM.eq_of_adj_left hw h).symm ▸ s.property)

private abbrev Exceptional (M : G.Subgraph) (S : Set V) := ↥(exceptionalVertices M S)
private abbrev Charge (M : G.Subgraph) (S : Set V) := S ⊕ (M.vertsᶜ : Set V)

private theorem odd_has_exception [Finite V] (hM : M.IsMatching)
    (C : (G.induce Sᶜ).oddComponents) : ∃ v ∈ C.val.supp, v ∈ exceptionalVertices M S := by
  classical
  by_contra! h
  let A : Set V := Subtype.val '' C.val.supp
  have hm : (M.induce A).IsMatching := by
    rintro v ⟨x, hx, rfl⟩
    have hpartner : ∃ y : (Sᶜ : Set V), M.Adj x.val y.val := by
      simpa [exceptionalVertices] using h x hx
    obtain ⟨y, hy⟩ := hpartner
    have hyC : y ∈ C.val.supp := (C.val.mem_supp_congr_adj (M.adj_sub hy)).mp hx
    refine ⟨y.val, ⟨⟨x, hx, rfl⟩, ⟨y, hyC, rfl⟩, hy⟩, fun z hz => ?_⟩
    exact hM.eq_of_adj_left hz.2.2 hy
  letI : Fintype (M.induce A).verts := Fintype.ofFinite _
  have he := hm.even_card
  rw [Set.toFinset_card, Fintype.card_eq_nat_card, Nat.card_coe_set_eq] at he
  change Even A.ncard at he
  rw [Set.ncard_image_of_injective _ Subtype.val_injective] at he
  exact (Nat.not_even_iff_odd.mpr C.property) he

private noncomputable def representative [Finite V] (hM : M.IsMatching)
    (C : (G.induce Sᶜ).oddComponents) : Exceptional M S :=
  ⟨(odd_has_exception hM C).choose, (odd_has_exception hM C).choose_spec.2⟩

private theorem representative_mem [Finite V] (hM : M.IsMatching)
    (C : (G.induce Sᶜ).oddComponents) : (representative hM C).val ∈ C.val.supp :=
  (odd_has_exception hM C).choose_spec.1

private theorem component_eq_of_common_vertex {C D : (G.induce Sᶜ).ConnectedComponent}
    {v : (Sᶜ : Set V)} (hC : v ∈ C.supp) (hD : v ∈ D.supp) : C = D :=
  ((ConnectedComponent.mem_supp_iff C v).mp hC).symm.trans ((ConnectedComponent.mem_supp_iff D v).mp hD)

private theorem representative_injective [Finite V] (hM : M.IsMatching) :
    Function.Injective (representative (S := S) hM) := by
  intro C D h
  apply Subtype.ext
  exact component_eq_of_common_vertex (representative_mem hM C) (h ▸ representative_mem hM D)

private def ChargedTo (v : Exceptional M S) : Charge M S → Prop
  | .inl s => M.Adj v.val.val s.val
  | .inr u => v.val.val = u.val

private theorem exists_unique_charge (hM : M.IsMatching) (v : Exceptional M S) : ∃! z, ChargedTo v z := by
  classical
  by_cases hv : v.val.val ∈ M.verts
  · obtain ⟨s, hs, _⟩ := hM hv
    have hS : s ∈ S := by
      by_contra hS
      exact v.property ⟨⟨s, hS⟩, hs⟩
    refine ⟨Sum.inl ⟨s, hS⟩, hs, ?_⟩
    rintro (w | u) hw
    · exact congrArg Sum.inl (Subtype.ext (hM.eq_of_adj_left hw hs))
    · exact (u.property ((show v.val.val = u.val from hw) ▸ hv)).elim
  · refine ⟨Sum.inr ⟨v.val.val, hv⟩, rfl, ?_⟩
    rintro (s | u) h
    · exact (hv (M.edge_vert h)).elim
    · exact congrArg Sum.inr (Subtype.ext (show v.val.val = u.val from h).symm)

private noncomputable def charge (hM : M.IsMatching) (v : Exceptional M S) : Charge M S :=
  (exists_unique_charge hM v).exists.choose

private theorem charge_spec (hM : M.IsMatching) (v : Exceptional M S) : ChargedTo v (charge hM v) :=
  (exists_unique_charge hM v).exists.choose_spec

private theorem charge_eq_of_rel (hM : M.IsMatching) {v : Exceptional M S} {z : Charge M S}
    (hz : ChargedTo v z) : charge hM v = z := by
  obtain ⟨_, _, hu⟩ := exists_unique_charge hM v
  exact (hu _ (charge_spec hM v)).trans (hu _ hz).symm

private theorem charge_injective (hM : M.IsMatching) : Function.Injective (charge (S := S) hM) := by
  intro v w h
  have hv := charge_spec hM v
  have hw := charge_spec hM w
  rw [h] at hv
  apply Subtype.ext
  apply Subtype.ext
  cases hc : charge hM w with
  | inl s =>
    rw [hc] at hv hw
    exact hM.eq_of_adj_right hv hw
  | inr u =>
    rw [hc] at hv hw
    exact (show v.val.val = u.val from hv).trans (show w.val.val = u.val from hw).symm

theorem exceptional_iff_unmatched_or_crossing (hM : M.IsMatching) (v : (Sᶜ : Set V)) :
    v ∈ exceptionalVertices M S ↔ v.val ∉ M.verts ∨ ∃ s : S, M.Adj v.val s.val := by
  constructor
  · intro hv
    let x : Exceptional M S := ⟨v, hv⟩
    have h := charge_spec hM x
    cases hc : charge hM x with
    | inl s =>
      rw [hc] at h
      exact Or.inr ⟨s, h⟩
    | inr u =>
      rw [hc] at h
      exact Or.inl ((show v.val = u.val from h).symm ▸ u.property)
  · rintro (hv | ⟨s, hs⟩)
    · rintro ⟨w, hw⟩
      exact hv (M.edge_vert hw)
    · exact exceptional_of_crossing hM hs

theorem internal_partner_of_nonexception (C : (G.induce Sᶜ).ConnectedComponent)
    {v : (Sᶜ : Set V)} (hC : v ∈ C.supp) (hv : v ∉ exceptionalVertices M S) :
    ∃ w ∈ C.supp, M.Adj v.val w.val ∧ w ∉ exceptionalVertices M S := by
  classical
  have h : ∃ w : (Sᶜ : Set V), M.Adj v.val w.val := by simpa [exceptionalVertices] using hv
  obtain ⟨w, hw⟩ := h
  exact ⟨w, (C.mem_supp_congr_adj (M.adj_sub hw)).mp hC, hw, fun he => he ⟨v, M.symm hw⟩⟩

private theorem charge_card_eq_iff [Finite V] :
    Nat.card (G.induce Sᶜ).oddComponents = Nat.card (Charge M S) ↔
      (oddCount G S : ℤ) - S.ncard = unmatched M := by
  rw [Nat.card_sum, Nat.card_coe_set_eq, Nat.card_coe_set_eq, Nat.card_coe_set_eq]
  change oddCount G S = S.ncard + unmatched M ↔ (oddCount G S : ℤ) - S.ncard = unmatched M
  omega

private theorem equality_pattern_of_card [Finite V] (hM : M.IsMatching)
    (hcard : Nat.card (G.induce Sᶜ).oddComponents = Nat.card (Charge M S)) :
    HasDeficitEqualityPattern M S := by
  classical
  let f := charge (S := S) hM ∘ representative (S := S) hM
  letI : Fintype (G.induce Sᶜ).oddComponents := Fintype.ofFinite _
  letI : Fintype S := Fintype.ofFinite _
  letI : Fintype (M.vertsᶜ : Set V) := Fintype.ofFinite _
  have hsurj : Function.Surjective f := ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨(charge_injective hM).comp (representative_injective hM), by simpa only [Fintype.card_eq_nat_card] using hcard⟩).2
  have hR : Function.Surjective (representative (S := S) hM) := by
    intro v
    obtain ⟨C, hC⟩ := hsurj (charge hM v)
    exact ⟨C, charge_injective hM hC⟩
  constructor
  · intro s
    obtain ⟨C, hC⟩ := hsurj (Sum.inl s)
    have hv := charge_spec hM (representative hM C)
    change ChargedTo (representative hM C) (f C) at hv
    rw [hC] at hv
    exact ⟨(representative hM C).val, M.symm hv⟩
  · intro C ho
    let c : (G.induce Sᶜ).oddComponents := ⟨C, ho⟩
    refine ⟨(representative hM c).val, ⟨representative_mem hM c, (representative hM c).property⟩, ?_⟩
    rintro v ⟨hC, hv⟩
    obtain ⟨D, hD⟩ := hR ⟨v, hv⟩
    have he : (representative hM D).val = v := congrArg Subtype.val hD
    have hc : D = c := Subtype.ext (component_eq_of_common_vertex (representative_mem hM D) (he.symm ▸ hC))
    exact he.symm.trans (congrArg (fun d => (representative hM d).val) hc)
  · intro C he v hv hExc
    obtain ⟨D, hD⟩ := hR ⟨v, hExc⟩
    have hx : (representative hM D).val = v := congrArg Subtype.val hD
    have hc := component_eq_of_common_vertex (representative_mem hM D) (hx.symm ▸ hv)
    exact (Nat.not_even_iff_odd.mpr D.property) (hc.symm ▸ he)

private theorem card_of_equality_pattern [Finite V] (hM : M.IsMatching) (h : HasDeficitEqualityPattern M S) :
    Nat.card (G.induce Sᶜ).oddComponents = Nat.card (Charge M S) := by
  classical
  have hR : Function.Surjective (representative (S := S) hM) := by
    intro v
    let C := (G.induce Sᶜ).connectedComponentMk v.val
    have hC : v.val ∈ C.supp := rfl
    have ho : Odd C.supp.ncard := Nat.not_even_iff_odd.mp (fun he => h.even_internal C he _ hC v.property)
    let c : (G.induce Sᶜ).oddComponents := ⟨C, ho⟩
    obtain ⟨_, _, hu⟩ := h.unique_odd_exception C ho
    exact ⟨c, Subtype.ext ((hu _ ⟨representative_mem hM c, (representative hM c).property⟩).trans
      (hu _ ⟨hC, v.property⟩).symm)⟩
  have hCharge : Function.Surjective (charge (S := S) hM) := by
    rintro (s | u)
    · obtain ⟨v, hv⟩ := h.deleted_has_residual_partner s
      exact ⟨⟨v, exceptional_of_crossing hM (M.symm hv)⟩, charge_eq_of_rel hM (z := Sum.inl s) (M.symm hv)⟩
    · have hOutside : u.val ∉ S := by
        intro hs
        obtain ⟨v, hv⟩ := h.deleted_has_residual_partner ⟨u.val, hs⟩
        exact u.property (M.edge_vert hv)
      have he : (⟨u.val, hOutside⟩ : (Sᶜ : Set V)) ∈ exceptionalVertices M S := by
        rintro ⟨v, hv⟩
        exact u.property (M.edge_vert hv)
      exact ⟨⟨⟨u.val, hOutside⟩, he⟩, charge_eq_of_rel hM (z := Sum.inr u) rfl⟩
  exact Nat.card_congr (Equiv.ofBijective (charge hM ∘ representative hM)
    ⟨(charge_injective hM).comp (representative_injective hM), hCharge.comp hR⟩)

/-- Equality in the odd-component lower bound exactly characterizes the component pattern. -/
theorem odd_deficit_equality_iff_component_pattern [Finite V] (hM : M.IsMatching) :
    (oddCount G S : ℤ) - S.ncard = unmatched M ↔ HasDeficitEqualityPattern M S := by
  rw [← charge_card_eq_iff]
  exact ⟨equality_pattern_of_card hM, card_of_equality_pattern hM⟩

/-- Every deleted vertex is assigned by its matching edge to a distinct odd component. -/
theorem odd_component_assignment (hM : M.IsMatching) (h : HasDeficitEqualityPattern M S) :
    ∃ f : S ↪ (G.induce Sᶜ).oddComponents, ∀ s : S, ∃ v : (f s).val.supp, M.Adj s.val v.val.val := by
  classical
  choose f hf using h.deleted_has_residual_partner
  let C := fun s : S => (G.induce Sᶜ).connectedComponentMk (f s)
  have he (s : S) : f s ∈ exceptionalVertices M S := exceptional_of_crossing hM (M.symm (hf s))
  have ho (s : S) : Odd (C s).supp.ncard := Nat.not_even_iff_odd.mp
    (fun hb => h.even_internal (C s) hb (f s) rfl (he s))
  refine ⟨⟨fun s => ⟨C s, ho s⟩, ?_⟩, fun s => ⟨⟨f s, rfl⟩, hf s⟩⟩
  intro s t hst
  have hc : C s = C t := congrArg Subtype.val hst
  obtain ⟨v, _, hu⟩ := h.unique_odd_exception (C s) (ho s)
  have hs : f s = v := hu _ ⟨rfl, he s⟩
  have ht : f t = v := hu _ ⟨hc.symm, he t⟩
  have htf := hf t
  rw [ht.trans hs.symm] at htf
  exact Subtype.ext (hM.eq_of_adj_right (hf s) htf)

/-- Proposition 17.1, maximum matchings at a deficiency witness have precisely the equality pattern.

Math Workspace anchor: h-25f618091c593e72 -/
theorem maximum_iff_component_pattern [Fintype V] (hM : M.IsMatching) (hS : IsDeficiencySet G S) :
    unmatched M = deficiency G ↔ HasDeficitEqualityPattern M S := by
  have hs : (oddCount G S : ℤ) - S.ncard = deficiency G := hS
  rw [← odd_deficit_equality_iff_component_pattern hM, hs]
  exact ⟨fun h => by exact_mod_cast h.symm, fun h => by exact_mod_cast h.symm⟩

theorem component_pattern_certifies_maximum [Fintype V] (hM : M.IsMatching) (h : HasDeficitEqualityPattern M S) :
    ∀ N : G.Subgraph, N.IsMatching → matchingSize N ≤ matchingSize M :=
  maximum_of_odd_deficit_certificate hM ((odd_deficit_equality_iff_component_pattern hM).mpr h).symm

/-- The three conditions listed in Exercise 15.4. -/
def HasWeakDeficitPattern (M : G.Subgraph) (S : Set V) : Prop :=
  (∃ f : S ↪ (G.induce Sᶜ).oddComponents, ∀ s : S, ∃ v : (f s).val.supp, M.Adj s.val v.val.val) ∧
  (∀ C : (G.induce Sᶜ).ConnectedComponent, Even C.supp.ncard →
    ∀ v ∈ C.supp, ∃ w ∈ C.supp, M.Adj v.val w.val) ∧
  (∀ C : (G.induce Sᶜ).ConnectedComponent, Odd C.supp.ncard →
    (¬ ∃ v ∈ C.supp, ∃ s : S, M.Adj v.val s.val) →
      ∃! v : (Sᶜ : Set V), v ∈ C.supp ∧ v.val ∉ M.verts)

theorem weak_component_pattern_of_equality (hM : M.IsMatching) (h : HasDeficitEqualityPattern M S) :
    HasWeakDeficitPattern M S := by
  refine ⟨odd_component_assignment hM h, ?_, ?_⟩
  · intro C he v hv
    obtain ⟨w, hw, hAdj, _⟩ := internal_partner_of_nonexception C hv (h.even_internal C he v hv)
    exact ⟨w, hw, hAdj⟩
  · intro C ho hNo
    obtain ⟨v, ⟨hC, hv⟩, hu⟩ := h.unique_odd_exception C ho
    refine ⟨v, ⟨hC, ?_⟩, fun w hw => hu w ⟨hw.1, (exceptional_iff_unmatched_or_crossing hM w).mpr (Or.inl hw.2)⟩⟩
    rcases (exceptional_iff_unmatched_or_crossing hM v).mp hv with hn | ⟨s, hs⟩
    · exact hn
    · exact (hNo ⟨v, hC, s, hs⟩).elim

/-- The additional condition in the answer to Exercise 15.4 is coverage of each attached odd
component. Together with the three listed conditions this is equivalent to equality. -/
theorem odd_deficit_equality_iff_weak_pattern_and_coverage [Finite V] (hM : M.IsMatching) :
    (oddCount G S : ℤ) - S.ncard = unmatched M ↔
      HasWeakDeficitPattern M S ∧
        ∀ C : (G.induce Sᶜ).ConnectedComponent, Odd C.supp.ncard →
          (∃ v ∈ C.supp, ∃ s : S, M.Adj v.val s.val) → ∀ v ∈ C.supp, v.val ∈ M.verts := by
  classical
  rw [odd_deficit_equality_iff_component_pattern hM]
  constructor
  · intro h
    refine ⟨weak_component_pattern_of_equality hM h, ?_⟩
    rintro C ho ⟨x, hx, s, hs⟩ v hv
    by_contra hn
    obtain ⟨w, _, hu⟩ := h.unique_odd_exception C ho
    have hex : v ∈ exceptionalVertices M S := (exceptional_iff_unmatched_or_crossing hM v).mpr (Or.inl hn)
    have he : v = x := (hu _ ⟨hv, hex⟩).trans (hu _ ⟨hx, exceptional_of_crossing hM hs⟩).symm
    exact hn (he.symm ▸ M.edge_vert hs)
  · rintro ⟨⟨⟨f, hf⟩, hEven, hFree⟩, hCovered⟩
    have hComp (s : S) {v : (Sᶜ : Set V)} (hv : M.Adj v.val s.val) :
        (f s).val = (G.induce Sᶜ).connectedComponentMk v := by
      obtain ⟨w, hw⟩ := hf s
      have he : w.val = v := Subtype.ext (hM.eq_of_adj_left hw (M.symm hv))
      exact component_eq_of_common_vertex w.property (he.symm ▸ (show v ∈ ((G.induce Sᶜ).connectedComponentMk v).supp from rfl))
    refine ⟨?_, ?_, ?_⟩
    · intro s
      obtain ⟨v, hv⟩ := hf s
      exact ⟨v.val, hv⟩
    · intro C ho
      by_cases hc : ∃ v ∈ C.supp, ∃ s : S, M.Adj v.val s.val
      · obtain ⟨x, hx, s, hs⟩ := hc
        refine ⟨x, ⟨hx, exceptional_of_crossing hM hs⟩, ?_⟩
        rintro v ⟨hv, he⟩
        have hm : v.val ∈ M.verts := hCovered C ho ⟨x, hx, s, hs⟩ v hv
        rcases (exceptional_iff_unmatched_or_crossing hM v).mp he with hn | ⟨t, ht⟩
        · exact (hn hm).elim
        · have htc : (f t).val = C := (hComp t ht).trans hv
          have hsc : (f s).val = C := (hComp s hs).trans hx
          have htS : t = s := f.injective (Subtype.ext (htc.trans hsc.symm))
          exact Subtype.ext (hM.eq_of_adj_right (htS ▸ ht) hs)
      · obtain ⟨x, ⟨hx, hn⟩, hu⟩ := hFree C ho hc
        refine ⟨x, ⟨hx, (exceptional_iff_unmatched_or_crossing hM x).mpr (Or.inl hn)⟩, ?_⟩
        rintro v ⟨hv, he⟩
        rcases (exceptional_iff_unmatched_or_crossing hM v).mp he with hu' | ⟨s, hs⟩
        · exact hu _ ⟨hv, hu'⟩
        · exact (hc ⟨v, hv, s, hs⟩).elim
    · intro C he v hv hex
      obtain ⟨w, _, hw⟩ := hEven C he v hv
      exact hex ⟨w, hw⟩

/-- Exercise 15.4, the single cross edge in the complete graph on four vertices is a
counterexample to the converse of the three listed conditions.

Math Workspace anchor: h-469a771f6002680a -/
theorem k4_weak_component_pattern_counterexample :
    ∃ (S : Set (Fin 4)) (M : (⊤ : SimpleGraph (Fin 4)).Subgraph),
      M.IsMatching ∧ HasWeakDeficitPattern M S ∧ unmatched M = 2 ∧
      (oddCount (⊤ : SimpleGraph (Fin 4)) S : ℤ) - S.ncard = 0 := by
  classical
  let G : SimpleGraph (Fin 4) := ⊤
  let S : Set (Fin 4) := {0}
  have h01 : G.Adj 0 1 := by decide
  let M := G.subgraphOfAdj h01
  let K := G.induce Sᶜ
  let v : (Sᶜ : Set (Fin 4)) := ⟨1, by simp [S]⟩
  let s : S := ⟨0, rfl⟩
  have hk : K = ⊤ := by
    ext a b
    exact not_congr Subtype.ext_iff.symm
  have hPre : K.Preconnected := hk ▸ SimpleGraph.preconnected_top
  letI := hPre.subsingleton_connectedComponent
  have hSupp (C : K.ConnectedComponent) : C.supp = Set.univ :=
    Set.eq_univ_of_forall fun _ => Subsingleton.elim _ _
  have hS : S.ncard = 1 := Set.ncard_singleton _
  have hcard : Nat.card (Sᶜ : Set (Fin 4)) = 3 := by
    rw [Nat.card_coe_set_eq]
    have hsum := Set.ncard_add_ncard_compl S
    rw [hS, Nat.card_fin] at hsum
    omega
  have hOdd (C : K.ConnectedComponent) : Odd C.supp.ncard := by
    rw [hSupp, Set.ncard_univ, hcard]
    decide
  have hAdj : M.Adj s.val v.val := rfl
  have hu : unmatched M = 2 := by
    have hsize : M.verts.ncard = 2 := Set.ncard_pair (by decide : (0 : Fin 4) ≠ 1)
    have hsum := Set.ncard_add_ncard_compl M.verts
    change M.verts.ncard + unmatched M = Nat.card (Fin 4) at hsum
    rw [hsize, Nat.card_fin] at hsum
    omega
  have hCount : oddCount G S = 1 := by
    have hle : K.oddComponents.ncard ≤ 1 := Set.ncard_le_one_of_subsingleton _
    have ho : Odd K.oddComponents.ncard := K.odd_ncard_oddComponents.mpr (hcard ▸ (by decide : Odd 3))
    change K.oddComponents.ncard = 1
    rw [Nat.odd_iff] at ho
    omega
  refine ⟨S, M, Subgraph.IsMatching.subgraphOfAdj h01, ?_, hu, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · let C := K.connectedComponentMk v
      let f : S ↪ K.oddComponents := ⟨fun _ => ⟨C, hOdd C⟩, fun a b _ =>
        Subtype.ext ((Set.mem_singleton_iff.mp a.property).trans (Set.mem_singleton_iff.mp b.property).symm)⟩
      exact ⟨f, fun a => ⟨⟨v, rfl⟩, (Set.mem_singleton_iff.mp a.property).symm ▸ hAdj⟩⟩
    · intro C hEven
      exact ((Nat.not_even_iff_odd.mpr (hOdd C)) hEven).elim
    · intro C _ hNo
      exact (hNo ⟨v, hSupp C ▸ Set.mem_univ v, s, M.symm hAdj⟩).elim
  · change (oddCount G S : ℤ) - S.ncard = 0
    rw [hCount, hS]
    decide

end MathLibrary.NetworkFlow.TutteDeficiency
