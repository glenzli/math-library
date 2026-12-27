import Mathlib.SetTheory.Cardinal.Regular

namespace MathLibrary.Logic.ClubStationary

open Cardinal Ordinal Set Order
universe u

/-- Closed and unbounded in the initial ordinal of κ. Closure refers to the
ordinal supremum of the intersection below a nonzero limit point. -/
structure Club (κ : Cardinal.{u}) (C : Set Ordinal.{u}) : Prop where
  subset : C ⊆ Iio κ.ord
  closed : ∀ δ < κ.ord, IsSuccLimit δ →
    sSup (C ∩ Iio δ) = δ → δ ∈ C
  unbounded : ∀ β < κ.ord, ∃ a ∈ C, β < a

/-- Stationarity means meeting every club, on precisely the ordinal domain. -/
structure Stationary (κ : Cardinal.{u}) (S : Set Ordinal.{u}) : Prop where
  subset : S ⊆ Iio κ.ord
  meets : ∀ C, Club κ C → ∃ a ∈ S, a ∈ C

private theorem cofinal_iff_sup_eq (C : Set Ordinal.{u}) (δ : Ordinal.{u})
    (hlim : IsSuccLimit δ) :
    (∀ β < δ, ∃ a ∈ C, β < a ∧ a < δ) ↔ sSup (C ∩ Iio δ) = δ := by
  have hbd : BddAbove (C ∩ Iio δ) := ⟨δ, fun _ h => h.2.le⟩
  constructor
  · intro hcof
    obtain ⟨a, ha, _, haδ⟩ := hcof 0 hlim.bot_lt
    have hne : (C ∩ Iio δ).Nonempty := ⟨a, ha, haδ⟩
    apply le_antisymm (csSup_le hne fun _ h => h.2.le)
    apply le_of_not_gt
    intro hlt
    obtain ⟨b, hb, hsup, hbδ⟩ := hcof _ hlt
    exact (not_lt_of_ge (le_csSup hbd ⟨hb,hbδ⟩)) hsup
  · intro heq β hβ
    have hne : (C ∩ Iio δ).Nonempty := by
      by_contra hn
      rw [Set.not_nonempty_iff_eq_empty.mp hn, csSup_empty] at heq
      exact hlim.bot_lt.ne heq
    have hβ' : β < sSup (C ∩ Iio δ) := heq.symm ▸ hβ
    obtain ⟨a, ha, hba⟩ := (lt_csSup_iff hbd hne).mp hβ'
    exact ⟨a, ha.1, hba, ha.2⟩

private theorem closes_cofinal {κ : Cardinal.{u}} {C : Set Ordinal.{u}}
    (hc : Club κ C) (δ : Ordinal.{u}) (hδ : δ < κ.ord) (hlim : IsSuccLimit δ)
    (hcof : ∀ β < δ, ∃ a ∈ C, β < a ∧ a < δ) : δ ∈ C :=
  hc.closed δ hδ hlim ((cofinal_iff_sup_eq C δ hlim).mp hcof)

private theorem omega_limit {κ : Cardinal.{u}} (hκ : κ.IsRegular) (hω : ℵ₀ < κ)
    (b : ℕ → Ordinal.{u}) (hb : ∀ n, b n < κ.ord)
    (hinc : ∀ n, b n < b (n+1)) :
    ∃ δ < κ.ord, IsSuccLimit δ ∧ (∀ n, b n < δ) ∧ (∀ γ < δ, ∃ n, γ < b n) := by
  let δ := ⨆ n, b n
  have hbound : δ < κ.ord := Cardinal.iSup_lt_ord_lift_of_isRegular hκ
    (by simpa only [Cardinal.mk_nat, Cardinal.lift_aleph0] using hω) hb
  have hbelow : ∀ n, b n < δ := fun n => (hinc n).trans_le (Ordinal.le_iSup b (n+1))
  have hcof : ∀ γ < δ, ∃ n, γ < b n := fun _ h => Ordinal.lt_iSup_iff.mp h
  have hlimit : IsSuccLimit δ := by
    refine Order.isSuccLimit_iff.mpr ⟨?_, Order.isSuccPrelimit_iff_succ_lt.mpr ?_⟩
    · exact ne_of_gt (bot_le.trans_lt (hbelow 0))
    · intro γ hγ
      obtain ⟨n, hn⟩ := hcof γ hγ
      exact (Order.succ_le_of_lt hn).trans_lt (hbelow n)
  exact ⟨δ, hbound, hlimit, hbelow, hcof⟩

/-- Relative intersection; for an empty indexing type it is all of κ. -/
def clubInter (κ : Cardinal.{u}) {I : Type u} (C : I → Set Ordinal.{u}) : Set Ordinal.{u} :=
  {a | a < κ.ord ∧ ∀ i, a ∈ C i}

/-- Math Workspace anchor: h-be53c9af77327744
Fewer than κ many clubs have club intersection, including the empty family. -/
theorem club_intersection {κ : Cardinal.{u}} (hκ : κ.IsRegular) (hω : ℵ₀ < κ)
    {I : Type u} (hI : #I < κ) (C : I → Set Ordinal.{u}) (hC : ∀ i, Club κ (C i)) :
    Club κ (clubInter κ C) := by
  classical
  refine ⟨fun _ h => h.1, ?_, ?_⟩
  · intro δ hδ hlim hcof
    have hcof' := (cofinal_iff_sup_eq (clubInter κ C) δ hlim).mpr hcof
    refine ⟨hδ, fun i => closes_cofinal (hC i) δ hδ hlim ?_⟩
    intro β hβ
    obtain ⟨a, ha, hab, haδ⟩ := hcof' β hβ
    exact ⟨a, ha.2 i, hab, haδ⟩
  · intro β hβ
    let choosePoint (x : {a : Ordinal.{u} // a < κ.ord}) (i : I) : Ordinal.{u} :=
      Classical.choose ((hC i).unbounded x.1 x.2)
    have hpoint (x : {a : Ordinal.{u} // a < κ.ord}) (i : I) :
        choosePoint x i ∈ C i ∧ x.1 < choosePoint x i :=
      Classical.choose_spec ((hC i).unbounded x.1 x.2)
    have hnext (x : {a : Ordinal.{u} // a < κ.ord}) :
        succ (max x.1 (⨆ i, choosePoint x i)) < κ.ord := by
      apply (Cardinal.isSuccLimit_ord hω.le).succ_lt
      apply max_lt_iff.mpr
      exact ⟨x.2, Cardinal.iSup_lt_ord_of_isRegular hκ hI
        (fun i => (hC i).subset (hpoint x i).1)⟩
    let next (x : {a : Ordinal.{u} // a < κ.ord}) : {a : Ordinal.{u} // a < κ.ord} :=
      ⟨succ (max x.1 (⨆ i, choosePoint x i)), hnext x⟩
    let seq : ℕ → {a : Ordinal.{u} // a < κ.ord} := Nat.rec ⟨β, hβ⟩ (fun _ x => next x)
    let b : ℕ → Ordinal.{u} := fun n => (seq n).1
    have hinc (n : ℕ) : b n < b (n+1) := by
      change (seq n).1 < succ (max (seq n).1 (⨆ i, choosePoint (seq n) i))
      exact (le_max_left _ _).trans_lt (Order.lt_succ _)
    obtain ⟨δ, hδ, hlim, hbelow, hcof⟩ := omega_limit hκ hω b (fun n => (seq n).2) hinc
    refine ⟨δ, ⟨hδ, ?_⟩, hbelow 0⟩
    intro i
    apply closes_cofinal (hC i) δ hδ hlim
    intro γ hγ
    obtain ⟨n, hn⟩ := hcof γ hγ
    refine ⟨choosePoint (seq n) i, (hpoint (seq n) i).1, hn.trans (hpoint (seq n) i).2, ?_⟩
    apply lt_trans ?_ (hbelow (n+1))
    change choosePoint (seq n) i < succ (max (seq n).1 (⨆ i, choosePoint (seq n) i))
    exact ((Ordinal.le_iSup _ i).trans (le_max_right _ _)).trans_lt (Order.lt_succ _)

/-- The diagonal intersection imposes exactly the conditions with index below a. -/
def diagonal (κ : Cardinal.{u}) (C : (i : Ordinal.{u}) → i < κ.ord → Set Ordinal.{u}) :
    Set Ordinal.{u} :=
  {a | a < κ.ord ∧ ∀ i (hi : i < κ.ord), i < a → a ∈ C i hi}

/-- Math Workspace anchor: h-c31c8a2957ec56ea
A κ-indexed family of clubs has club diagonal intersection. -/
theorem diagonal_intersection {κ : Cardinal.{u}} (hκ : κ.IsRegular) (hω : ℵ₀ < κ)
    (C : (i : Ordinal.{u}) → i < κ.ord → Set Ordinal.{u})
    (hC : ∀ i hi, Club κ (C i hi)) : Club κ (diagonal κ C) := by
  classical
  refine ⟨fun _ h => h.1, ?_, ?_⟩
  · intro δ hδ hlim hcof
    have hcof' := (cofinal_iff_sup_eq (diagonal κ C) δ hlim).mpr hcof
    refine ⟨hδ, fun i hi hiδ => closes_cofinal (hC i hi) δ hδ hlim ?_⟩
    intro β hβ
    obtain ⟨a, ha, hlt, haδ⟩  := hcof' (max β i) (max_lt_iff.mpr ⟨hβ, hiδ⟩)
    exact ⟨a, ha.2 i hi ((le_max_right _ _).trans_lt hlt), (le_max_left _ _).trans_lt hlt, haδ⟩
  · intro β hβ
    let choosePoint (x : {a : Ordinal.{u} // a < κ.ord}) (i : Ordinal.{u}) (hi : i < x.1) : Ordinal.{u} :=
      Classical.choose ((hC i (hi.trans x.2)).unbounded x.1 x.2)
    have hpoint (x : {a : Ordinal.{u} // a < κ.ord}) (i : Ordinal.{u}) (hi : i < x.1) :
        choosePoint x i hi ∈ C i (hi.trans x.2) ∧ x.1 < choosePoint x i hi :=
      Classical.choose_spec ((hC i (hi.trans x.2)).unbounded x.1 x.2)
    have hnext (x : {a : Ordinal.{u} // a < κ.ord}) :
        succ (max x.1 (Ordinal.blsub x.1 (choosePoint x))) < κ.ord := by
      apply (Cardinal.isSuccLimit_ord hω.le).succ_lt
      apply max_lt_iff.mpr
      refine ⟨x.2, Cardinal.blsub_lt_ord_of_isRegular hκ (?_) ?_⟩
      · exact Cardinal.lt_ord.mp x.2
      · intro i hi
        exact (hC i (hi.trans x.2)).subset (hpoint x i hi).1
    let next (x : {a : Ordinal.{u} // a < κ.ord}) : {a : Ordinal.{u} // a < κ.ord} :=
      ⟨succ (max x.1 (Ordinal.blsub x.1 (choosePoint x))), hnext x⟩
    let seq : ℕ → {a : Ordinal.{u} // a < κ.ord} := Nat.rec ⟨β, hβ⟩ (fun _ x => next x)
    let b : ℕ → Ordinal.{u} := fun n => (seq n).1
    have hinc (n : ℕ) : b n < b (n+1) := by
      change (seq n).1 < succ (max (seq n).1 (Ordinal.blsub (seq n).1 (choosePoint (seq n))))
      exact (le_max_left _ _).trans_lt (Order.lt_succ _)
    obtain ⟨δ, hδ, hlim, hbelow, hcof⟩ := omega_limit hκ hω b (fun n => (seq n).2) hinc
    refine ⟨δ, ⟨hδ, ?_⟩, hbelow 0⟩
    intro i hi hiδ
    apply closes_cofinal (hC i hi) δ hδ hlim
    intro γ hγ
    obtain ⟨n, hn⟩ := hcof (max γ i) (max_lt_iff.mpr ⟨hγ, hiδ⟩)
    have hix : i < (seq n).1 := (le_max_right _ _).trans_lt hn
    refine ⟨choosePoint (seq n) i hix, (hpoint (seq n) i hix).1,
      ((le_max_left _ _).trans_lt hn).trans (hpoint (seq n) i hix).2, ?_⟩
    apply lt_trans ?_ (hbelow (n+1))
    change choosePoint (seq n) i hix < succ (max (seq n).1 (Ordinal.blsub (seq n).1 (choosePoint (seq n))))
    exact ((Ordinal.lt_blsub (choosePoint (seq n)) i hix).trans_le (le_max_right _ _)).trans (Order.lt_succ _)

/-- Math Workspace anchor: h-89476c0fe391af80
Fodor's pressing-down lemma for a stationary domain and a regressive function. -/
theorem fodor {κ : Cardinal.{u}} (hκ : κ.IsRegular) (hω : ℵ₀ < κ)
    (S : Set Ordinal.{u}) (hS : Stationary κ S) (_h0 : 0 ∉ S)
    (f : S → Iio κ.ord) (hreg : ∀ a : S, (f a).1 < a.1) :
    ∃ i < κ.ord, Stationary κ {a | ∃ ha : a ∈ S, (f ⟨a,ha⟩).1 = i} := by
  classical
  by_contra! h
  have avoid (i : Ordinal.{u}) (hi : i < κ.ord) :
      ∃ C, Club κ C ∧ ∀ a ∈ S, ∀ ha : a ∈ S, (f ⟨a,ha⟩).1 = i → a ∉ C := by
    have hh := h i hi
    have hsub : {a | ∃ ha : a ∈ S, (f ⟨a,ha⟩).1 = i} ⊆ Iio κ.ord :=
      fun _ ha => hS.subset ha.choose
    by_contra! hn
    apply hh
    refine ⟨hsub, fun C hC => ?_⟩
    obtain ⟨a, ha, ha', he, haC⟩ := hn C hC
    exact ⟨a, ⟨ha', he⟩, haC⟩
  let C (i : Ordinal.{u}) (hi : i < κ.ord) := Classical.choose (avoid i hi)
  have hC (i : Ordinal.{u}) (hi : i < κ.ord) := (Classical.choose_spec (avoid i hi)).1
  obtain ⟨a, ha, haD⟩ := hS.meets (diagonal κ C) (diagonal_intersection hκ hω C hC)
  let i : Iio κ.ord := f ⟨a,ha⟩
  have hmem : a ∈ C i.1 i.2 := haD.2 i.1 i.2 (hreg ⟨a,ha⟩)
  exact (Classical.choose_spec (avoid i.1 i.2)).2 a ha ha rfl hmem

end MathLibrary.Logic.ClubStationary
