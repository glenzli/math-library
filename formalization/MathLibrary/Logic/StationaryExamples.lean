import MathLibrary.Logic.StationaryCofinality
import MathLibrary.Logic.StationarySplitting

namespace MathLibrary.Logic.StationaryExamples

open Ordinal Cardinal Order Set
open MathLibrary.Logic.ClubStationary
universe u

/-- Strict ordinal tail, with both bounds explicit. -/
def tail (κ : Cardinal.{u}) (b : Ordinal.{u}) : Set Ordinal.{u} :=
  {a | b < a ∧ a < κ.ord}

theorem tail_club {κ : Cardinal.{u}} (hω : ℵ₀ ≤ κ) (b : Ordinal.{u})
    (hb : b < κ.ord) : Club κ (tail κ b) := by
  refine ⟨fun a ha => ha.2, ?_, ?_⟩
  · intro δ hδ hlim hsup
    refine ⟨?_,hδ⟩
    by_contra! hn
    have he : tail κ b ∩ Iio δ = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro a ha
      exact not_lt_of_ge (ha.2.le.trans hn) ha.1.1
    rw [he,csSup_empty] at hsup
    exact hlim.bot_lt.ne hsup
  · intro a ha
    let x := succ (max a b)
    have hx : x < κ.ord := (Cardinal.isSuccLimit_ord hω).succ_lt (max_lt ha hb)
    exact ⟨x,⟨(le_max_right _ _).trans_lt (Order.lt_succ _),hx⟩,
      (le_max_left _ _).trans_lt (Order.lt_succ _)⟩

private theorem club_pair {κ : Cardinal.{u}} (hκ : κ.IsRegular) (hω : ℵ₀ < κ)
    (C D : Set Ordinal.{u}) (hC : Club κ C) (hD : Club κ D) :
    Club κ (C ∩ D) := by
  let fam (i : ULift.{u} Bool) := if i.down then C else D
  have hI : #(ULift.{u} Bool) < κ := by
    rw [Cardinal.mk_uLift,Cardinal.mk_bool,Cardinal.lift_ofNat]
    exact (Cardinal.natCast_lt_aleph0 (n := 2)).trans hω
  have hf : ∀ i, Club κ (fam i) := by
    intro i
    obtain ⟨_|_⟩ := i
    · exact hD
    · exact hC
  have h := club_intersection hκ hω hI fam hf
  have he : clubInter κ fam = C ∩ D := by
    ext a
    constructor
    · intro ha
      exact ⟨ha.2 ⟨true⟩,ha.2 ⟨false⟩⟩
    · rintro ⟨haC,haD⟩
      refine ⟨hC.subset haC,?_⟩
      rintro ⟨_|_⟩
      · exact haD
      · exact haC
  rwa [he] at h

theorem stationary_inter_club {κ : Cardinal.{u}} (hκ : κ.IsRegular) (hω : ℵ₀ < κ)
    {S C : Set Ordinal.{u}} (hS : Stationary κ S) (hC : Club κ C) :
    Stationary κ (S ∩ C) := by
  refine ⟨fun a ha => hS.subset ha.1,?_⟩
  intro D hD
  obtain ⟨a,ha,hac,had⟩ := hS.meets (C ∩ D) (club_pair hκ hω C D hC hD)
  exact ⟨a,⟨ha,hac⟩,had⟩

/-- Exercise 20.1, both intersection and arbitrary strict/inclusive tail.
Math Workspace anchor: h-7db99748ce988953 -/
theorem stationary_inter_and_tails {κ : Cardinal.{u}} (hκ : κ.IsRegular) (hω : ℵ₀ < κ)
    (S : Set Ordinal.{u}) (hS : Stationary κ S) :
    (∀ C, Club κ C → Stationary κ (S ∩ C)) ∧
    (∀ b < κ.ord, Stationary κ (S ∩ tail κ b)) ∧
    (∀ b < κ.ord, Stationary κ (S ∩ Ici b)) := by
  refine ⟨fun _ hC => stationary_inter_club hκ hω hS hC,
    fun b hb => stationary_inter_club hκ hω hS (tail_club hω.le b hb),?_⟩
  intro b hb
  refine ⟨fun a ha => hS.subset ha.1,?_⟩
  intro D hD
  obtain ⟨a,⟨ha,hta⟩,had⟩ :=
    (stationary_inter_club hκ hω hS (tail_club hω.le b hb)).meets D hD
  exact ⟨a,⟨ha,hta.1.le⟩,had⟩

/-- The genuine nonzero limit ordinals within κ form a club when κ is uncountable. -/
def limitClub (κ : Cardinal.{u}) : Set Ordinal.{u} :=
  {a | a < κ.ord ∧ IsSuccLimit a}

theorem limit_isClub {κ : Cardinal.{u}} (hω : ℵ₀ < κ) : Club κ (limitClub κ) := by
  refine ⟨fun _ ha => ha.1,fun δ hδ hlim _ => ⟨hδ,hlim⟩,?_⟩
  intro β hβ
  have hβω : β + ω < κ.ord := by
    apply Cardinal.lt_ord.mpr
    rw [Ordinal.card_add,Ordinal.card_omega0]
    exact Cardinal.add_lt_of_lt hω.le (Cardinal.lt_ord.mp hβ) hω
  have hlt : β < β + ω := by
    simpa only [add_zero] using
      (Ordinal.isNormal_add_right β).strictMono Ordinal.omega0_pos
  exact ⟨β+ω,⟨hβω,Ordinal.isSuccLimit_add _ Ordinal.isSuccLimit_omega0⟩,hlt⟩

/-- All true successor ordinals strictly inside the initial ordinal κ. -/
def successorDomain (κ : Cardinal.{u}) : Set Ordinal.{u} :=
  {a | a < κ.ord ∧ ∃ b : Ordinal.{u}, a = succ b}

theorem succ_domain_unbounded {κ : Cardinal.{u}} (hω : ℵ₀ ≤ κ) :
    ∀ β < κ.ord, ∃ a ∈ successorDomain κ, β < a := by
  intro β hβ
  exact ⟨succ β,⟨(Cardinal.isSuccLimit_ord hω).succ_lt hβ,⟨β,rfl⟩⟩,Order.lt_succ _⟩

theorem succ_domain_nonstationary {κ : Cardinal.{u}} (hω : ℵ₀ < κ) :
    ¬ Stationary κ (successorDomain κ) := by
  intro h
  obtain ⟨a,⟨_,b,rfl⟩,_,hl⟩ := h.meets (limitClub κ) (limit_isClub hω)
  exact lt_irrefl _ (hl.succ_lt (Order.lt_succ b))

private noncomputable def predMap (κ : Cardinal.{u}) (a : successorDomain κ) :
    Iio κ.ord :=
  ⟨Classical.choose a.2.2, (Order.lt_succ _).trans (Classical.choose_spec a.2.2 ▸ a.2.1)⟩

private theorem predMap_spec (κ : Cardinal.{u}) (a : successorDomain κ) :
    succ (predMap κ a).1 = a.1 := (Classical.choose_spec a.2.2).symm

theorem succ_domain_injective_regressive (κ : Cardinal.{u}) :
    ∃ f : successorDomain κ → Iio κ.ord, Function.Injective f ∧ ∀ a, (f a).1 < a.1 := by
  refine ⟨predMap κ, ?_, ?_⟩
  · intro a b h
    apply Subtype.ext
    rw [← predMap_spec κ a, ← predMap_spec κ b, h]
  · intro a
    rw [← predMap_spec κ a]
    exact Order.lt_succ _

theorem stationary_no_injective_regressive {κ : Cardinal.{u}}
    (hκ : κ.IsRegular) (hω : ℵ₀ < κ) (S : Set Ordinal.{u}) (hS : Stationary κ S)
    (f : S → Iio κ.ord) (hreg : ∀ a, (f a).1 < a.1) : ¬ Function.Injective f := by
  intro hf
  have h0 : 0 ∉ S := fun h => not_lt_of_ge bot_le (hreg ⟨0,h⟩)
  obtain ⟨i,_,hFi⟩ := fodor hκ hω S hS h0 f hreg
  obtain ⟨a,⟨ha,hea⟩,_⟩ :=
    hFi.meets (limitClub κ) (limit_isClub hω)
  obtain ⟨b,⟨hb,heb⟩,hbt⟩ :=
    hFi.meets (tail κ a) (tail_club hω.le a (hS.subset ha))
  have hab : (⟨a,ha⟩ : S) = ⟨b,hb⟩ := hf (Subtype.ext (hea.trans heb.symm))
  exact (ne_of_lt hbt.1) (congrArg (fun z : S => z.1) hab)

/-- Exercise 20.3: the obstruction and the explicit unbounded nonstationary
successor domain with an injective predecessor map.
Math Workspace anchor: h-6d141a50a519df86 -/
theorem regressive_stationary_boundary {κ : Cardinal.{u}}
    (hκ : κ.IsRegular) (hω : ℵ₀ < κ) :
    (∀ (S : Set Ordinal.{u}), Stationary κ S →
      ∀ f : S → Iio κ.ord, (∀ a, (f a).1 < a.1) → ¬ Function.Injective f) ∧
    (∀ β < κ.ord, ∃ a ∈ successorDomain κ, β < a) ∧
    ¬ Stationary κ (successorDomain κ) ∧
    (∃ f : successorDomain κ → Iio κ.ord, Function.Injective f ∧ ∀ a, (f a).1 < a.1) :=
  ⟨fun S hS f hreg => stationary_no_injective_regressive hκ hω S hS f hreg,
    succ_domain_unbounded hω.le,succ_domain_nonstationary hω,succ_domain_injective_regressive κ⟩

/-- Normal-ideal diagonal union, restricted to the actual initial ordinal. -/
def diagonalUnion (κ : Cardinal.{u})
    (S : (i : Ordinal.{u}) → i < κ.ord → Set Ordinal.{u}) : Set Ordinal.{u} :=
  {a | a < κ.ord ∧ ∃ (i : Ordinal.{u}) (hi : i < κ.ord), i < a ∧ a ∈ S i hi}

theorem diagonal_union_nonstationary {κ : Cardinal.{u}} (hκ : κ.IsRegular) (hω : ℵ₀ < κ)
    (S : (i : Ordinal.{u}) → i < κ.ord → Set Ordinal.{u})
    (hsub : ∀ i hi, S i hi ⊆ Iio κ.ord)
    (hS : ∀ i hi, ¬ Stationary κ (S i hi)) :
    ¬ Stationary κ (diagonalUnion κ S) := by
  classical
  have avoid (i : Ordinal.{u}) (hi : i < κ.ord) :
      ∃ C, Club κ C ∧ Disjoint (S i hi) C := by
    by_contra! hn
    apply hS i hi
    refine ⟨hsub i hi, ?_⟩
    intro C hC
    by_contra! hh
    exact hn C hC (Set.disjoint_left.mpr hh)
  let C i hi := Classical.choose (avoid i hi)
  have hC i hi : Club κ (C i hi) := (Classical.choose_spec (avoid i hi)).1
  have havo i hi : Disjoint (S i hi) (C i hi) := (Classical.choose_spec (avoid i hi)).2
  intro hD
  obtain ⟨a,⟨_,i,hi,hia,haS⟩,_,ha⟩ :=
    hD.meets (diagonal κ C) (diagonal_intersection hκ hω C hC)
  exact Set.disjoint_left.mp (havo i hi) haS (ha i hi hia)

/-- Source example S_i={i+1}. -/
def successorSingleton (κ : Cardinal.{u}) (i : Ordinal.{u}) (_ : i < κ.ord) :
    Set Ordinal.{u} := {succ i}

private theorem singleton_nonstationary {κ : Cardinal.{u}} (hω : ℵ₀ ≤ κ) (a : Ordinal.{u})
    (ha : a < κ.ord) : ¬ Stationary κ ({a} : Set Ordinal.{u}) := by
  intro hS
  obtain ⟨b,hb,ht⟩ := hS.meets (tail κ a) (tail_club hω a ha)
  have he : b = a := Set.mem_singleton_iff.mp hb
  exact lt_irrefl a (he ▸ ht.1)

theorem diagonal_singletons_eq (κ : Cardinal.{u}) :
    diagonalUnion κ (successorSingleton κ) = successorDomain κ := by
  ext a
  constructor
  · rintro ⟨ha,i,hi,hia,hS⟩
    exact ⟨ha,⟨i,Set.mem_singleton_iff.mp hS⟩⟩
  · rintro ⟨ha,b,rfl⟩
    exact ⟨ha,b,(Order.lt_succ b).trans ha,Order.lt_succ b,rfl⟩

/-- Exercise 20.4: the actual normal-ideal closure and actual unbounded
diagonal-union witness.
Math Workspace anchor: h-5848b345134442e9 -/
theorem diagonal_nonstationary_boundary {κ : Cardinal.{u}}
    (hκ : κ.IsRegular) (hω : ℵ₀ < κ) :
    (∀ (S : (i : Ordinal.{u}) → i < κ.ord → Set Ordinal.{u}),
      (∀ i hi, S i hi ⊆ Iio κ.ord) → (∀ i hi, ¬ Stationary κ (S i hi)) →
      ¬ Stationary κ (diagonalUnion κ S)) ∧
    (∀ i hi, successorSingleton κ i hi ⊆ Iio κ.ord) ∧
    (∀ i hi, ¬ Stationary κ (successorSingleton κ i hi)) ∧
    diagonalUnion κ (successorSingleton κ) = successorDomain κ ∧
    (∀ β < κ.ord, ∃ a ∈ diagonalUnion κ (successorSingleton κ), β < a) ∧
    ¬ Stationary κ (diagonalUnion κ (successorSingleton κ)) := by
  refine ⟨diagonal_union_nonstationary hκ hω, ?_, ?_,diagonal_singletons_eq κ, ?_,?_⟩
  · intro i hi a ha
    have he : a = succ i := Set.mem_singleton_iff.mp ha
    exact he.symm ▸ (Cardinal.isSuccLimit_ord hω.le).succ_lt hi
  · intro i hi
    exact singleton_nonstationary hω.le _ ((Cardinal.isSuccLimit_ord hω.le).succ_lt hi)
  · rw [diagonal_singletons_eq]
    exact succ_domain_unbounded hω.le
  · rw [diagonal_singletons_eq]
    exact succ_domain_nonstationary hω

/-- Exercise 20.2, the actual ω and ω₁ cofinality classes at ω₂.
Math Workspace anchor: h-eff4dd7c586e6232 -/
theorem distinct_cofinality_classes :
    let κ := Cardinal.aleph (2 : Ordinal.{u})
    let ν := Cardinal.aleph (1 : Ordinal.{u})
    Stationary κ (MathLibrary.Logic.StationaryCofinality.cofinalityClass κ ℵ₀) ∧
    Stationary κ (MathLibrary.Logic.StationaryCofinality.cofinalityClass κ ν) ∧
    Disjoint (MathLibrary.Logic.StationaryCofinality.cofinalityClass κ ℵ₀)
      (MathLibrary.Logic.StationaryCofinality.cofinalityClass κ ν) := by
  dsimp only
  have hκ : (Cardinal.aleph (2 : Ordinal.{u})).IsRegular := by
    simpa only [one_add_one_eq_two] using Cardinal.isRegular_aleph_add_one (1 : Ordinal.{u})
  have h01 : ℵ₀ < Cardinal.aleph (1 : Ordinal.{u}) := by
    rw [← Cardinal.aleph_zero,Cardinal.aleph_lt_aleph]
    exact zero_lt_one
  have h12 : Cardinal.aleph (1 : Ordinal.{u}) < Cardinal.aleph (2 : Ordinal.{u}) := by
    rw [Cardinal.aleph_lt_aleph]
    exact one_lt_two
  have h02 := h01.trans h12
  refine ⟨MathLibrary.Logic.StationaryCofinality.stationary_cofinality_class hκ h02
      Cardinal.isRegular_aleph0 h02,
    MathLibrary.Logic.StationaryCofinality.stationary_cofinality_class hκ h02
      Cardinal.isRegular_aleph_one h12,?_⟩
  apply Set.disjoint_left.mpr
  intro a ha hb
  exact h01.ne (ha.2.symm.trans hb.2)

private theorem club_stationary {κ : Cardinal.{u}} (hκ : κ.IsRegular) (hω : ℵ₀ < κ)
    (C : Set Ordinal.{u}) (hC : Club κ C) : Stationary κ C := by
  refine ⟨hC.subset,?_⟩
  intro D hD
  have h := club_pair hκ hω C D hC hD
  have hp : (0 : Ordinal.{u}) < κ.ord :=
    Cardinal.ord_pos.mpr (Cardinal.aleph0_pos.trans hω)
  obtain ⟨a,ha,_⟩ := h.unbounded 0 hp
  exact ⟨a,ha.1,ha.2⟩

/-- Group an actual complete stationary partition along a surjection.
Proofs include stationarity, pairwise disjointness and equality of the full union.
Math Workspace anchor: h-127a395b779c74ba -/
theorem coarsen_stationary_partition {κ ν : Cardinal.{u}} (hν : 0 < ν) (hle : ν ≤ κ)
    (S : Set Ordinal.{u}) (P : Iio κ.ord → Set Ordinal.{u})
    (hP : ∀ i, Stationary κ (P i)) (hd : Pairwise (fun i j => Disjoint (P i) (P j)))
    (hu : (⋃ i, P i) = S) :
    ∃ (f : Iio κ.ord → Iio ν.ord) (Q : Iio ν.ord → Set Ordinal.{u}),
      Function.Surjective f ∧
      (∀ j, Q j = {a | ∃ i, f i = j ∧ a ∈ P i}) ∧
      (∀ j, Stationary κ (Q j)) ∧ Pairwise (fun j k => Disjoint (Q j) (Q k)) ∧
      (⋃ j, Q j) = S := by
  classical
  let f (i : Iio κ.ord) : Iio ν.ord :=
    if hi : i.1 < ν.ord then ⟨i.1,hi⟩ else ⟨0,Cardinal.ord_pos.mpr hν⟩
  have hs : Function.Surjective f := by
    intro j
    let i : Iio κ.ord := ⟨j.1,j.2.trans_le (Cardinal.ord_le_ord.mpr hle)⟩
    exact ⟨i,by
      apply Subtype.ext
      simp [f,i,show j.1 < ν.ord from j.2]⟩
  let Q (j : Iio ν.ord) : Set Ordinal.{u} := {a | ∃ i, f i = j ∧ a ∈ P i}
  refine ⟨f,Q,hs,fun _ => rfl,?_ ,?_,?_⟩
  · intro j
    obtain ⟨i,hi⟩ := hs j
    refine ⟨?_,?_⟩
    · rintro a ⟨k,_,ha⟩
      exact (hP k).subset ha
    · intro C hC
      obtain ⟨a,ha,hac⟩ := (hP i).meets C hC
      exact ⟨a,⟨i,hi,ha⟩,hac⟩
  · intro j k hjk
    apply Set.disjoint_left.mpr
    rintro a ⟨i,hi,ha⟩ ⟨l,hl,hal⟩
    have hil : i ≠ l := fun he => hjk (hi.symm.trans (he ▸ hl))
    exact Set.disjoint_left.mp (hd hil) ha hal
  · rw [← hu]
    ext a
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨j,i,_,ha⟩
      exact ⟨i,ha⟩
    · rintro ⟨i,ha⟩
      exact ⟨f i,i,rfl,ha⟩

/-- Exercise 20.5, the actual nonzero limit set at ω₁, first fully
partitioned into κ stationary parts, then fully partitioned into every
chosen nonzero cardinal ≤κ.
Math Workspace anchor: h-127a395b779c74ba -/
theorem limit_omega_one_partitions :
    let κ := Cardinal.aleph (1 : Ordinal.{u})
    let S := limitClub κ
    (∃ P : Iio κ.ord → Set Ordinal.{u},
      (∀ i, Stationary κ (P i)) ∧ Pairwise (fun i j => Disjoint (P i) (P j)) ∧
      (⋃ i, P i) = S) ∧
    (∀ ν : Cardinal.{u}, 0 < ν → ν ≤ κ →
      ∃ Q : Iio ν.ord → Set Ordinal.{u},
        (∀ i, Stationary κ (Q i)) ∧ Pairwise (fun i j => Disjoint (Q i) (Q j)) ∧
        (⋃ i, Q i) = S) := by
  dsimp only
  have h01 : ℵ₀ < Cardinal.aleph (1 : Ordinal.{u}) := by
    rw [← Cardinal.aleph_zero, Cardinal.aleph_lt_aleph]
    exact zero_lt_one
  have hS := club_stationary Cardinal.isRegular_aleph_one h01 _ (limit_isClub h01)
  have hS' : Stationary (succ (ℵ₀ : Cardinal.{u})) (limitClub (succ ℵ₀)) := by
    simpa only [Cardinal.succ_aleph0] using hS
  have hex := MathLibrary.Logic.StationarySplitting.successor_stationary_partition
    (ℵ₀ : Cardinal.{u}) le_rfl _ hS'
  rw [Cardinal.succ_aleph0] at hex
  obtain ⟨P,hP,hd,hu⟩ := hex
  refine ⟨⟨P,hP,hd,hu⟩,?_⟩
  intro ν hν hle
  obtain ⟨_,Q,_,_,hQ,hdQ,huQ⟩ := coarsen_stationary_partition hν hle _ P hP hd hu
  exact ⟨Q,hQ,hdQ,huQ⟩

end MathLibrary.Logic.StationaryExamples
