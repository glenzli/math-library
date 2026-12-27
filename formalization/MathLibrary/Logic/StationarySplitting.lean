import MathLibrary.Logic.ClubStationary
import Mathlib.SetTheory.Cardinal.Pigeonhole

namespace MathLibrary.Logic.StationarySplitting

open Cardinal Ordinal Set Order
open MathLibrary.Logic.ClubStationary
universe u

private def tail (κ : Cardinal.{u}) (b : Ordinal.{u}) : Set Ordinal.{u} :=
  {a | a < κ.ord ∧ b < a}

private theorem tail_club {κ : Cardinal.{u}} (hω : ℵ₀ < κ) {b : Ordinal.{u}}
    (hb : b < κ.ord) : Club κ (tail κ b) := by
  refine ⟨fun _ h => h.1, ?_, ?_⟩
  · intro δ hδ hlim hSup
    refine ⟨hδ, ?_⟩
    by_contra! hle
    have hempty : tail κ b ∩ Iio δ = ∅ := by
      ext a
      constructor
      · intro ha
        exact False.elim ((not_lt_of_ge hle) (ha.1.2.trans ha.2))
      · simp
    rw [hempty, csSup_empty] at hSup
    exact hlim.bot_lt.ne hSup
  · intro β hβ
    refine ⟨succ (max β b), ⟨(Cardinal.isSuccLimit_ord hω.le).succ_lt
      (max_lt_iff.mpr ⟨hβ,hb⟩), ?_⟩, ?_⟩
    · exact (le_max_right _ _).trans_lt (Order.lt_succ _)
    · exact (le_max_left _ _).trans_lt (Order.lt_succ _)

private theorem stationary_mono {κ : Cardinal.{u}} {S T : Set Ordinal.{u}}
    (h : Stationary κ S) (hst : S ⊆ T) (ht : T ⊆ Iio κ.ord) : Stationary κ T :=
  ⟨ht, fun C hc => by obtain ⟨a, ha, hC⟩ := h.meets C hc; exact ⟨a,hst ha,hC⟩⟩

private theorem tail_stationary {κ : Cardinal.{u}} (hκ : κ.IsRegular) (hω : ℵ₀ < κ)
    {S : Set Ordinal.{u}} (hs : Stationary κ S) {b : Ordinal.{u}} (hb : b < κ.ord) :
    Stationary κ (S ∩ tail κ b) := by
  classical
  refine ⟨fun a ha => hs.subset ha.1, ?_⟩
  intro C hC
  let F (i : ULift.{u} Bool) : Set Ordinal.{u} := if i.down then C else tail κ b
  have hF (i : ULift.{u} Bool) : Club κ (F i) := by
    rcases i with ⟨i⟩
    cases i
    · simpa [F] using tail_club hω hb
    · simpa [F] using hC
  have hI : #(ULift.{u} Bool) < κ := by
    rw [Cardinal.mk_uLift, Cardinal.mk_bool]
    exact (show (Cardinal.lift.{u,0} (2 : Cardinal.{0})) < ℵ₀ by simp).trans hω
  obtain ⟨a, ha, haF⟩ := hs.meets _ (club_intersection hκ hω hI F hF)
  exact ⟨a, ⟨ha, by simpa [F] using haF.2 (ULift.up false)⟩,
    by simpa [F] using haF.2 (ULift.up true)⟩

private theorem interval_card {ν : Cardinal.{u}} {β : Ordinal.{u}}
    (hlo : ν.ord ≤ β) (hhi : β < (succ ν).ord) : β.card = ν :=
  ((Order.lt_succ_iff.mp (Cardinal.lt_ord.mp hhi))).antisymm (Cardinal.ord_le.mp hlo)

private noncomputable def rowEquiv (ν : Cardinal.{u}) (β : Ordinal.{u})
    (hlo : ν.ord ≤ β) (hhi : β < (succ ν).ord) : Iio ν.ord ≃ Iio β :=
  Classical.choice (Cardinal.eq.mp (by rw [Ordinal.mk_Iio_ordinal, Ordinal.mk_Iio_ordinal,
    Cardinal.card_ord, interval_card hlo hhi]))

/-- The ξ-row domain is the stationary set restricted above ν and ξ. -/
private def rowDomain (ν : Cardinal.{u}) (S : Set Ordinal.{u}) (ξ : Iio (succ ν).ord) :
    Set Ordinal.{u} := S ∩ tail (succ ν) (max ν.ord ξ.1)

private noncomputable def rowIndex (ν : Cardinal.{u}) (S : Set Ordinal.{u})
    (ξ : Iio (succ ν).ord) (β : rowDomain ν S ξ) : Iio ν.ord :=
  let e := rowEquiv ν β.1 ((le_max_left _ _).trans β.2.2.2.le) β.2.2.1
  e.symm ⟨ξ.1, (le_max_right _ _).trans_lt β.2.2.2⟩

private def piece (ν : Cardinal.{u}) (S : Set Ordinal.{u}) (ξ : Iio (succ ν).ord)
    (i : Iio ν.ord) : Set Ordinal.{u} := {β | ∃ h : β ∈ rowDomain ν S ξ, rowIndex ν S ξ ⟨β,h⟩ = i}

private theorem piece_subset {ν : Cardinal.{u}} {S : Set Ordinal.{u}} (ξ : Iio (succ ν).ord)
    (i : Iio ν.ord) : piece ν S ξ i ⊆ S :=
  fun _ h => h.choose.1

private theorem stationary_row {ν : Cardinal.{u}} (hν : ℵ₀ ≤ ν) {S : Set Ordinal.{u}}
    (hS : Stationary (succ ν) S) (ξ : Iio (succ ν).ord) :
    ∃ i : Iio ν.ord, Stationary (succ ν) (piece ν S ξ i) := by
  classical
  let κ := succ ν
  have hκ : κ.IsRegular := Cardinal.isRegular_succ hν
  have hω : ℵ₀ < κ := hν.trans_lt (Order.lt_succ _)
  have hlt : ν.ord < κ.ord := Cardinal.ord_lt_ord.mpr (Order.lt_succ _)
  have hT : Stationary κ (rowDomain ν S ξ) :=
    tail_stationary hκ hω hS (max_lt_iff.mpr ⟨hlt,ξ.2⟩)
  let f (β : rowDomain ν S ξ) : Iio κ.ord :=
    ⟨(rowIndex ν S ξ β).1, (rowIndex ν S ξ β).2.trans hlt⟩
  have hreg (β : rowDomain ν S ξ) : (f β).1 < β.1 :=
    (rowIndex ν S ξ β).2.trans ((le_max_left _ _).trans_lt β.2.2.2)
  have h0 : 0 ∉ rowDomain ν S ξ := by
    intro h
    exact (not_lt_of_ge (zero_le _)) h.2.2
  obtain ⟨i, hi, hF⟩ := fodor hκ hω _ hT h0 f hreg
  obtain ⟨a, ha, _⟩ := hF.meets _ (tail_club hω hκ.ord_pos)
  obtain ⟨haT, hei⟩ := ha
  have hil : i < ν.ord := hei ▸ (rowIndex ν S ξ ⟨a,haT⟩).2
  refine ⟨⟨i,hil⟩, ?_⟩
  convert hF using 1
  ext β
  change (∃ h : β ∈ rowDomain ν S ξ, rowIndex ν S ξ ⟨β,h⟩ = ⟨i,hil⟩) ↔
    (∃ h : β ∈ rowDomain ν S ξ, (f ⟨β,h⟩).1 = i)
  simp [Subtype.ext_iff, f]

private theorem piece_disjoint {ν : Cardinal.{u}} {S : Set Ordinal.{u}}
    (i : Iio ν.ord) {ξ η : Iio (succ ν).ord} (hne : ξ ≠ η) :
    Disjoint (piece ν S ξ i) (piece ν S η i) := by
  apply Set.disjoint_left.mpr
  intro β hβξ hβη
  obtain ⟨hξ, eξ⟩ := hβξ
  obtain ⟨hη, eη⟩ := hβη
  let e := rowEquiv ν β ((le_max_left _ _).trans hξ.2.2.le) hξ.2.1
  have hξeq : e i = ⟨ξ.1, (le_max_right _ _).trans_lt hξ.2.2⟩ := by
    change e.symm _ = i at eξ
    rw [← eξ, Equiv.apply_symm_apply]
  have hηeq : e i = ⟨η.1, (le_max_right _ _).trans_lt hη.2.2⟩ := by
    change e.symm _ = i at eη
    rw [← eη, Equiv.apply_symm_apply]
  apply hne
  apply Subtype.ext
  exact congrArg (fun z : Iio β => z.1) (hξeq.symm.trans hηeq)

/-- Math Workspace anchor: h-b480e79ebd3047a5
Every stationary subset of an infinite successor cardinal admits a partition
indexed by that entire initial ordinal, into pairwise disjoint stationary sets. -/
theorem successor_stationary_partition (ν : Cardinal.{u}) (hν : ℵ₀ ≤ ν)
    (S : Set Ordinal.{u}) (hS : Stationary (succ ν) S) :
    ∃ P : Iio (succ ν).ord → Set Ordinal.{u},
      (∀ ξ, Stationary (succ ν) (P ξ)) ∧
      Pairwise (fun ξ η => Disjoint (P ξ) (P η)) ∧ (⋃ ξ, P ξ) = S := by
  classical
  let κ := succ ν
  let K := Iio κ.ord
  let L := Iio ν.ord
  let r (ξ : K) : L := Classical.choose (stationary_row hν hS ξ)
  have hr (ξ : K) : Stationary κ (piece ν S ξ (r ξ)) :=
    Classical.choose_spec (stationary_row hν hS ξ)
  have hkcard : #K = succ #L := by
    change #(Iio (succ ν).ord) = succ #(Iio ν.ord)
    rw [Ordinal.mk_Iio_ordinal, Ordinal.mk_Iio_ordinal, Cardinal.card_ord, Cardinal.card_ord, Cardinal.lift_succ]
  have hkω : ℵ₀ ≤ #K := by
    change ℵ₀ ≤ #(Iio (succ ν).ord)
    rw [Ordinal.mk_Iio_ordinal, Cardinal.card_ord, ← Cardinal.lift_aleph0.{u+1,u}, Cardinal.lift_le]
    exact hν.trans (le_succ _)
  obtain ⟨i, hi⟩ := Cardinal.infinite_pigeonhole_card_lt r (hkcard ▸ Order.lt_succ #L) hkω
  let A : Set K := r ⁻¹' {i}
  have hA : #A = #K := by
    apply le_antisymm (Cardinal.mk_subtype_le _)
    rw [hkcard]
    exact Order.succ_le_of_lt hi
  let e : K ≃ A := Classical.choice (Cardinal.eq.mp hA.symm)
  let ξ (j : K) : K := (e j).1
  have hξ : Function.Injective ξ := fun _ _ h => e.injective (Subtype.ext h)
  have hri (j : K) : r (ξ j) = i := (e j).2
  let B (j : K) : Set Ordinal.{u} := piece ν S (ξ j) i
  have hB (j : K) : Stationary κ (B j) := by simpa [B, hri j] using hr (ξ j)
  have hBS (j : K) : B j ⊆ S := piece_subset _ _
  have hdis : Pairwise (fun j k : K => Disjoint (B j) (B k)) :=
    fun _ _ h => piece_disjoint _ (hξ.ne h)
  let rem : Set Ordinal.{u} := S \ ⋃ j, B j
  let j₀ : K := ⟨0, (Cardinal.isRegular_succ hν).ord_pos⟩
  let P (j : K) : Set Ordinal.{u} := if j = j₀ then B j ∪ rem else B j
  have hBP (j : K) : B j ⊆ P j := by
    intro a ha
    by_cases hj : j = j₀
    · simp only [P, if_pos hj]
      exact Or.inl ha
    · simp only [P, if_neg hj]
      exact ha
  have hPS (j : K) : P j ⊆ S := by
    intro a ha
    by_cases hj : j = j₀
    · simp only [P, if_pos hj] at ha
      exact ha.elim (fun h => hBS j h) (fun h => h.1)
    · exact hBS j (by simpa [P,hj] using ha)
  have hrem (j : K) : Disjoint rem (B j) := by
    apply Set.disjoint_left.mpr
    intro a ha hb
    exact ha.2 (Set.mem_iUnion.mpr ⟨j,hb⟩)
  refine ⟨P, fun j => stationary_mono (hB j) (hBP j) ((hPS j).trans hS.subset), ?_, ?_⟩
  · intro j k hjk
    by_cases hj : j = j₀ <;> by_cases hk : k = j₀
    · exact False.elim (hjk (hj.trans hk.symm))
    · simpa [P,hj,hk, disjoint_union_left] using And.intro (hdis hjk) (hrem k)
    · simpa [P,hj,hk, disjoint_union_right] using And.intro (hdis hjk) (hrem j).symm
    · simpa [P,hj,hk] using hdis hjk
  · ext a
    constructor
    · intro ha
      obtain ⟨j,hj⟩ := Set.mem_iUnion.mp ha
      exact hPS j hj
    · intro ha
      by_cases hm : a ∈ ⋃ j, B j
      · obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hm
        exact Set.mem_iUnion.mpr ⟨j,hBP j hj⟩
      · refine Set.mem_iUnion.mpr ⟨j₀, ?_⟩
        simp only [P, if_pos rfl]
        exact Or.inr ⟨ha,hm⟩

end MathLibrary.Logic.StationarySplitting
