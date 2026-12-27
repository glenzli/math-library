import MathLibrary.Logic.ClubStationary

namespace MathLibrary.Logic.StationaryCofinality

open Cardinal Ordinal Set Order
open MathLibrary.Logic.ClubStationary
universe u

/-- The points of the initial ordinal of κ whose ordinal cofinality is ν. -/
def cofinalityClass (κ ν : Cardinal.{u}) : Set Ordinal.{u} :=
  {a | a < κ.ord ∧ a.cof = ν}

/-- Math Workspace anchor: h-78a4d0b313084f63
Every infinite regular cofinality strictly below a regular uncountable
cardinal occurs stationarily often in that cardinal. -/
theorem stationary_cofinality_class {κ ν : Cardinal.{u}}
    (hκ : κ.IsRegular) (_hω : ℵ₀ < κ) (hν : ν.IsRegular) (hνκ : ν < κ) :
    Stationary κ (cofinalityClass κ ν) := by
  classical
  refine ⟨fun _ h => h.1, ?_⟩
  intro C hC
  -- A stage is defined from *all* earlier stages, each bounded in κ.
  let B (i : Ordinal.{u}) : Type (u+1) := (hi : i < ν.ord) → C
  let priorBound (i : Ordinal.{u}) (rec : (j : Ordinal.{u}) → j < i → B j)
      (hi : i < ν.ord) : Ordinal.{u} :=
    Ordinal.blsub i (fun j hj => (rec j hj (hj.trans hi)).1)
  have priorBound_lt (i : Ordinal.{u}) (rec : (j : Ordinal.{u}) → j < i → B j)
      (hi : i < ν.ord) : priorBound i rec hi < κ.ord := by
    apply Cardinal.blsub_lt_ord_of_isRegular hκ ((Cardinal.lt_ord.mp hi).trans hνκ)
    intro j hj
    exact hC.subset (rec j hj (hj.trans hi)).2
  let step (i : Ordinal.{u}) (rec : (j : Ordinal.{u}) → j < i → B j) : B i :=
    fun hi =>
      let h := hC.unbounded (priorBound i rec hi) (priorBound_lt i rec hi)
      ⟨Classical.choose h, (Classical.choose_spec h).1⟩
  let g : (i : Ordinal.{u}) → B i := WellFounded.fix Ordinal.lt_wf step
  have g_eq (i : Ordinal.{u}) : g i = step i (fun j _ => g j) :=
    WellFounded.fix_eq Ordinal.lt_wf step i
  have hstep (i : Ordinal.{u}) (hi : i < ν.ord) :
      priorBound i (fun j _ => g j) hi < (g i hi).1 := by
    rw [g_eq i]
    exact (Classical.choose_spec (hC.unbounded (priorBound i (fun j _ => g j) hi)
      (priorBound_lt i (fun j _ => g j) hi))).2
  let f : Iio ν.ord → Ordinal.{u} := fun i => (g i.1 i.2).1
  have hf : StrictMono f := by
    intro i j hij
    have hlt : f i < priorBound j.1 (fun k _ => g k) j.2 :=
      Ordinal.lt_blsub (fun k (hk : k < j.1) => (g k (hk.trans j.2)).1) i.1 hij
    exact hlt.trans (hstep j.1 j.2)
  have hmem (i : Iio ν.ord) : f i ∈ C := (g i.1 i.2).2
  let δ : Ordinal.{u} := ⨆ i, f i
  have hδ : δ < κ.ord := by
    change (⨆ i : Iio ν.ord, (g i.1 i.2).1) < κ.ord
    rw [Ordinal.iSup_Iio_eq_bsup (f := fun a ha => (g a ha).1)]
    apply Cardinal.bsup_lt_ord_of_isRegular hκ (by rw [Cardinal.card_ord]; exact hνκ)
    intro i hi
    exact hC.subset (g i hi).2
  have hνlim : IsSuccLimit ν.ord := Cardinal.isSuccLimit_ord hν.1
  have hbelow (i : Iio ν.ord) : f i < δ := by
    let j : Iio ν.ord := ⟨succ i.1, hνlim.succ_lt i.2⟩
    exact (hf (show i < j from Order.lt_succ i.1)).trans_le (Ordinal.le_iSup f j)
  have hcof : δ.cof = ν := (Ordinal.cof_iSup_Iio hf hνlim.isSuccPrelimit).trans hν.cof_ord
  have hlim : IsSuccLimit δ := by
    refine Order.isSuccLimit_iff.mpr ⟨?_, Order.isSuccPrelimit_iff_succ_lt.mpr ?_⟩
    · let i₀ : Iio ν.ord := ⟨0, hν.ord_pos⟩
      exact ne_of_gt (bot_le.trans_lt (hbelow i₀))
    · intro γ hγ
      obtain ⟨i, hi⟩ := Ordinal.lt_iSup_iff.mp hγ
      exact (Order.succ_le_of_lt hi).trans_lt (hbelow i)
  have hclosed : sSup (C ∩ Iio δ) = δ := by
    have hbd : BddAbove (C ∩ Iio δ) := ⟨δ, fun _ h => h.2.le⟩
    let i₀ : Iio ν.ord := ⟨0, hν.ord_pos⟩
    have hne : (C ∩ Iio δ).Nonempty := ⟨f i₀,hmem i₀,hbelow i₀⟩
    apply le_antisymm (csSup_le hne fun _ h => h.2.le)
    apply le_of_not_gt
    intro hlt
    obtain ⟨i, hi⟩ := Ordinal.lt_iSup_iff.mp hlt
    exact (not_lt_of_ge (le_csSup hbd ⟨hmem i,hbelow i⟩)) hi
  exact ⟨δ, ⟨hδ, hcof⟩, hC.closed δ hδ hlim hclosed⟩

end MathLibrary.Logic.StationaryCofinality
