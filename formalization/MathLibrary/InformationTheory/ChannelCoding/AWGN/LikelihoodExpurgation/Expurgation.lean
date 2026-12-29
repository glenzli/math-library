import MathLibrary.InformationTheory.ChannelCoding.AWGN.LikelihoodExpurgation.Model

/-!
# Expurgation with both a per-message error and a power constraint
-/

open scoped BigOperators ENNReal NNReal
open Classical MeasureTheory Set

namespace MathLibrary.InformationTheory.ChannelCoding.AWGN

noncomputable section

private def redirect {K M : ℕ} (e : Fin K ↪ Fin M) (fallback : Fin K) (m : Fin M) : Fin K :=
  if h : ∃ j, e j = m then Classical.choose h else fallback

private theorem redirect_kept {K M : ℕ} (e : Fin K ↪ Fin M) (fallback : Fin K) (j : Fin K) :
    redirect e fallback (e j) = j := by
  let h : ∃ k, e k = e j := ⟨j,rfl⟩
  rw [redirect,dif_pos h]
  exact e.injective (Classical.choose_spec h)

def Code.restrict {n M K : ℕ} (C : Code n M) (e : Fin K ↪ Fin M) (fallback : Fin K) : Code n K where
  encode := C.encode ∘ e
  decode := redirect e fallback ∘ C.decode
  measurable_decode := (measurable_of_countable _).comp C.measurable_decode

theorem Code.restrict_error_le {n M K : ℕ} (C : Code n M) (e : Fin K ↪ Fin M)
    (fallback : Fin K) (N : ℝ≥0) (j : Fin K) :
    (C.restrict e fallback).messageError N j ≤ C.messageError N (e j) := by
  change (wordRow N (C.encode (e j))).real
      {y | redirect e fallback (C.decode y) ≠ j} ≤ (wordRow N (C.encode (e j))).real {y | C.decode y ≠ e j}
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono
  intro y hy he
  exact hy (he ▸ redirect_kept e fallback j)

def Code.energyPenalty {n M : ℕ} (C : Code n M) (P N : ℝ≥0) (m : Fin M) : ℝ :=
  C.messageError N m + if (n:ℝ)*P < wordEnergy (C.encode m) then 1 else 0

theorem Code.energyPenalty_nonneg {n M : ℕ} (C : Code n M) (P N : ℝ≥0) (m : Fin M) :
    0 ≤ C.energyPenalty P N m :=
  add_nonneg (C.messageError_nonneg N m) (by split <;> norm_num)

def Code.averagePenalty {n M : ℕ} (C : Code n M) (P N : ℝ≥0) : ℝ :=
  (∑ m, C.energyPenalty P N m)/M

theorem Code.expurgate_energy_and_error {n M : ℕ} (C : Code n M) (P N : ℝ≥0) (hM : 0 < M)
    {δ a : ℝ} (hδ : δ < a) (ha : 0 < a) (ha₁ : a < 1) (hMean : C.averagePenalty P N ≤ δ) :
    ∃ (K : ℕ) (e : Fin K ↪ Fin M) (fallback : Fin K),
      (M:ℝ)*(1-δ/a) ≤ K ∧ (C.restrict e fallback).powerConstraint P ∧
      ∀ j, (C.restrict e fallback).messageError N j ≤ a := by
  let good := (Finset.univ : Finset (Fin M)).filter (fun m => C.energyPenalty P N m ≤ a)
  let bad := (Finset.univ : Finset (Fin M)).filter (fun m => a < C.energyPenalty P N m)
  have hcard : good.card+bad.card = M := by
    simpa [good,bad,not_le] using Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin M))) (fun m => C.energyPenalty P N m ≤ a)
  have hM₀ : 0 < (M:ℝ) := Nat.cast_pos.mpr hM
  have hSum : (∑ m, C.energyPenalty P N m) ≤ (M:ℝ)*δ := by
    simpa only [mul_comm] using (div_le_iff₀ hM₀).mp hMean
  have hBad : (bad.card:ℝ)*a ≤ (M:ℝ)*δ := by
    calc
      _ = ∑ _ ∈ bad, a := by simp
      _ ≤ ∑ m ∈ bad, C.energyPenalty P N m :=
        Finset.sum_le_sum fun m hm => (Finset.mem_filter.mp hm).2.le
      _ ≤ ∑ m, C.energyPenalty P N m :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun m _ _ => C.energyPenalty_nonneg P N m)
      _ ≤ _ := hSum
  have hBad' : (bad.card:ℝ) ≤ (M:ℝ)*(δ/a) := by
    rw [← mul_div_assoc]
    exact (le_div_iff₀ ha).mpr hBad
  have hKeeps : (M:ℝ)*(1-δ/a) ≤ good.card := by
    have hR : (good.card:ℝ)+bad.card = M := by exact_mod_cast hcard
    nlinarith only [hR,hBad']
  have hK : 0 < good.card := Nat.cast_pos.mp
    ((mul_pos hM₀ (sub_pos.mpr ((div_lt_one ha).mpr hδ))).trans_le hKeeps)
  let e₀ : good ≃ Fin good.card := Fintype.equivFinOfCardEq (Fintype.card_coe good)
  let e : Fin good.card ↪ Fin M := e₀.symm.toEmbedding.trans (Function.Embedding.subtype _)
  let fallback : Fin good.card := ⟨0,hK⟩
  have hgood (j : Fin good.card) : C.energyPenalty P N (e j) ≤ a :=
    (Finset.mem_filter.mp (e₀.symm j).property).2
  have hpow (j : Fin good.card) : wordEnergy (C.encode (e j)) ≤ (n:ℝ)*P := by
    by_contra! h
    have ht := hgood j
    rw [Code.energyPenalty,if_pos h] at ht
    linarith only [ht,C.messageError_nonneg N (e j),ha₁]
  refine ⟨good.card,e,fallback,hKeeps,hpow,?_⟩
  intro j
  exact (C.restrict_error_le e fallback N j).trans (by
    simpa [Code.energyPenalty,not_lt_of_ge (hpow j)] using hgood j)

/-- Math Workspace anchor: #h-410308bbd7fa0c87

The prescribed average penalty retains at least 95 percent of the messages.
Every retained word meets the power constraint, with redecoded error at most five percent. -/
theorem awgn_expurgation_exercise_17_4 {n M : ℕ} (C : Code n M) (P N : ℝ≥0) (hM : 0 < M)
    (h : C.averagePenalty P N ≤ 0.0025) :
    ∃ (K : ℕ) (e : Fin K ↪ Fin M) (fallback : Fin K),
      (M:ℝ)*0.95 ≤ K ∧ (C.restrict e fallback).powerConstraint P ∧
      ∀ j, (C.restrict e fallback).messageError N j ≤ 0.05 := by
  have hc := C.expurgate_energy_and_error P N hM (δ := 0.0025) (a := 0.05)
    (by norm_num) (by norm_num) (by norm_num) h
  have hnum : (1-0.0025/0.05:ℝ) = 0.95 := by norm_num
  rwa [hnum] at hc

end

end MathLibrary.InformationTheory.ChannelCoding.AWGN
