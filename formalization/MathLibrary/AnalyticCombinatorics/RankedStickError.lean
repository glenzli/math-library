import MathLibrary.AnalyticCombinatorics.RoundedStickCoupling
import Mathlib.Order.ConditionallyCompleteLattice.Finset
import Mathlib.Logic.Equiv.Finset

namespace MathLibrary.AnalyticCombinatorics
open Finset Filter MeasureTheory ProbabilityTheory
open scoped Classical Topology ENNReal
noncomputable section

/-- The true positive-threshold label set is finite for every summable
sequence. No finite truncation or guessed tail order is imposed. Math Workspace anchor: h-6db324e117a58d4c -/
theorem rankAbove_finite (a : ℕ→ℝ) (ha : Summable a) (t : ℝ) (ht : 0<t) :
    Set.Finite {i | t<a i} := by
  obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp ha.tendsto_atTop_zero t ht
  apply (Set.finite_lt_nat N).subset
  intro i hi
  change t<a i at hi
  by_contra! h
  have hh:=hN i (Nat.le_of_not_gt (show ¬ i<N from h))
  rw [Real.dist_eq,sub_zero] at hh
  linarith [le_abs_self (a i)]

/-- Math Workspace anchor: h-6db324e117a58d4c -/
def rankAbove (a : ℕ→ℝ) (ha : Summable a) (t : ℝ) (ht : 0<t) : Finset ℕ :=
  (rankAbove_finite a ha t ht).toFinset

/-- Math Workspace anchor: h-6db324e117a58d4c -/
theorem rankAbove_mem (a : ℕ→ℝ) (ha : Summable a) (t : ℝ) (ht : 0<t) (i : ℕ) :
    i∈rankAbove a ha t ht ↔ t<a i :=
  (rankAbove_finite a ha t ht).mem_toFinset

/-- Math Workspace anchor: h-6db324e117a58d4c -/
abbrev RankChoices (j : ℕ) := {s : Finset ℕ // s.card=j+1}

/-- Math Workspace anchor: h-6db324e117a58d4c -/
instance rankChoicesNonempty (j : ℕ) : Nonempty (RankChoices j) :=
  ⟨⟨range (j+1),card_range _⟩⟩

/-- Math Workspace anchor: h-6db324e117a58d4c -/
theorem rankChoices_nonempty {j : ℕ} (s : RankChoices j) : s.val.Nonempty :=
  card_pos.mp (by rw [s.prop]; omega)

/-- The jth order statistic is the supremum of minima of all (j+1)-element
sets of labels. This includes the required zero-padding for finite support. Math Workspace anchor: h-6db324e117a58d4c -/
def rankChoiceMin (a : ℕ→ℝ) (j : ℕ) (s : RankChoices j) : ℝ :=
  s.val.inf' (rankChoices_nonempty s) a

/-- Math Workspace anchor: h-6db324e117a58d4c -/
def rankedSequence (a : ℕ→ℝ) (j : ℕ) : ℝ :=
  ⨆ s : RankChoices j,rankChoiceMin a j s

/-- Math Workspace anchor: h-6db324e117a58d4c -/
theorem rankChoiceMin_bdd (a : ℕ→ℝ) (ha : Summable a) (h0 : ∀ i,0≤a i) (j : ℕ) :
    BddAbove (Set.range (rankChoiceMin a j)) := by
  refine ⟨∑' i,a i,?_⟩
  rintro y ⟨s,rfl⟩
  obtain ⟨i,hi⟩:=rankChoices_nonempty s
  exact (Finset.inf'_le a hi).trans (ha.le_tsum i (fun k _=>h0 k))

/-- Math Workspace anchor: h-6db324e117a58d4c -/
theorem rankedSequence_nonneg (a : ℕ→ℝ) (ha : Summable a) (h0 : ∀ i,0≤a i) (j : ℕ) :
    0≤rankedSequence a j := by
  let s : RankChoices j := ⟨range (j+1),card_range _⟩
  have hs : 0≤rankChoiceMin a j s := Finset.le_inf' _ _ (fun i _=>h0 i)
  exact hs.trans (le_ciSup (rankChoiceMin_bdd a ha h0 j) s)

/-- The actual strict exceedance counts are exactly preserved, with the
ranked exceedance set the initial segment of that exact length. Math Workspace anchor: h-6db324e117a58d4c -/
theorem rankedSequence_threshold (a : ℕ→ℝ) (ha : Summable a) (h0 : ∀ i,0≤a i)
    (t : ℝ) (ht : 0<t) (j : ℕ) :
    t<rankedSequence a j ↔ j<(rankAbove a ha t ht).card := by
  rw [rankedSequence,lt_ciSup_iff (rankChoiceMin_bdd a ha h0 j)]
  constructor
  · rintro ⟨s,hs⟩
    have hsub : s.val⊆rankAbove a ha t ht := by
      intro i hi
      exact (rankAbove_mem a ha t ht i).mpr (hs.trans_le (Finset.inf'_le a hi))
    have hc:=card_le_card hsub
    rw [s.prop] at hc
    omega
  · intro h
    obtain ⟨s,hs,hc⟩:=exists_subset_card_eq (show j+1≤(rankAbove a ha t ht).card by omega)
    refine ⟨⟨s,hc⟩,?_⟩
    unfold rankChoiceMin
    obtain ⟨i,hi,he⟩ := Finset.exists_mem_eq_inf' (rankChoices_nonempty (⟨s,hc⟩ : RankChoices j)) a
    rw [he]
    exact (rankAbove_mem a ha t ht i).mp (hs hi)

/-- Math Workspace anchor: h-6db324e117a58d4c -/
theorem rankedSequence_antitone (a : ℕ→ℝ) (ha : Summable a) (h0 : ∀ i,0≤a i) :
    Antitone (rankedSequence a) := by
  intro j k hjk
  by_contra! h
  let t:ℝ := (rankedSequence a j+rankedSequence a k)/2
  have ht : 0<t := by dsimp [t]; linarith [rankedSequence_nonneg a ha h0 j]
  have hk : t<rankedSequence a k := by dsimp [t]; linarith
  have hh := (rankedSequence_threshold a ha h0 t ht k).mp hk
  have hj := (rankedSequence_threshold a ha h0 t ht j).mpr (hjk.trans_lt hh)
  dsimp [t] at hj
  linarith

/-- Math Workspace anchor: h-6db324e117a58d4c -/
theorem rankedSequence_zero (j : ℕ) : rankedSequence (fun _=>0) j=0 := by
  unfold rankedSequence rankChoiceMin
  simp

/-- The actual positive threshold mismatch is the indicator of the interval
between the two entries. Lebesgue layer cake thus gives their absolute
difference, with all endpoints handled exactly. Math Workspace anchor: h-6db324e117a58d4c -/
def rankBand (x y t : ℝ) : ℝ≥0∞ :=
  if (t<x ↔ t<y) then 0 else 1

/-- Math Workspace anchor: h-6db324e117a58d4c -/
theorem rankBand_eq_indicator (x y : ℝ) :
    rankBand x y=(Set.Ico (min x y) (max x y)).indicator (fun _=>(1:ℝ≥0∞)) := by
  funext t
  by_cases hx : t<x <;> by_cases hy : t<y <;>
    simp [rankBand,hx,hy,Set.indicator,Set.mem_Ico]

/-- Math Workspace anchor: h-6db324e117a58d4c -/
theorem rankBand_measurable (x y : ℝ) : Measurable (rankBand x y) := by
  rw [rankBand_eq_indicator]
  exact measurable_const.indicator measurableSet_Ico

/-- Math Workspace anchor: h-6db324e117a58d4c -/
theorem rankBand_integral (x y : ℝ) :
    ∫⁻ t,rankBand x y t=ENNReal.ofReal |x-y| := by
  rw [rankBand_eq_indicator,lintegral_indicator_const measurableSet_Ico,Real.volume_Ico]
  simp [max_sub_min_eq_abs]
  exact abs_sub_comm _ _

/-- Exact threshold mismatch count for arbitrary two finite actual
exceedance sets, regardless of order. Math Workspace anchor: h-6db324e117a58d4c -/
theorem rankBand_count (a b : ℕ→ℝ) (t : ℝ) (A B : Finset ℕ)
    (hA : ∀ i,i∈A ↔ t<a i) (hB : ∀ i,i∈B ↔ t<b i) :
    ∑' i,rankBand (a i) (b i) t=(((A\B) ∪ (B\A)).card:ℝ≥0∞) := by
  let C := (A\B) ∪ (B\A)
  have hC : ∀ i,rankBand (a i) (b i) t = if i∈C then 1 else 0 := by
    intro i
    by_cases ha : i∈A <;> by_cases hb : i∈B <;>
      simp [rankBand,C,mem_union,←hA i,←hB i,ha,hb]
  rw [tsum_eq_sum (s:=C) (fun i hi=>by rw [hC,if_neg hi])]
  simp_rw [hC]
  rw [Finset.sum_congr rfl (fun i hi=>if_pos hi),sum_const,nsmul_eq_mul,mul_one]

/-- Math Workspace anchor: h-6db324e117a58d4c -/
theorem rankBand_ranked_count (a b : ℕ→ℝ) (ha : Summable a) (hb : Summable b)
    (ha0 : ∀ i,0≤a i) (hb0 : ∀ i,0≤b i) (t : ℝ) (ht : 0<t) :
    ∑' j,rankBand (rankedSequence a j) (rankedSequence b j) t=
      ((max (rankAbove a ha t ht).card (rankAbove b hb t ht).card-
        min (rankAbove a ha t ht).card (rankAbove b hb t ht).card:ℕ):ℝ≥0∞) := by
  let A := (rankAbove a ha t ht).card
  let B := (rankAbove b hb t ht).card
  rw [rankBand_count (rankedSequence a) (rankedSequence b) t (range A) (range B)
    (fun i=>mem_range.trans (rankedSequence_threshold a ha ha0 t ht i).symm)
    (fun i=>mem_range.trans (rankedSequence_threshold b hb hb0 t ht i).symm)]
  change (((range A\range B) ∪ (range B\range A)).card:ℝ≥0∞)=_
  by_cases h : A≤B
  · have hs : range A⊆range B:=range_mono h
    rw [sdiff_eq_empty_iff_subset.mpr hs,empty_union,card_sdiff_of_subset hs,card_range,card_range,
      max_eq_right h,min_eq_left h]
  · have h':B≤A := by omega
    have hs : range B⊆range A:=range_mono h'
    rw [sdiff_eq_empty_iff_subset.mpr hs,union_empty,card_sdiff_of_subset hs,card_range,card_range,
      max_eq_left h',min_eq_right h']

/-- The two ranked threshold sets are nested, so their mismatch is at
most the mismatch of the original label sets. Math Workspace anchor: h-6db324e117a58d4c -/
theorem rankBand_threshold_contraction (a b : ℕ→ℝ) (ha : Summable a) (hb : Summable b)
    (ha0 : ∀ i,0≤a i) (hb0 : ∀ i,0≤b i) (t : ℝ) (ht : 0<t) :
    ∑' j,rankBand (rankedSequence a j) (rankedSequence b j) t≤
      ∑' j,rankBand (a j) (b j) t := by
  let A:=rankAbove a ha t ht
  let B:=rankAbove b hb t ht
  rw [rankBand_ranked_count a b ha hb ha0 hb0 t ht,
    rankBand_count a b t A B (rankAbove_mem a ha t ht) (rankAbove_mem b hb t ht)]
  change ((max A.card B.card-min A.card B.card:ℕ):ℝ≥0∞)≤_
  by_cases h : A.card≤B.card
  · rw [max_eq_right h,min_eq_left h]
    have hh : B.card-A.card≤((A\B) ∪ (B\A)).card :=
      (le_card_sdiff A B).trans (card_le_card subset_union_right)
    exact_mod_cast hh
  · have h' : B.card≤A.card := by omega
    rw [max_eq_left h',min_eq_right h']
    have hh : A.card-B.card≤((A\B) ∪ (B\A)).card :=
      (le_card_sdiff B A).trans (card_le_card subset_union_left)
    exact_mod_cast hh

/-- Tonelli for the genuine infinite sequence of threshold mismatch bands. Math Workspace anchor: h-6db324e117a58d4c -/
theorem rankBand_tsum_integral (a b : ℕ→ℝ) :
    ∫⁻ t,∑' j,rankBand (a j) (b j) t=∑' j,ENNReal.ofReal |a j-b j| := by
  rw [lintegral_tsum (fun j=>(rankBand_measurable (a j) (b j)).aemeasurable)]
  simp_rw [rankBand_integral]

/-- Math Workspace anchor: h-6db324e117a58d4c -/
theorem rankedSequence_ennreal_contraction (a b : ℕ→ℝ) (ha : Summable a) (hb : Summable b)
    (ha0 : ∀ i,0≤a i) (hb0 : ∀ i,0≤b i) :
    ∑' j,ENNReal.ofReal |rankedSequence a j-rankedSequence b j|≤
      ∑' j,ENNReal.ofReal |a j-b j| := by
  rw [←rankBand_tsum_integral (rankedSequence a) (rankedSequence b),←rankBand_tsum_integral a b]
  apply lintegral_mono_ae
  filter_upwards [volume.ae_ne (0:ℝ)] with t ht
  by_cases h : 0<t
  · exact rankBand_threshold_contraction a b ha hb ha0 hb0 t h
  · have hn:t<0 := lt_of_le_of_ne (le_of_not_gt h) ht
    have h₁ : ∀ i,rankBand (rankedSequence a i) (rankedSequence b i) t=0 := by
      intro i
      simp [rankBand,hn.trans_le (rankedSequence_nonneg a ha ha0 i),hn.trans_le (rankedSequence_nonneg b hb hb0 i)]
    have h₂ : ∀ i,rankBand (a i) (b i) t=0 := by
      intro i
      simp [rankBand,hn.trans_le (ha0 i),hn.trans_le (hb0 i)]
    simp [h₁,h₂]

/-- True infinite ell-one contraction in the real series sense, including
summability of the output error series rather than substituting a finite
truncation. Math Workspace anchor: h-6db324e117a58d4c -/
theorem rankedSequence_contraction (a b : ℕ→ℝ) (ha : Summable a) (hb : Summable b)
    (ha0 : ∀ i,0≤a i) (hb0 : ∀ i,0≤b i) :
    Summable (fun j=>|rankedSequence a j-rankedSequence b j|) ∧
      (∑' j,|rankedSequence a j-rankedSequence b j|)≤∑' j,|a j-b j| := by
  have hsab : Summable (fun i=>|a i-b i|) :=
    Summable.of_nonneg_of_le (fun _=>abs_nonneg _) (fun i=>
      (abs_sub _ _).trans (by rw [abs_of_nonneg (ha0 i),abs_of_nonneg (hb0 i)])) (ha.add hb)
  have h := rankedSequence_ennreal_contraction a b ha hb ha0 hb0
  have ht : (∑' j,ENNReal.ofReal |rankedSequence a j-rankedSequence b j|)≠⊤ :=
    ne_top_of_le_ne_top hsab.tsum_ofReal_ne_top h
  have hs : Summable (fun j=>|rankedSequence a j-rankedSequence b j|) := by
    simpa [ENNReal.toReal_ofReal (abs_nonneg _)] using ENNReal.summable_toReal ht
  rw [←ENNReal.ofReal_tsum_of_nonneg (fun _=>abs_nonneg _) hs,
    ←ENNReal.ofReal_tsum_of_nonneg (fun _=>abs_nonneg _) hsab,
    ENNReal.ofReal_le_ofReal_iff (tsum_nonneg (fun _=>abs_nonneg _))] at h
  exact ⟨hs,h⟩

/-- Math Workspace anchor: h-6db324e117a58d4c -/
theorem rankedSequence_summable (a : ℕ→ℝ) (ha : Summable a) (h0 : ∀ i,0≤a i) :
    Summable (rankedSequence a) := by
  have h := (rankedSequence_contraction a (fun _=>0) ha summable_zero h0 (fun _=>le_rfl)).1
  have he : ∀ j, |rankedSequence a j-rankedSequence (fun _=>0) j|=rankedSequence a j := by
    intro j
    rw [rankedSequence_zero,sub_zero,abs_of_nonneg (rankedSequence_nonneg a ha h0 j)]
  simpa only [he] using h

/-- Math Workspace anchor: h-6db324e117a58d4c -/
theorem rankedSequence_above_eq (a : ℕ→ℝ) (ha : Summable a) (h0 : ∀ i,0≤a i)
    (t : ℝ) (ht : 0<t) :
    rankAbove (rankedSequence a) (rankedSequence_summable a ha h0) t ht=
      range (rankAbove a ha t ht).card := by
  ext j
  rw [rankAbove_mem,mem_range,rankedSequence_threshold a ha h0 t ht]

/-- Exact exceedance count for t>0. The zero extension at nonpositive
thresholds is only for the integral over the positive half-line. Math Workspace anchor: h-6db324e117a58d4c -/
def genuineRankCount (a : ℕ→ℝ) (ha : Summable a) (t : ℝ) : ℕ :=
  if ht : 0<t then (rankAbove a ha t ht).card else 0

/-- Math Workspace anchor: h-6db324e117a58d4c -/
theorem rankedSequence_layer_cake (a b : ℕ→ℝ) (ha : Summable a) (hb : Summable b)
    (ha0 : ∀ i,0≤a i) (hb0 : ∀ i,0≤b i) :
    ∑' j,ENNReal.ofReal |rankedSequence a j-rankedSequence b j|=
      ∫⁻ t,ENNReal.ofReal |(genuineRankCount a ha t:ℝ)-genuineRankCount b hb t| := by
  rw [←rankBand_tsum_integral (rankedSequence a) (rankedSequence b)]
  apply lintegral_congr_ae
  filter_upwards [volume.ae_ne (0:ℝ)] with t ht
  by_cases h : 0<t
  · rw [rankBand_ranked_count a b ha hb ha0 hb0 t h,genuineRankCount,genuineRankCount,dif_pos h,dif_pos h]
    let A := (rankAbove a ha t h).card
    let B := (rankAbove b hb t h).card
    change ((max A B-min A B:ℕ):ℝ≥0∞)=ENNReal.ofReal |(A:ℝ)-(B:ℝ)|
    by_cases hab : A≤B
    · rw [max_eq_right hab,min_eq_left hab,abs_of_nonpos (by exact sub_nonpos.mpr (by exact_mod_cast hab)),
        neg_sub,←Nat.cast_sub hab,ENNReal.ofReal_natCast]
    · have hba:B≤A := by omega
      rw [max_eq_left hba,min_eq_right hba,abs_of_nonneg (by exact sub_nonneg.mpr (by exact_mod_cast hba)),
        ←Nat.cast_sub hba,ENNReal.ofReal_natCast]
  · have hn : t<0 := lt_of_le_of_ne (le_of_not_gt h) ht
    have h₁ : ∀ j,rankBand (rankedSequence a j) (rankedSequence b j) t=0 := by
      intro j
      simp [rankBand,hn.trans_le (rankedSequence_nonneg a ha ha0 j),hn.trans_le (rankedSequence_nonneg b hb hb0 j)]
    simp [genuineRankCount,h,h₁]

/-- All positive-mass entries are really retained, with their exact total
mass, and the ranked sequence is an infinite descending rearrangement. Math Workspace anchor: h-6db324e117a58d4c -/
theorem rankedSequence_mass (a : ℕ→ℝ) (ha : Summable a) (h0 : ∀ i,0≤a i) :
    (∑' j,rankedSequence a j)=∑' j,a j := by
  have hs := rankedSequence_summable a ha h0
  have h : (∑' j,ENNReal.ofReal (rankedSequence a j))=∑' j,ENNReal.ofReal (a j) := by
    have hA : (∑' j,ENNReal.ofReal (rankedSequence a j))=
        ∑' j,ENNReal.ofReal |rankedSequence a j-(0:ℝ)| := by
      simp only [sub_zero]; congr 1; funext j; rw [abs_of_nonneg (rankedSequence_nonneg a ha h0 j)]
    have hB : (∑' j,ENNReal.ofReal (a j))=∑' j,ENNReal.ofReal |a j-(0:ℝ)| := by
      simp only [sub_zero]; congr 1; funext j; rw [abs_of_nonneg (h0 j)]
    rw [hA,hB,←rankBand_tsum_integral (rankedSequence a) (fun _=>0),←rankBand_tsum_integral a (fun _=>0)]
    apply lintegral_congr_ae
    filter_upwards [volume.ae_ne (0:ℝ)] with t ht
    by_cases hpos : 0<t
    · let A:=rankAbove a ha t hpos
      rw [rankBand_count (rankedSequence a) (fun _=>0) t (range A.card) ∅
        (fun i=>mem_range.trans (rankedSequence_threshold a ha h0 t hpos i).symm)
        (fun i=>by simp [hpos.not_gt]),
        rankBand_count a (fun _=>0) t A ∅ (rankAbove_mem a ha t hpos)
        (fun i=>by simp [hpos.not_gt])]
      simp
    · have hn : t<0 := lt_of_le_of_ne (le_of_not_gt hpos) ht
      have h₁ : ∀ i,rankBand (rankedSequence a i) 0 t=0 := by
        intro i
        simp [rankBand,hn,hn.trans_le (rankedSequence_nonneg a ha h0 i)]
      have h₂ : ∀ i,rankBand (a i) 0 t=0 := by intro i; simp [rankBand,hn,hn.trans_le (h0 i)]
      simp [h₁,h₂]
  rw [←ENNReal.ofReal_tsum_of_nonneg (rankedSequence_nonneg a ha h0) hs,
    ←ENNReal.ofReal_tsum_of_nonneg h0 ha] at h
  have he := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_ofReal (tsum_nonneg (rankedSequence_nonneg a ha h0)),
    ENNReal.toReal_ofReal (tsum_nonneg h0)] at he
  exact he

/-- Math Workspace anchor: h-6db324e117a58d4c -/
theorem rankedSequence_padding (a : ℕ→ℝ) (ha : Summable a) (h0 : ∀ i,0≤a i)
    (n : ℕ) (hfin : ∀ i≥n,a i=0) (j : ℕ) (hj : n≤j) :
    rankedSequence a j=0 := by
  by_contra! h
  have hp : 0<rankedSequence a j := lt_of_le_of_ne (rankedSequence_nonneg a ha h0 j) (Ne.symm h)
  let t:=rankedSequence a j/2
  have ht : 0<t := by dsimp [t]; positivity
  have hc := (rankedSequence_threshold a ha h0 t ht j).mp (by dsimp [t]; linarith)
  have hs : rankAbove a ha t ht⊆range n := by
    intro i hi
    rw [mem_range]
    by_contra! hn
    have hh := (rankAbove_mem a ha t ht i).mp hi
    rw [hfin i hn] at hh
    linarith
  have hle:=card_le_card hs
  rw [card_range] at hle
  omega

/-- Math Workspace anchor: h-6db324e117a58d4c -/
theorem rankChoiceMin_eq_iInf (a : ℕ→ℝ) (j : ℕ) (s : RankChoices j) :
    rankChoiceMin a j s=⨅ i : ↥s.val,a i.val := by
  letI : Nonempty ↥s.val := by
    obtain ⟨i,hi⟩:=rankChoices_nonempty s
    exact ⟨⟨i,hi⟩⟩
  rw [rankChoiceMin,←Finset.inf'_univ_eq_ciInf]
  apply le_antisymm
  · apply Finset.le_inf'
    intro i _
    exact Finset.inf'_le a i.prop
  · apply Finset.le_inf'
    intro i hi
    exact Finset.inf'_le (fun i : ↥s.val=>a i.val) (mem_univ (⟨i,hi⟩ : ↥s.val))

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (U : ℕ→Ω→ℝ)

/-- Math Workspace anchor: h-6db324e117a58d4c -/
theorem rankedSequence_measurable (A : ℕ→Ω→ℝ) (hA : ∀ i,Measurable (A i)) (j : ℕ) :
    Measurable (fun ω=>rankedSequence (fun i=>A i ω) j) := by
  unfold rankedSequence
  apply Measurable.iSup
  intro s
  simp_rw [rankChoiceMin_eq_iInf]
  exact Measurable.iInf (fun i=>hA i.val)

omit [MeasurableSpace Ω] in
/-- Math Workspace anchor: h-6db324e117a58d4c -/
theorem roundBlock_summable (n : ℕ) (hn : 0<n) (ω : Ω)
    (hu : ∀ i,U i ω∈Set.Icc (0:ℝ) 1) :
    Summable (fun j=>roundBlock U n j ω) := by
  apply summable_of_sum_range_le (fun j=>(roundBlock_unit_bound U n j hn ω hu).1) (c:=1)
  intro k
  rw [roundBlock_partial_sum U n k hn ω hu]
  exact sub_le_self _ (by positivity)

omit [MeasurableSpace Ω] in
/-- Math Workspace anchor: h-6db324e117a58d4c -/
theorem roundRemaining_zero_after (n j : ℕ) (ω : Ω)
    (hu : ∀ i,U i ω∈Set.Ioo (0:ℝ) 1) (hj : n≤j) :
    roundRemaining U n j ω=0 := by
  have hp : ∀ k,roundRemaining U n k ω=0 ∨ roundRemaining U n k ω+k≤n := by
    intro k
    induction k with
    | zero => exact Or.inr (by simp [roundRemaining_zero])
    | succ k ih =>
      rcases ih with h | h
      · exact Or.inl (roundLength_stop U n k ω h).2
      by_cases hzero : roundRemaining U n k ω=0
      · exact Or.inl (roundLength_stop U n k ω hzero).2
      have hpos : 0<roundLength U n k ω := by
        unfold roundLength
        apply Nat.ceil_pos.mpr
        exact mul_pos (by exact_mod_cast Nat.pos_of_ne_zero hzero) (hu k).1
      have hle:=roundLength_le U n k ω (hu k).2.le
      rw [roundRemaining_succ]
      exact Or.inr (by omega)
  rcases hp j with h | h
  · exact h
  · omega

omit [MeasurableSpace Ω] in
/-- Math Workspace anchor: h-6db324e117a58d4c -/
theorem roundRanked_padding (n j : ℕ) (hn : 0<n) (ω : Ω)
    (hu : ∀ i,U i ω∈Set.Ioo (0:ℝ) 1) (hj : n≤j) :
    rankedSequence (fun i=>roundBlock U n i ω) j=0 := by
  have hU : ∀ i,U i ω∈Set.Icc (0:ℝ) 1 := fun i=>⟨(hu i).1.le,(hu i).2.le⟩
  apply rankedSequence_padding _ (roundBlock_summable U n hn ω hU)
    (fun i=>(roundBlock_unit_bound U n i hn ω hU).1) n _ j hj
  intro i hi
  have h:=roundRemaining_zero_after U n i ω hu hi
  simp [roundBlock,(roundLength_stop U n i ω h).1]

/-- Genuine sorted distance of the actual rounded and continuous sticks. Math Workspace anchor: h-6db324e117a58d4c -/
def roundRankedDistance (n : ℕ) (ω : Ω) : ℝ :=
  ∑' j,|rankedSequence (fun i=>roundBlock U n i ω) j-
        rankedSequence (fun i=>stickBlock U i ω) j|

omit [MeasurableSpace Ω] in
/-- Math Workspace anchor: h-6db324e117a58d4c -/
theorem roundRankedDistance_bound (n : ℕ) (hn : 0<n) (ω : Ω)
    (hu : ∀ i,U i ω∈Set.Icc (0:ℝ) 1) :
    Summable (fun j=>|rankedSequence (fun i=>roundBlock U n i ω) j-
      rankedSequence (fun i=>stickBlock U i ω) j|) ∧
      0≤roundRankedDistance U n ω ∧ roundRankedDistance U n ω≤roundDistance U n ω := by
  have h := rankedSequence_contraction (fun i=>roundBlock U n i ω) (fun i=>stickBlock U i ω)
    (roundBlock_summable U n hn ω hu) (stickBlock_sum_bounds U ω hu).1
    (fun i=>(roundBlock_unit_bound U n i hn ω hu).1)
    (fun i=>(stickBlock_bounds U i ω hu).1)
  exact ⟨h.1,tsum_nonneg (fun _=>abs_nonneg _),h.2⟩

/-- Math Workspace anchor: h-6db324e117a58d4c -/
theorem roundRankedDistance_integrable [IsProbabilityMeasure μ] (hU : ∀ i,Measurable (U i))
    (hLaw : ∀ i,μ.map (U i)=stickUnitUniform) (n : ℕ) (hn : 0<n) :
    Integrable (roundRankedDistance U n) μ := by
  have hM (j : ℕ) : Measurable (fun ω=>|rankedSequence (fun i=>roundBlock U n i ω) j-
      rankedSequence (fun i=>stickBlock U i ω) j|) :=
    continuous_abs.measurable.comp ((rankedSequence_measurable _ (roundBlock_measurable U hU n) j).sub
      (rankedSequence_measurable _ (stick_measurable U hU) j))
  have hlim : ∀ᵐ ω ∂μ, Tendsto
      (fun k=>∑ j∈range k,|rankedSequence (fun i=>roundBlock U n i ω) j-
        rankedSequence (fun i=>stickBlock U i ω) j|) atTop (𝓝 (roundRankedDistance U n ω)) := by
    filter_upwards [stick_ae_unit U hU hLaw] with ω hu
    exact (roundRankedDistance_bound U n hn ω hu).1.hasSum.tendsto_sum_nat
  have hm : AEStronglyMeasurable (roundRankedDistance U n) μ := by
    apply aestronglyMeasurable_of_tendsto_ae atTop _ hlim
    intro k
    exact (Finset.measurable_fun_sum _ (fun j _=>hM j)).aestronglyMeasurable
  apply (integrable_const (2:ℝ)).mono' hm
  filter_upwards [stick_ae_unit U hU hLaw] with ω hu
  have h := (roundRankedDistance_bound U n hn ω hu).2
  rw [Real.norm_of_nonneg h.1]
  exact h.2.trans (roundDistance_summable U n hn ω hu).2.2

/-- Independent full true sequence expectation after descending sorting. Math Workspace anchor: h-6db324e117a58d4c -/
theorem roundRankedDistance_mean_bound [IsProbabilityMeasure μ] (hU : ∀ i,Measurable (U i))
    (hLaw : ∀ i,μ.map (U i)=stickUnitUniform) (hInd : iIndepFun U μ)
    (n k : ℕ) (hn : 0<n) :
    ∫ ω,roundRankedDistance U n ω ∂μ≤2*(k:ℝ)/n+2*(1/2:ℝ)^k := by
  refine (integral_mono_ae (roundRankedDistance_integrable U hU hLaw n hn)
    (roundDistance_integrable U hU hLaw n hn) ?_).trans
      (roundDistance_mean_bound U hU hLaw hInd n k hn)
  filter_upwards [stick_ae_unit U hU hLaw] with ω hu
  exact (roundRankedDistance_bound U n hn ω hu).2.2

/-- Math Workspace anchor: h-6db324e117a58d4c -/
theorem roundRankedDistance_ae_limit [IsProbabilityMeasure μ] (hU : ∀ i,Measurable (U i))
    (hLaw : ∀ i,μ.map (U i)=stickUnitUniform) (hInd : iIndepFun U μ) :
    ∀ᵐ ω ∂μ,Tendsto (fun n=>roundRankedDistance U n ω) atTop (𝓝 0) := by
  filter_upwards [stick_ae_unit U hU hLaw,roundDistance_ae_limit U hU hLaw hInd] with ω hu h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h ?_ ?_
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    exact (roundRankedDistance_bound U n hn ω hu).2.1
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    exact (roundRankedDistance_bound U n hn ω hu).2.2

omit [MeasurableSpace Ω] in
/-- Exercise22.3: Lean j+1 is the original one-based block index. Math Workspace anchor: h-6db324e117a58d4c -/
theorem roundRanked_exercise_pointwise (n j : ℕ) (hn : 0<n) (ω : Ω)
    (hu : ∀ i,U i ω∈Set.Icc (0:ℝ) 1) :
    |roundBlock U n j ω-stickBlock U j ω|≤((j:ℝ)+1)/n :=
  roundBlock_deterministic_error U n j hn ω hu

/-- Math Workspace anchor: h-6db324e117a58d4c -/
theorem roundRanked_exercise_numeric [IsProbabilityMeasure μ] (hU : ∀ i,Measurable (U i))
    (hLaw : ∀ i,μ.map (U i)=stickUnitUniform) (hInd : iIndepFun U μ) :
    ∫ ω,roundRankedDistance U 1024 ω ∂μ≤22/1024 := by
  have h := roundRankedDistance_mean_bound U hU hLaw hInd 1024 10 (by decide)
  norm_num at h ⊢
  exact h

end
end MathLibrary.AnalyticCombinatorics
