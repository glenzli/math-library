import Mathlib.MeasureTheory.Measure.Hausdorff

namespace MathLibrary.GeometricMeasureTheory

open Set Metric MeasureTheory
open scoped ENNReal NNReal

local notation "HOne" => OuterMeasure.mkMetric'.pre (fun U : Set ℝ => ediam U ^ (1 : ℝ))

private theorem exists_cell_containing {z : ℕ → ℝ} {x : ℝ} (n : ℕ) (hn : 0 < n)
    (hx : x ∈ Icc (z 0) (z n)) :
    ∃ k < n, x ∈ Icc (z k) (z (k + 1)) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h0 : n = 0
    · subst n
      exact ⟨0, by omega, hx⟩
    · by_cases h : x ≤ z n
      · obtain ⟨k, hk, hCell⟩ := ih (Nat.pos_of_ne_zero h0) ⟨hx.1, h⟩
        exact ⟨k, hk.trans (Nat.lt_succ_self _), hCell⟩
      · exact ⟨n, Nat.lt_succ_self _, le_of_lt (lt_of_not_ge h), hx.2⟩

private theorem real_Icc_content_one_le {a b : ℝ} {δ : ℝ≥0∞}
    (hδ : 0 < δ) : HOne δ (Icc a b) ≤ ENNReal.ofReal (b - a) := by
  rcases eq_or_ne δ ∞ with rfl | hδFinite
  · simpa only [Real.ediam_Icc, ENNReal.rpow_one] using
      (OuterMeasure.mkMetric'.pre_le (m := fun U : Set ℝ => ediam U ^ (1 : ℝ))
        (r := ∞) (s := Icc a b) le_top)
  lift δ to ℝ≥0 using hδFinite with r
  have hr : 0 < (r : ℝ) := by exact_mod_cast hδ
  obtain ⟨m, hm⟩ := exists_nat_ge ((b - a) / (r : ℝ))
  let n := m + 1
  let w := (b - a) / (n : ℝ)
  have hn : 0 < n := by dsimp [n]; omega
  have hnReal : 0 < (n : ℝ) := by exact_mod_cast hn
  have hmn : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Nat.le_succ m)
  have hw : w ≤ r := by
    apply (div_le_iff₀ hnReal).2
    exact ((div_le_iff₀ hr).1 hm).trans (by
      simpa only [mul_comm] using mul_le_mul_of_nonneg_right hmn hr.le)
  have hTotal : (n : ℝ) * w = b - a := by
    dsimp only [w]
    field_simp
  let z (k : ℕ) := a + (k : ℝ) * w
  have hFirst : z 0 = a := by simp [z]
  have hLast : z n = b := by dsimp only [z]; linarith only [hTotal]
  have hWidth (k : ℕ) : z (k + 1) - z k = w := by
    simp only [z, Nat.cast_add, Nat.cast_one]
    ring
  let cell (k : ℕ) := Icc (z k) (z (k + 1))
  have hCover : Icc a b ⊆ ⋃ k ∈ Finset.range n, cell k := by
    intro x hx
    have hz : x ∈ Icc (z 0) (z n) := by simpa only [hFirst, hLast] using hx
    obtain ⟨k, hk, hCell⟩ := exists_cell_containing n hn hz
    exact mem_iUnion.2 ⟨k, mem_iUnion.2 ⟨Finset.mem_range.2 hk, hCell⟩⟩
  have hDiam (k : ℕ) : ediam (cell k) = ENNReal.ofReal w := by
    rw [show cell k = Icc (z k) (z (k + 1)) from rfl, Real.ediam_Icc, hWidth]
  calc
    HOne (r : ℝ≥0∞) (Icc a b) ≤ ∑ k ∈ Finset.range n, HOne (r : ℝ≥0∞) (cell k) :=
      (measure_mono hCover).trans (measure_biUnion_finset_le (Finset.range n) cell)
    _ ≤ ∑ _k ∈ Finset.range n, ENNReal.ofReal w := by
      refine Finset.sum_le_sum fun k _ => ?_
      have hCell : ediam (cell k) ≤ (r : ℝ≥0∞) := by
        rw [hDiam, ← ENNReal.ofReal_coe_nnreal]
        exact ENNReal.ofReal_le_ofReal hw
      simpa only [hDiam, ENNReal.rpow_one] using
        (OuterMeasure.mkMetric'.pre_le (m := fun U : Set ℝ => ediam U ^ (1 : ℝ)) hCell)
    _ = ENNReal.ofReal (b - a) := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast n,
        ← ENNReal.ofReal_mul (by positivity : 0 ≤ (n : ℝ)), hTotal]

private theorem volume_eq_ediam_of_ordConnected {I : Set ℝ} (hI : OrdConnected I) :
    volume I = ediam I := by
  by_cases hB : Bornology.IsBounded I
  · rcases I.eq_empty_or_nonempty with rfl | hNonempty
    · simp
    have hInner : Ioo (sInf I) (sSup I) ⊆ I := by
      intro x hx
      obtain ⟨a, ha, hax⟩ := exists_lt_of_csInf_lt hNonempty hx.1
      obtain ⟨b, hb, hxb⟩ := exists_lt_of_lt_csSup hNonempty hx.2
      exact hI.out ha hb ⟨hax.le, hxb.le⟩
    apply le_antisymm (Real.volume_le_diam I)
    rw [Real.ediam_eq hB, ← Real.volume_Ioo]
    exact measure_mono hInner
  · have hTop : ediam I = ∞ := Metric.ediam_of_unbounded hB
    rw [hTop]
    apply top_unique
    rw [← ENNReal.iSup_natCast]
    refine iSup_le fun n => ?_
    have hPair : ∃ x ∈ I, ∃ y ∈ I, (n : ℝ≥0∞) < edist x y := by
      by_contra! h
      have hLe : ediam I ≤ (n : ℝ≥0∞) := ediam_le_iff.2 h
      rw [hTop] at hLe
      exact (ENNReal.natCast_lt_top n).not_ge hLe
    obtain ⟨x, hx, y, hy, hxy⟩ := hPair
    have hCompare {u v : ℝ} (hu : u ∈ I) (hv : v ∈ I) (hOrder : u ≤ v)
        (hDist : (n : ℝ≥0∞) ≤ edist u v) : (n : ℝ≥0∞) ≤ volume I := by
      rw [edist_dist, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hOrder), neg_sub,
        ← Real.volume_Icc] at hDist
      exact hDist.trans (measure_mono (hI.out hu hv))
    rcases le_total x y with hxyOrder | hyxOrder
    · exact hCompare hx hy hxyOrder hxy.le
    · exact hCompare hy hx hyxOrder (by rw [edist_comm y x]; exact hxy.le)

/-- Every positive cutoff gives exactly the length of a real interval. Its
extended diameter is the length also for empty, singleton, and unbounded intervals.

Math Workspace anchor: h-ffa77df821c43b9f
-/
theorem real_interval_hausdorff_one_content_and_measure {I : Set ℝ} (hI : OrdConnected I)
    {δ : ℝ≥0∞} (hδ : 0 < δ) :
    HOne δ I = ediam I ∧ μH[1] I = ediam I := by
  have hVol := volume_eq_ediam_of_ordConnected hI
  refine ⟨le_antisymm ?_ ?_, ?_⟩
  · by_cases hB : Bornology.IsBounded I
    · rw [Real.ediam_eq hB]
      exact (measure_mono hB.subset_Icc_sInf_sSup).trans (real_Icc_content_one_le hδ)
    · rw [Metric.ediam_of_unbounded hB]
      exact le_top
  · have hPre : (volume : Measure ℝ).toOuterMeasure ≤ HOne δ := by
      refine OuterMeasure.mkMetric'.le_pre.2 fun U _ => ?_
      simpa only [Measure.coe_toOuterMeasure, ENNReal.rpow_one] using Real.volume_le_diam U
    rw [← hVol]
    exact hPre I
  · rw [hausdorffMeasure_real]
    exact hVol

end MathLibrary.GeometricMeasureTheory
