import MathLibrary.GeometricMeasureTheory.HausdorffCore.HausdorffScaleComparison
import MathLibrary.GeometricMeasureTheory.RealIntervals.RealIntervalContent

namespace MathLibrary.GeometricMeasureTheory

open Set Metric MeasureTheory Filter
open scoped ENNReal NNReal Topology

local notation "content" => OuterMeasure.mkMetric'.pre

private theorem interval_content_le_ceil_mul_rpow {L δ s : ℝ} (hL : 0 < L) (hδ : 0 < δ)
    (hs : 0 ≤ s) :
    content (fun U : Set ℝ => ediam U ^ s) (ENNReal.ofReal δ) (Icc 0 L) ≤
      (⌈L/δ⌉₊ : ℝ≥0∞) * (ENNReal.ofReal δ) ^ s := by
  let m := ⌈L/δ⌉₊
  have hm : 0 < m := Nat.one_le_ceil_iff.mpr (div_pos hL hδ)
  have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  let w := L / (m : ℝ)
  have hw : 0 < w := div_pos hL hmR
  have hTotal : (m : ℝ) * w = L := by
    dsimp [w]
    field_simp
  let cells (k : ℕ) := Icc ((k : ℝ) * w) ((k+1 : ℕ) * w)
  have hCover : Icc 0 L ⊆ ⋃ k ∈ Finset.range m, cells k := by
    intro x hx
    have hRatio : 0 ≤ x/w := div_nonneg hx.1 hw.le
    have hxEq : x/w ≤ (m : ℝ) := (div_le_iff₀ hw).2 (hTotal ▸ hx.2)
    let k := ⌊x/w⌋₊
    have hk : (k : ℝ) ≤ x/w := Nat.floor_le hRatio
    have hkUp : x/w < (k : ℝ)+1 := Nat.lt_floor_add_one _
    have hK : k ≤ m := Nat.cast_le.mp (hk.trans hxEq)
    rcases lt_or_eq_of_le hK with hlt | heq
    · refine mem_iUnion.2 ⟨k,mem_iUnion.2 ⟨Finset.mem_range.2 hlt,?_,?_⟩⟩
      · exact (le_div_iff₀ hw).1 hk
      · exact (div_le_iff₀ hw).1 (by simpa only [Nat.cast_add,Nat.cast_one] using hkUp.le)
    · have hxL : x = L := by
        rw [heq] at hk
        exact le_antisymm hx.2 (hTotal ▸ (le_div_iff₀ hw).1 hk)
      let n := m-1
      have hn : n+1=m := Nat.sub_add_cancel hm
      have hnlt : n<m := by omega
      refine mem_iUnion.2 ⟨n,mem_iUnion.2 ⟨Finset.mem_range.2 hnlt,?_,?_⟩⟩
      · rw [hxL,← hTotal]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hnlt.le) hw.le
      · rw [hn,hTotal,hxL]
  have hWidth : w ≤ δ := by
    apply (div_le_iff₀ hmR).2
    simpa only [mul_comm] using (div_le_iff₀ hδ).1 (Nat.le_ceil (L/δ))
  have hCell (k : ℕ) : ediam (cells k) ≤ ENNReal.ofReal δ := by
    rw [show cells k = Icc ((k : ℝ)*w) ((k+1 : ℕ)*w) from rfl, Real.ediam_Icc]
    apply ENNReal.ofReal_le_ofReal
    convert hWidth using 1
    simp only [Nat.cast_add,Nat.cast_one]
    ring
  calc
    content (fun U : Set ℝ => ediam U ^ s) (ENNReal.ofReal δ) (Icc 0 L) ≤
        ∑ k ∈ Finset.range m, content (fun U : Set ℝ => ediam U ^ s) (ENNReal.ofReal δ) (cells k) :=
      (measure_mono hCover).trans (measure_biUnion_finset_le (Finset.range m) cells)
    _ ≤ ∑ _k ∈ Finset.range m, (ENNReal.ofReal δ) ^ s :=
      Finset.sum_le_sum fun k _ => (OuterMeasure.mkMetric'.pre_le (hCell k)).trans
        (ENNReal.rpow_le_rpow (hCell k) hs)
    _ = _ := by rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]

/-- The exact rescaled fixed-scale bounds from the interval exercise.

Math Workspace anchor: h-fc29913d90ffe4e4
-/
theorem interval_rescaled_hausdorff_content_bounds {L δ s : ℝ} (hL : 0 < L)
    (hδ : 0 < δ) (hs : 0 < s) (hsOne : s < 1) :
    let cost := (ENNReal.ofReal δ) ^ (1-s) *
      content (fun U : Set ℝ => ediam U ^ s) (ENNReal.ofReal δ) (Icc 0 L)
    ENNReal.ofReal L ≤ cost ∧ cost ≤ ENNReal.ofReal (L+δ) := by
  dsimp only
  constructor
  · let r : ℝ≥0 := ⟨δ, hδ.le⟩
    have hr : 0 < r := hδ
    have hCoe : (r : ℝ≥0∞) = ENNReal.ofReal δ := ENNReal.ofReal_coe_nnreal.symm
    have hCompare := hausdorff_content_rpow_comparison hs.le hsOne hr (Icc 0 L)
    rw [hCoe] at hCompare
    have hLength := (real_interval_hausdorff_one_content_and_measure (I := Icc 0 L)
      (by infer_instance) (ENNReal.ofReal_pos.2 hδ)).1
    rw [Real.ediam_Icc,sub_zero] at hLength
    rw [← hLength]
    exact hCompare
  · let cost := ENNReal.ofReal δ
    have hPower : cost ^ (1-s) * cost ^ s = cost := by
      rw [← ENNReal.rpow_add_of_nonneg (1-s) s (sub_nonneg.mpr hsOne.le) hs.le]
      convert ENNReal.rpow_one cost using 2
      ring
    have hCeil : (⌈L/δ⌉₊ : ℝ) * δ ≤ L+δ := by
      have hb := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one (div_nonneg hL.le hδ.le)) hδ
      rw [add_mul, div_mul_cancel₀ L hδ.ne', one_mul] at hb
      exact hb.le
    calc
      cost ^ (1-s) * content (fun U : Set ℝ => ediam U ^ s) cost (Icc 0 L) ≤
          cost ^ (1-s) * ((⌈L/δ⌉₊ : ℝ≥0∞) * cost ^ s) :=
        mul_le_mul_right (interval_content_le_ceil_mul_rpow hL hδ hs.le) _
      _ = (⌈L/δ⌉₊ : ℝ≥0∞) * cost := by
        rw [← mul_assoc, mul_comm (cost ^ (1-s)), mul_assoc, hPower]
      _ ≤ ENNReal.ofReal (L+δ) := by
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        exact ENNReal.ofReal_le_ofReal hCeil

/-- The positive-scale limit of the true rescaled outer content.

Math Workspace anchor: h-fc29913d90ffe4e4
-/
theorem tendsto_interval_rescaled_hausdorff_content {L s : ℝ} (hL : 0 < L)
    (hs : 0 < s) (hsOne : s < 1) :
    Tendsto (fun δ : ℝ => (ENNReal.ofReal δ) ^ (1-s) *
      content (fun U : Set ℝ => ediam U ^ s) (ENNReal.ofReal δ) (Icc 0 L))
      (𝓝[>] 0) (𝓝 (ENNReal.ofReal L)) := by
  have hUpper : Tendsto (fun δ : ℝ => ENNReal.ofReal (L+δ)) (𝓝[>] 0)
      (𝓝 (ENNReal.ofReal L)) := by
    have hContinuous : Continuous (fun δ : ℝ => ENNReal.ofReal (L+δ)) :=
      ENNReal.continuous_ofReal.comp (continuous_const.add continuous_id)
    have h := (hContinuous.continuousAt : ContinuousAt (fun δ : ℝ => ENNReal.ofReal (L+δ)) 0)
    have hWithin : Tendsto (fun δ : ℝ => ENNReal.ofReal (L+δ)) (𝓝[>] 0)
        (𝓝 (ENNReal.ofReal (L+0))) := h.continuousWithinAt
    simpa only [add_zero] using hWithin
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hUpper ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with δ hδ
    exact (interval_rescaled_hausdorff_content_bounds hL hδ hs hsOne).1
  · filter_upwards [self_mem_nhdsWithin] with δ hδ
    exact (interval_rescaled_hausdorff_content_bounds hL hδ hs hsOne).2

end MathLibrary.GeometricMeasureTheory
