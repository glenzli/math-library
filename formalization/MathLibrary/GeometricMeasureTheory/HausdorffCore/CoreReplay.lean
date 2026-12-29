import MathLibrary.GeometricMeasureTheory.HausdorffCore.HausdorffScaleComparison
import MathLibrary.GeometricMeasureTheory.HausdorffCore.HausdorffZero

open Set Metric MeasureTheory MathLibrary.GeometricMeasureTheory
open scoped ENNReal NNReal

local notation "pre" => OuterMeasure.mkMetric'.pre

-- The actual fixed-cutoff formula compares only admissible covers.
example {X : Type*} [EMetricSpace X] (d : ℝ) (r : ℝ≥0∞) (E : Set X) :
    pre (fun U : Set X => ediam U ^ d) r E =
      ⨅ (t : ℕ → Set X) (_ : E ⊆ ⋃ n, t n) (_ : ∀ n, ediam (t n) ≤ r),
        ∑' n, ⨆ _ : (t n).Nonempty, ediam (t n) ^ d := by
  classical
  simp only [OuterMeasure.mkMetric'.pre, OuterMeasure.boundedBy_apply, MeasureTheory.extend]
  refine iInf_congr fun t => iInf_congr fun _ => ?_
  by_cases ht : ∀ n, ediam (t n) ≤ r
  · rw [iInf_eq_if, if_pos ht]
    congr 1 with n : 1
    simp only [iInf_eq_if, ht n, if_true]
  · rw [iInf_eq_if, if_neg ht]
    push Not at ht
    obtain ⟨n, hn⟩ := ht
    refine ENNReal.tsum_eq_top_of_eq_top ⟨n, ?_⟩
    rw [iSup_eq_if, if_pos, iInf_eq_if, if_neg]
    · exact hn.not_ge
    obtain ⟨x,hx,-⟩ := ediam_pos_iff.1 ((zero_le r).trans_lt hn)
    exact ⟨x,hx⟩

-- Restricting the standard supremum to positive finite real cutoffs gives the same value.
example {X : Type*} [EMetricSpace X] [MeasurableSpace X] [BorelSpace X] (d : ℝ) (E : Set X) :
    μH[d] E = ⨆ (r : ℝ≥0) (_ : 0 < r), pre (fun U : Set X => ediam U ^ d) r E := by
  simp only [Measure.hausdorffMeasure, ← OuterMeasure.coe_mkMetric, OuterMeasure.mkMetric,
    OuterMeasure.mkMetric', OuterMeasure.iSup_apply]
  apply le_antisymm
  · refine iSup₂_le fun r hPos => ?_
    rcases eq_or_ne r ∞ with rfl | hFinite
    · exact (OuterMeasure.mkMetric'.mono_pre _ (show (1 : ℝ≥0∞) ≤ ∞ from le_top) E).trans
        (le_iSup₂_of_le (1 : ℝ≥0) zero_lt_one (by simp))
    · lift r to ℝ≥0 using hFinite with r
      exact le_iSup₂_of_le r (by exact_mod_cast hPos) le_rfl
  · exact iSup₂_le fun r hr => le_iSup₂_of_le (r : ℝ≥0∞) (by exact_mod_cast hr) le_rfl

private theorem unit_pair_edist : edist (0 : ℝ) 1 = 1 := by
  rw [edist_dist, Real.dist_eq]
  norm_num

example : pre (fun U : Set ℝ => ediam U ^ (0 : ℝ)) 1 ({0, 1} : Set ℝ) = 1 := by
  rw [hausdorff_zero_content_pair, unit_pair_edist, if_pos le_rfl]

example : pre (fun U : Set ℝ => ediam U ^ (0 : ℝ)) (1 / 2 : ℝ≥0∞) ({0, 1} : Set ℝ) = 2 := by
  rw [hausdorff_zero_content_pair, unit_pair_edist, if_neg]
  norm_num

example {X : Type*} [EMetricSpace X] (E : Set X) :
    pre (fun U : Set X => ediam U ^ (1 : ℝ)) 1 E ≤
      pre (fun U : Set X => ediam U ^ (0 : ℝ)) 1 E := by
  simpa only [ENNReal.coe_one, ENNReal.one_rpow, one_mul] using
    hausdorff_content_rpow_comparison (s := 0) (t := 1) (δ := 1) le_rfl zero_lt_one zero_lt_one E
