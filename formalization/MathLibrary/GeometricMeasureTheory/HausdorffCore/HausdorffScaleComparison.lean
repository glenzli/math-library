import Mathlib.Topology.MetricSpace.HausdorffDimension

namespace MathLibrary.GeometricMeasureTheory

open Metric MeasureTheory
open scoped ENNReal NNReal

local notation "pre" => OuterMeasure.mkMetric'.pre

/-- Comparing two exponents while keeping the same finite, positive diameter cutoff.

Math Workspace anchor: h-8eb330293e278f35
-/
theorem hausdorff_content_rpow_comparison {X : Type*} [EMetricSpace X] {s t : ℝ}
    (hs : 0 ≤ s) (hst : s < t) {δ : ℝ≥0} (hδ : 0 < δ) (E : Set X) :
    pre (fun U : Set X => ediam U ^ t) δ E ≤
      (δ : ℝ≥0∞) ^ (t - s) * pre (fun U : Set X => ediam U ^ s) δ E := by
  let c := (δ : ℝ≥0∞) ^ (t - s)
  have hc_top : c ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.mpr hst.le) ENNReal.coe_ne_top
  have hc_ne : c ≠ 0 :=
    (ENNReal.rpow_pos (by exact_mod_cast hδ) ENNReal.coe_ne_top).ne'
  change pre (fun U : Set X => ediam U ^ t) δ E ≤ c * pre (fun U : Set X => ediam U ^ s) δ E
  simp only [OuterMeasure.mkMetric'.pre]
  rw [← smul_eq_mul, ← OuterMeasure.smul_apply, OuterMeasure.smul_boundedBy hc_top]
  refine OuterMeasure.le_boundedBy.2 (fun U => (OuterMeasure.boundedBy_le _).trans ?_) E
  simp only [smul_eq_mul, Pi.smul_apply, MeasureTheory.extend, iInf_eq_if]
  split_ifs with hU
  · rcases eq_or_ne (ediam U) 0 with hZero | hNonzero
    · rw [hZero, ENNReal.zero_rpow_of_pos (hs.trans_lt hst)]
      exact zero_le _
    · have hFinite := ne_top_of_le_ne_top ENNReal.coe_ne_top hU
      calc
        ediam U ^ t = ediam U ^ (t - s) * ediam U ^ s := by
          rw [← ENNReal.rpow_add _ _ hNonzero hFinite, sub_add_cancel]
        _ ≤ c * ediam U ^ s :=
          mul_le_mul_of_nonneg_right (ENNReal.rpow_le_rpow hU (sub_nonneg.mpr hst.le)) (zero_le _)
  · simp [hc_ne]

end MathLibrary.GeometricMeasureTheory
