import Mathlib.Topology.MetricSpace.HausdorffDimension

namespace MathLibrary.GeometricMeasureTheory

open Set Metric MeasureTheory
open scoped ENNReal

local notation "pre" => OuterMeasure.mkMetric'.pre

private theorem measure_le_rpow_ediam_of_Icc_bound {ν : Measure ℝ} {A t r₀ : ℝ}
    (hr₀ : 0 ≤ r₀)
    (hIcc : ∀ a b : ℝ, a ≤ b → b - a ≤ r₀ →
      ν (Icc a b) ≤ ENNReal.ofReal A * ENNReal.ofReal (b - a) ^ t)
    {U : Set ℝ} (hU : ediam U ≤ ENNReal.ofReal r₀) :
    ν U ≤ ENNReal.ofReal A * ediam U ^ t := by
  rcases U.eq_empty_or_nonempty with rfl | hNonempty
  · simp
  have hFinite : ediam U ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hU
  have hBounded : Bornology.IsBounded U := Metric.isBounded_iff_ediam_ne_top.2 hFinite
  have hHull : U ⊆ Icc (sInf U) (sSup U) := fun _ hx =>
    ⟨csInf_le hBounded.bddBelow hx, le_csSup hBounded.bddAbove hx⟩
  have hEnds : sInf U ≤ sSup U := by
    obtain ⟨x, hx⟩ := hNonempty
    exact (hHull hx).1.trans (hHull hx).2
  rw [Real.ediam_eq hBounded] at hU ⊢
  exact (measure_mono hHull).trans
    (hIcc _ _ hEnds ((ENNReal.ofReal_le_ofReal_iff hr₀).1 hU))

private theorem scaled_measure_le_diameter_content {ν : Measure ℝ} {A t r₀ : ℝ}
    (hA : 0 < A) (hr₀ : 0 ≤ r₀)
    (hIcc : ∀ a b : ℝ, a ≤ b → b - a ≤ r₀ →
      ν (Icc a b) ≤ ENNReal.ofReal A * ENNReal.ofReal (b - a) ^ t)
    {δ : ℝ≥0∞} (hδ : δ ≤ ENNReal.ofReal r₀) :
    (ENNReal.ofReal A)⁻¹ • ν.toOuterMeasure ≤ pre (fun U : Set ℝ => ediam U ^ t) δ := by
  refine OuterMeasure.mkMetric'.le_pre.2 fun U hU => ?_
  have hInv : (ENNReal.ofReal A)⁻¹ * ENNReal.ofReal A = 1 :=
    ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 hA).ne' ENNReal.ofReal_ne_top
  rw [OuterMeasure.smul_apply, smul_eq_mul, Measure.coe_toOuterMeasure]
  calc
    _ ≤ (ENNReal.ofReal A)⁻¹ * (ENNReal.ofReal A * ediam U ^ t) :=
      mul_le_mul_of_nonneg_left (measure_le_rpow_ediam_of_Icc_bound hr₀ hIcc (hU.trans hδ)) (zero_le _)
    _ = _ := by rw [← mul_assoc, hInv, one_mul]

/-- Each admissible cover is bounded below by the reciprocal mass constant.

Math Workspace anchor: h-99200e68b62112ac
-/
theorem line_mass_distribution_content_lower {ν : Measure ℝ} {E : Set ℝ} (hE : ν E = 1)
    {A t r₀ : ℝ} (hA : 0 < A) (hr₀ : 0 ≤ r₀)
    (hIcc : ∀ a b : ℝ, a ≤ b → b - a ≤ r₀ →
      ν (Icc a b) ≤ ENNReal.ofReal A * ENNReal.ofReal (b - a) ^ t)
    {δ : ℝ≥0∞} (hδ : δ ≤ ENNReal.ofReal r₀) :
    (ENNReal.ofReal A)⁻¹ ≤ pre (fun U : Set ℝ => ediam U ^ t) δ E := by
  simpa only [OuterMeasure.smul_apply, smul_eq_mul, Measure.coe_toOuterMeasure, hE, mul_one] using
    (scaled_measure_le_diameter_content hA hr₀ hIcc hδ) E

/-- The interval mass bound implies both the unnormalized Hausdorff measure lower
bound and the corresponding dimension bound on the real line.

Math Workspace anchor: h-99200e68b62112ac
-/
theorem line_mass_distribution_measure_and_dim {ν : Measure ℝ} {E : Set ℝ} (hE : ν E = 1)
    {A t r₀ : ℝ} (hA : 0 < A) (ht : 0 < t) (hr₀ : 0 < r₀)
    (hIcc : ∀ a b : ℝ, a ≤ b → b - a ≤ r₀ →
      ν (Icc a b) ≤ ENNReal.ofReal A * ENNReal.ofReal (b - a) ^ t) :
    (ENNReal.ofReal A)⁻¹ ≤ μH[t] E ∧ ENNReal.ofReal t ≤ dimH E := by
  let δ := ENNReal.ofReal r₀
  have hδ : 0 < δ := ENNReal.ofReal_pos.2 hr₀
  have hμ : (ENNReal.ofReal A)⁻¹ ≤ μH[t] E := by
    have hContent := line_mass_distribution_content_lower hE hA hr₀.le hIcc (δ := δ) le_rfl
    have hLe : pre (fun U : Set ℝ => ediam U ^ t) δ ≤
        (OuterMeasure.mkMetric (fun r => r ^ t) : OuterMeasure ℝ) :=
      le_iSup₂_of_le δ hδ le_rfl
    rw [Measure.hausdorffMeasure, ← OuterMeasure.coe_mkMetric]
    exact hContent.trans (hLe E)
  refine ⟨hμ, ?_⟩
  have hPos : 0 < μH[t] E :=
    (pos_iff_ne_zero.2 (ENNReal.inv_ne_zero.2 ENNReal.ofReal_ne_top)).trans_le hμ
  exact le_dimH_of_hausdorffMeasure_ne_zero (d := t.toNNReal) (by
    simpa only [Real.coe_toNNReal t ht.le] using hPos.ne')

end MathLibrary.GeometricMeasureTheory
