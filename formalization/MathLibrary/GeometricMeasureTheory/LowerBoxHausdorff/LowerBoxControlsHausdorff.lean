import MathLibrary.GeometricMeasureTheory.LowerBoxHausdorff.DyadicBoxGrowth
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.Topology.MetricSpace.HausdorffDimension

namespace MathLibrary.GeometricMeasureTheory

open Set Filter Metric MeasureTheory Bornology
open scoped MeasureTheory ENNReal NNReal Topology

local notation "pre" => OuterMeasure.mkMetric'.pre

private theorem hausdorff_pre_le_finite_diameterCover {X : Type*} [MetricSpace X]
    {E : Set X} {n : ℕ} {U : Fin n → Set X} {r : ℝ} (hU : DiameterCover r E U)
    (s : ℝ) {δ : ℝ≥0∞} (hδ : ENNReal.ofReal r ≤ δ) :
    pre (fun A : Set X => ediam A ^ s) δ E ≤ ∑ j, ediam (U j) ^ s := by
  let content := pre (fun A : Set X => ediam A ^ s) δ
  calc
    content E ≤ content (⋃ j, U j) := measure_mono hU.1
    _ ≤ ∑ j, content (U j) := by simpa only [tsum_fintype] using measure_iUnion_le (μ := content) U
    _ ≤ _ := Finset.sum_le_sum fun j _ => OuterMeasure.mkMetric'.pre_le ((hU.2 j).2.trans hδ)

private theorem diameterCover_cost_le_rpow {X : Type*} [MetricSpace X] {E : Set X}
    {r : ℝ} (hr : 0 < r) {s t : ℝ} (hs : 0 ≤ s)
    {U : Fin (diameterCoveringNumber r E) → Set X} (hU : DiameterCover r E U)
    (hCount : (diameterCoveringNumber r E : ℝ) ≤ r ^ (-t)) :
    (∑ j, ediam (U j)^s) ≤ ENNReal.ofReal (r ^ (s - t)) := by
  calc
    _ ≤ ∑ _j : Fin (diameterCoveringNumber r E), ENNReal.ofReal (r ^ s) := by
      refine Finset.sum_le_sum fun j _ => ?_
      rw [← ENNReal.ofReal_rpow_of_pos hr]
      exact ENNReal.rpow_le_rpow (hU.2 j).2 hs
    _ = ENNReal.ofReal ((diameterCoveringNumber r E : ℝ) * r ^ s) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      calc
        _ ≤ r ^ (-t) * r ^ s := mul_le_mul_of_nonneg_right hCount (Real.rpow_nonneg hr.le _)
        _ = _ := by rw [← Real.rpow_add hr, neg_add_eq_sub]

variable {d : ℕ} {E : Set (EuclideanSpace ℝ (Fin d))}

/-- A single exponent strictly between the lower box dimension and s works
for every target cutoff and cost tolerance on arbitrarily small dyadic scales.

Math Workspace anchor: h-9a553b620e07013a
-/
theorem euclidean_exists_dyadic_diameterCover_cost (hd : 0 < d)
    (hE : IsBounded E) (hne : E.Nonempty) {s : ℝ} (hs : lowerBoxDimension E < s) :
    ∃ t : ℝ, lowerBoxDimension E < t ∧ t < s ∧
      ∀ (δ : ℝ≥0∞), 0 < δ → ∀ ε : ℝ, 0 < ε →
        ∃ (n : ℕ) (U : Fin (diameterCoveringNumber ((2⁻¹ : ℝ)^n) E) → Set (EuclideanSpace ℝ (Fin d))),
          0 < n ∧ ENNReal.ofReal ((2⁻¹ : ℝ)^n) < δ ∧ boxCoveringExponent E ((2⁻¹ : ℝ)^n) < t ∧
          DiameterCover ((2⁻¹ : ℝ)^n) E U ∧
          (diameterCoveringNumber ((2⁻¹ : ℝ)^n) E : ℝ) ≤ ((2⁻¹ : ℝ)^n) ^ (-t) ∧
          (∑ j, ediam (U j) ^ s) ≤ ENNReal.ofReal (((2⁻¹ : ℝ)^n) ^ (s - t)) ∧
          ((2⁻¹ : ℝ)^n) ^ (s - t) < ε := by
  obtain ⟨t, htL, htS⟩ := exists_between hs
  have hs0 := (euclidean_boxDimensions_bounds hd hE hne).1.trans hs.le
  have hGap := sub_pos.mpr htS
  have hGood := euclidean_dyadic_boxCoveringExponent_frequently_lt hd hE hne htL
  refine ⟨t, htL, htS, fun δ hδ ε hε => ?_⟩
  have hRadius : Tendsto (fun n : ℕ => (2⁻¹ : ℝ)^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hRadiusENN : Tendsto (fun n : ℕ => ENNReal.ofReal ((2⁻¹ : ℝ)^n)) atTop (𝓝 0) := by
    simpa only [ENNReal.ofReal_zero] using (ENNReal.continuous_ofReal.tendsto 0).comp hRadius
  have hCost : Tendsto (fun n : ℕ => ((2⁻¹ : ℝ)^n) ^ (s - t)) atTop (𝓝 0) := by
    simpa only [Real.zero_rpow hGap.ne'] using
      (Real.continuousAt_rpow_const 0 (s - t) (Or.inr hGap.le)).tendsto.comp hRadius
  obtain ⟨n, hnGood, hnPos, hnδ, hnε⟩ := Filter.Frequently.exists (Filter.Frequently.and_eventually hGood
    ((eventually_gt_atTop (0 : ℕ)).and ((hRadiusENN.eventually (Iio_mem_nhds hδ)).and
      (hCost.eventually (Iio_mem_nhds hε)))))
  have hPos : 0 < (2⁻¹ : ℝ)^n := by positivity
  have hLtOne : (2⁻¹ : ℝ)^n < 1 :=
    pow_lt_one₀ (by norm_num) (by norm_num) hnPos.ne'
  obtain ⟨U, hU⟩ := exists_euclidean_minimal_diameterCover hE hPos
  have hBound := diameterCoveringNumber_le_rpow_of_boxCoveringExponent_lt
    (hE.isCompact_closure.totallyBounded.subset subset_closure) hne
    (show (2⁻¹ : ℝ)^n ∈ Ioo 0 1 from ⟨hPos, hLtOne⟩) hnGood
  exact ⟨n, U, hnPos, hnδ, hnGood, hU, hBound, diameterCover_cost_le_rpow hPos hs0 hU hBound, hnε⟩

/-- At each positive diameter cutoff, the actual s-dimensional premeasure
vanishes as soon as s is strictly above the lower box dimension.

Math Workspace anchor: h-9a553b620e07013a
-/
theorem euclidean_hausdorff_pre_eq_zero_of_lowerBoxDimension_lt (hd : 0 < d)
    (hE : IsBounded E) (hne : E.Nonempty) {s : ℝ} (hs : lowerBoxDimension E < s)
    {δ : ℝ≥0∞} (hδ : 0 < δ) :
    pre (fun A : Set (EuclideanSpace ℝ (Fin d)) => ediam A ^ s) δ E = 0 := by
  obtain ⟨t, _, _, hCover⟩ := euclidean_exists_dyadic_diameterCover_cost hd hE hne hs
  refine le_antisymm ?_ bot_le
  by_contra! hPos
  obtain ⟨ε, hε, hεlt⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hPos
  have hεReal : 0 < (ε : ℝ) := by exact_mod_cast hε
  obtain ⟨n, U, _, hnδ, _, hU, _, hBudget, hDecay⟩ := hCover δ hδ ε hεReal
  have hBound := (hausdorff_pre_le_finite_diameterCover hU s hnδ.le).trans hBudget
  have hSmall : ENNReal.ofReal (((2⁻¹ : ℝ)^n) ^ (s - t)) ≤ (ε : ℝ≥0∞) := by
    simpa only [ENNReal.ofReal_coe_nnreal] using ENNReal.ofReal_le_ofReal hDecay.le
  exact hεlt.not_ge (hBound.trans hSmall)

/-- The Hausdorff measure at any exponent strictly above the lower box
dimension is zero.

Math Workspace anchor: h-9a553b620e07013a
-/
theorem euclidean_hausdorffMeasure_eq_zero_of_lowerBoxDimension_lt (hd : 0 < d)
    (hE : IsBounded E) (hne : E.Nonempty) {s : ℝ} (hs : lowerBoxDimension E < s) :
    μH[s] E = 0 := by
  simp only [Measure.hausdorffMeasure, ← OuterMeasure.coe_mkMetric, OuterMeasure.mkMetric,
    OuterMeasure.mkMetric', OuterMeasure.iSup_apply]
  exact le_antisymm (iSup₂_le fun _ hδ =>
    (euclidean_hausdorff_pre_eq_zero_of_lowerBoxDimension_lt hd hE hne hs hδ).le) bot_le

/-- The Hausdorff dimension is bounded by the lower box dimension of every
nonempty bounded Euclidean set.

Math Workspace anchor: h-9a553b620e07013a
-/
theorem euclidean_dimH_le_lowerBoxDimension (hd : 0 < d)
    (hE : IsBounded E) (hne : E.Nonempty) : dimH E ≤ ENNReal.ofReal (lowerBoxDimension E) := by
  apply dimH_le
  intro s hTop
  have hs : (s : ℝ) ≤ lowerBoxDimension E := by
    by_contra! h
    have hZero := euclidean_hausdorffMeasure_eq_zero_of_lowerBoxDimension_lt hd hE hne h
    exact ENNReal.zero_ne_top (hZero.symm.trans hTop)
  simpa only [ENNReal.ofReal_coe_nnreal] using ENNReal.ofReal_le_ofReal hs

end MathLibrary.GeometricMeasureTheory
