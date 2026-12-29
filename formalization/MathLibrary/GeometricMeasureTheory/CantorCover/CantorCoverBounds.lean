import MathLibrary.GeometricMeasureTheory.CantorGeometry.CantorCylinders
import MathLibrary.GeometricMeasureTheory.CantorCover.CantorCriticalExponent
import Mathlib.Topology.MetricSpace.HausdorffDimension

namespace MathLibrary.GeometricMeasureTheory

open Set Filter Metric MeasureTheory MathLibrary.Analysis.Whitney
open scoped Topology ENNReal NNReal MeasureTheory

noncomputable def cantorWordCylinder {n : ℕ} (w : Fin n → Bool) : Set ℝ :=
  cantorSet ∩ cantorRetainedInterval (List.ofFn w)

/-- The word cylinders at any fixed level cover the actual standard Cantor set.

Math Workspace anchor: h-4a3246c105ccae36
-/
theorem cantor_level_cylinders_cover (n : ℕ) :
    (⋃ w : Fin n → Bool, cantorWordCylinder w) = cantorSet := by
  ext x
  constructor
  · intro hx
    obtain ⟨_, hw⟩ := mem_iUnion.1 hx
    exact hw.1
  · intro hx
    have hxStage : x ∈ preCantorSet n := mem_iInter.1 hx n
    rw [preCantorSet_eq_word_intervals] at hxStage
    obtain ⟨p, hp, hxp⟩ := hxStage
    subst n
    exact mem_iUnion.2 ⟨p.get, ⟨hx, by simpa only [List.ofFn_get] using hxp⟩⟩

private theorem cantor_word_cylinder_ediam {n : ℕ} (w : Fin n → Bool) :
    ediam (cantorWordCylinder w) = ENNReal.ofReal ((3⁻¹ : ℝ)^n) := by
  simpa only [cantorWordCylinder, List.length_ofFn] using ediam_cantor_cylinder (List.ofFn w)

/-- The exact cost of the actual level cover with (2^n) cylinders.

Math Workspace anchor: h-4a3246c105ccae36
-/
theorem cantor_level_cover_total_cost (t : ℝ) (n : ℕ) :
    (∑ w : Fin n → Bool, ediam (cantorWordCylinder w) ^ t) =
      ENNReal.ofReal ((2 * (3⁻¹ : ℝ)^t)^n) := by
  have hCount : Fintype.card (Fin n → Bool) = 2 ^ n := by
    simp
  have hTwo : ENNReal.ofReal ((2 : ℝ)^n) = (2 : ℝ≥0∞)^n := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using ENNReal.ofReal_natCast (2^n)
  have hPower : ((3⁻¹ : ℝ)^n)^t = (((3⁻¹ : ℝ)^t)^n) := by
    calc
      _ = (3⁻¹ : ℝ)^((n : ℝ) * t) := by rw [Real.rpow_mul (by positivity), Real.rpow_natCast]
      _ = (3⁻¹ : ℝ)^(t * (n : ℝ)) := by rw [mul_comm]
      _ = _ := by rw [Real.rpow_mul (by positivity), Real.rpow_natCast]
  calc
    _ = (2 : ℝ≥0∞)^n * (ENNReal.ofReal ((3⁻¹ : ℝ)^n))^t := by
      simp only [cantor_word_cylinder_ediam, Finset.sum_const, Finset.card_univ,
        hCount, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    _ = ENNReal.ofReal ((2 : ℝ)^n * (((3⁻¹ : ℝ)^n)^t)) := by
      rw [ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 2^n), hTwo, ENNReal.ofReal_rpow_of_pos (by positivity)]
    _ = _ := by rw [hPower, mul_pow]

theorem cantor_hausdorff_scale_le_level_cost (t : ℝ) (n : ℕ) {δ : ℝ≥0∞}
    (hδ : ENNReal.ofReal ((3⁻¹ : ℝ)^n) ≤ δ) :
    OuterMeasure.mkMetric'.pre (fun U : Set ℝ => ediam U ^ t) δ cantorSet ≤
      ENNReal.ofReal ((2 * (3⁻¹ : ℝ)^t)^n) := by
  let μ := OuterMeasure.mkMetric'.pre (fun U : Set ℝ => ediam U ^ t) δ
  calc
    μ cantorSet = μ (⋃ w : Fin n → Bool, cantorWordCylinder w) := by
      rw [cantor_level_cylinders_cover n]
    _ ≤ ∑ w : Fin n → Bool, μ (cantorWordCylinder w) := by
      simpa only [tsum_fintype] using
        (measure_iUnion_le (μ := μ) (fun w : Fin n → Bool => cantorWordCylinder w))
    _ ≤ ∑ w : Fin n → Bool, ediam (cantorWordCylinder w) ^ t :=
      Finset.sum_le_sum fun w _ => OuterMeasure.mkMetric'.pre_le
        (show ediam (cantorWordCylinder w) ≤ δ by rwa [cantor_word_cylinder_ediam])
    _ = _ := cantor_level_cover_total_cost t n

private theorem cantor_level_sizes_eventually_le {δ : ℝ≥0∞} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ENNReal.ofReal ((3⁻¹ : ℝ)^n) ≤ δ := by
  have hTendsto : Tendsto (fun n : ℕ => ENNReal.ofReal ((3⁻¹ : ℝ)^n)) atTop (𝓝 0) := by
    simpa only [ENNReal.ofReal_zero] using
      ((ENNReal.continuous_ofReal.tendsto 0).comp
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 3⁻¹) (by norm_num)))
  have hEventually : ∀ᶠ n : ℕ in atTop, ENNReal.ofReal ((3⁻¹ : ℝ)^n) < δ :=
    hTendsto.eventually (Iio_mem_nhds hδ)
  exact hEventually.mono fun _ hn => hn.le

/-- At the critical exponent the actual fixed-scale content is at most one
for every positive scale.

Math Workspace anchor: h-4a3246c105ccae36
-/
theorem cantor_hausdorff_scale_critical_le_one {δ : ℝ≥0∞} (hδ : 0 < δ) :
    OuterMeasure.mkMetric'.pre (fun U : Set ℝ => ediam U ^ cantorCriticalExponent) δ cantorSet ≤ 1 := by
  obtain ⟨n, hn⟩ := (cantor_level_sizes_eventually_le hδ).exists
  have hCost : 2 * (3⁻¹ : ℝ)^cantorCriticalExponent = 1 := by
    rw [Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 3), three_rpow_cantor_critical_exponent]
    norm_num
  simpa only [hCost, one_pow, ENNReal.ofReal_one] using
    cantor_hausdorff_scale_le_level_cost cantorCriticalExponent n hn

/-- Every larger exponent has zero actual content even at a fixed positive
scale, since arbitrarily deep levels still fit under that scale.

Math Workspace anchor: h-4a3246c105ccae36
-/
theorem cantor_hausdorff_scale_eq_zero_of_exponent_lt {t : ℝ}
    (ht : cantorCriticalExponent < t) {δ : ℝ≥0∞} (hδ : 0 < δ) :
    OuterMeasure.mkMetric'.pre (fun U : Set ℝ => ediam U ^ t) δ cantorSet = 0 := by
  have hpow : (2 : ℝ) < (3 : ℝ)^t := by
    rw [← three_rpow_cantor_critical_exponent]
    exact (Real.rpow_lt_rpow_left_iff (by norm_num : (1 : ℝ) < 3)).2 ht
  have hCost : (2 * (3⁻¹ : ℝ)^t) < 1 := by
    rw [Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 3), ← div_eq_mul_inv]
    exact (div_lt_one (by positivity)).2 hpow
  have hTendsto : Tendsto (fun n : ℕ => ENNReal.ofReal ((2 * (3⁻¹ : ℝ)^t)^n)) atTop (𝓝 0) := by
    simpa only [ENNReal.ofReal_zero] using
      ((ENNReal.continuous_ofReal.tendsto 0).comp
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hCost))
  exact le_antisymm (ge_of_tendsto hTendsto ((cantor_level_sizes_eventually_le hδ).mono fun n hn =>
    cantor_hausdorff_scale_le_level_cost t n hn)) bot_le

private theorem cantor_hausdorff_measure_eq_iSup_scale (t : ℝ) :
    μH[t] cantorSet = ⨆ (δ : ℝ≥0∞) (_ : 0 < δ),
      OuterMeasure.mkMetric'.pre (fun U : Set ℝ => ediam U ^ t) δ cantorSet := by
  simp only [Measure.hausdorffMeasure, ← OuterMeasure.coe_mkMetric, OuterMeasure.mkMetric,
    OuterMeasure.mkMetric', OuterMeasure.iSup_apply]

/-- The Hausdorff measure is at most one at the critical exponent.

Math Workspace anchor: h-4a3246c105ccae36
-/
theorem cantor_hausdorff_measure_critical_le_one : μH[cantorCriticalExponent] cantorSet ≤ 1 := by
  rw [cantor_hausdorff_measure_eq_iSup_scale]
  exact iSup₂_le fun _ hδ => cantor_hausdorff_scale_critical_le_one hδ

theorem cantor_hausdorff_measure_eq_zero_of_exponent_lt {t : ℝ} (ht : cantorCriticalExponent < t) :
    μH[t] cantorSet = 0 := by
  apply le_antisymm _ bot_le
  rw [cantor_hausdorff_measure_eq_iSup_scale]
  exact iSup₂_le fun _ hδ => (cantor_hausdorff_scale_eq_zero_of_exponent_lt ht hδ).le

/-- The Hausdorff dimension is at most the critical scale exponent.

Math Workspace anchor: h-4a3246c105ccae36
-/
theorem dimH_cantor_le_critical : dimH cantorSet ≤ ENNReal.ofReal cantorCriticalExponent := by
  rw [ENNReal.ofReal_eq_coe_nnreal cantor_critical_exponent_pos.le]
  exact dimH_le_of_hausdorffMeasure_ne_top
    (ne_top_of_le_ne_top ENNReal.one_ne_top cantor_hausdorff_measure_critical_le_one)

end MathLibrary.GeometricMeasureTheory
