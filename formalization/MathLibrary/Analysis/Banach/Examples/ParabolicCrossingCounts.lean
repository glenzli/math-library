import MathLibrary.Analysis.Banach.BanachWeightedSubstitution
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

namespace MathLibrary.Analysis

open Filter MeasureTheory Set
open scoped ENNReal

/-- The parabola used in the crossing-count example on the time interval `[0,3]`. -/
def parabolic_crossing_curve (t : ℝ) : ℝ := (t - 1) ^ 2

/-- The extended number of actual parameter preimages of a level in the example. -/
noncomputable def parabolic_level_count (y : ℝ) : ℕ∞ :=
  ({t ∈ Icc (0 : ℝ) 3 | parabolic_crossing_curve t = y}).encard

private theorem parabolic_value_eq_iff {t y : ℝ} (hy : 0 ≤ y) :
    parabolic_crossing_curve t = y ↔ t = 1 - Real.sqrt y ∨ t = 1 + Real.sqrt y := by
  have hSq := Real.sq_sqrt hy
  constructor
  · intro hValue
    have hProd : (t - 1 - Real.sqrt y) * (t - 1 + Real.sqrt y) = 0 := by
      calc
        _ = (t - 1) ^ 2 - (Real.sqrt y) ^ 2 := by ring
        _ = _ := by change parabolic_crossing_curve t - (Real.sqrt y) ^ 2 = 0
                    rw [hValue, hSq, sub_self]
    rcases mul_eq_zero.mp hProd with h | h
    · exact Or.inr (by linarith only [h])
    · exact Or.inl (by linarith only [h])
  · rintro (rfl | rfl)
    · unfold parabolic_crossing_curve
      rw [show 1 - Real.sqrt y - 1 = -Real.sqrt y by ring, neg_sq, hSq]
    · unfold parabolic_crossing_curve
      rw [show 1 + Real.sqrt y - 1 = Real.sqrt y by ring, hSq]

/-- The fiber at a nonnegative level consists of the two quadratic roots that
actually lie in `[0,3]`. -/
theorem parabolic_level_fiber_eq_roots {y : ℝ} (hy : 0 ≤ y) :
    {t ∈ Icc (0 : ℝ) 3 | parabolic_crossing_curve t = y} =
      Icc 0 3 ∩ {1 - Real.sqrt y, 1 + Real.sqrt y} := by
  ext t
  simp only [mem_setOf_eq, mem_inter_iff, mem_insert_iff, mem_singleton_iff,
    parabolic_value_eq_iff hy]

/-- Each level strictly between `0` and `1` has two distinct preimages. -/
theorem parabolic_level_count_two {y : ℝ} (hy : y ∈ Ioo 0 1) : parabolic_level_count y = 2 := by
  have hp := Real.sqrt_pos.2 hy.1
  have hSmall : Real.sqrt y < 1 := (Real.sqrt_lt' zero_lt_one).2 (by simpa using hy.2)
  have hLeft : 1 - Real.sqrt y ∈ Icc (0 : ℝ) 3 := ⟨by linarith, by linarith⟩
  have hRight : 1 + Real.sqrt y ∈ Icc (0 : ℝ) 3 := ⟨by linarith, by linarith⟩
  have hSub : ({1 - Real.sqrt y, 1 + Real.sqrt y} : Set ℝ) ⊆ Icc 0 3 := by
    intro t ht
    simp only [mem_insert_iff, mem_singleton_iff] at ht
    rcases ht with rfl | rfl
    · exact hLeft
    · exact hRight
  rw [parabolic_level_count, parabolic_level_fiber_eq_roots hy.1.le,
    inter_eq_right.mpr hSub, encard_pair (by linarith : 1 - Real.sqrt y ≠ 1 + Real.sqrt y)]

/-- Each level strictly between `1` and `4` has only its upper root in `[0,3]`. -/
theorem parabolic_level_count_one {y : ℝ} (hy : y ∈ Ioo 1 4) : parabolic_level_count y = 1 := by
  have hyPos : 0 < y := zero_lt_one.trans hy.1
  have hLarge : 1 < Real.sqrt y := (Real.lt_sqrt (by norm_num : (0 : ℝ) ≤ 1)).2
    (by simpa using hy.1)
  have hSmall : Real.sqrt y < 2 := (Real.sqrt_lt' (by norm_num : (0 : ℝ) < 2)).2
    (by simpa only [show (2 : ℝ) ^ 2 = 4 by norm_num] using hy.2)
  have hRight : 1 + Real.sqrt y ∈ Icc (0 : ℝ) 3 := ⟨by linarith, by linarith⟩
  have hLeft : 1 - Real.sqrt y ∉ Icc (0 : ℝ) 3 := by
    intro h
    linarith only [h.1, hLarge]
  have hSingle : Icc (0 : ℝ) 3 ∩ {1 - Real.sqrt y, 1 + Real.sqrt y} = {1 + Real.sqrt y} := by
    ext t
    simp only [mem_inter_iff, mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro ⟨ht, rfl | h⟩
      · exact (hLeft ht).elim
      · exact h
    · rintro rfl
      exact ⟨hRight, Or.inr rfl⟩
  rw [parabolic_level_count, parabolic_level_fiber_eq_roots hyPos.le, hSingle, encard_singleton]

/-- Levels outside the closed range of the parabola have no preimages. -/
theorem parabolic_level_count_zero {y : ℝ} (hy : y ∉ Icc 0 4) : parabolic_level_count y = 0 := by
  have hEmpty : {t ∈ Icc (0 : ℝ) 3 | parabolic_crossing_curve t = y} = ∅ := by
    ext t
    constructor
    · rintro ⟨ht, hValue⟩
      exfalso
      apply hy
      rw [← hValue]
      change (t - 1) ^ 2 ∈ Icc 0 4
      refine ⟨sq_nonneg _, ?_⟩
      have hProduct : 0 ≤ (2 - (t - 1)) * (2 + (t - 1)) :=
        mul_nonneg (by linarith [ht.2]) (by linarith [ht.1])
      nlinarith only [hProduct]
    · simp
  rw [parabolic_level_count, hEmpty, encard_empty]

/-- The exact extended level count is the two-band indicator formula almost everywhere.

Math Workspace anchor: h-6087b7f993c0335e
-/
theorem parabolic_level_count_ae : parabolic_level_count =ᵐ[volume] fun y =>
    (Ioo (0 : ℝ) 1).indicator (fun _ => (2 : ℕ∞)) y +
      (Ioo (1 : ℝ) 4).indicator (fun _ => (1 : ℕ∞)) y := by
  filter_upwards [(countable_singleton (0 : ℝ)).ae_notMem volume,
    (countable_singleton (1 : ℝ)).ae_notMem volume,
    (countable_singleton (4 : ℝ)).ae_notMem volume] with y hy0 hy1 hy4
  by_cases hLow : y ∈ Ioo (0 : ℝ) 1
  · have hHigh : y ∉ Ioo (1 : ℝ) 4 := fun h => (lt_asymm hLow.2 h.1)
    simp [parabolic_level_count_two hLow, hLow, hHigh]
  · by_cases hHigh : y ∈ Ioo (1 : ℝ) 4
    · simp [parabolic_level_count_one hHigh, hLow, hHigh]
    · have hOutside : y ∉ Icc (0 : ℝ) 4 := by
        intro hy
        rcases lt_or_gt_of_ne (show y ≠ 1 from hy1) with h | h
        · exact hLow ⟨lt_of_le_of_ne hy.1 (Ne.symm hy0), h⟩
        · exact hHigh ⟨h, lt_of_le_of_ne hy.2 hy4⟩
      simp [parabolic_level_count_zero hOutside, hLow, hHigh]

private theorem parabolic_level_multiplicity_ae :
    (fun y => (parabolic_level_count y).toENNReal) =ᵐ[volume] fun y =>
      (Ioo (0 : ℝ) 1).indicator (fun _ => (2 : ℝ≥0∞)) y +
        (Ioo (1 : ℝ) 4).indicator (fun _ => (1 : ℝ≥0∞)) y := by
  filter_upwards [parabolic_level_count_ae] with y hy
  change parabolic_level_count y = (Ioo (0 : ℝ) 1).indicator (fun _ => (2 : ℕ∞)) y +
    (Ioo (1 : ℝ) 4).indicator (fun _ => (1 : ℕ∞)) y at hy
  rw [hy, ENat.toENNReal_add]
  congr 1
  · by_cases h : y ∈ Ioo (0 : ℝ) 1 <;> simp [h]
  · by_cases h : y ∈ Ioo (1 : ℝ) 4 <;> simp [h]

/-- Integrating both bands of the actual level count gives variation five.

Math Workspace anchor: h-6087b7f993c0335e
-/
theorem parabolic_crossing_variation : eVariationOn parabolic_crossing_curve (Icc 0 3) = 5 := by
  have hContinuous : Continuous parabolic_crossing_curve := by
    unfold parabolic_crossing_curve
    fun_prop
  rw [(banach_indicatrix (by norm_num : (0 : ℝ) ≤ 3) hContinuous.continuousOn).2]
  change (∫⁻ y, (parabolic_level_count y).toENNReal) = 5
  have hMeasurable : Measurable ((Ioo (0 : ℝ) 1).indicator (fun _ => (2 : ℝ≥0∞))) :=
    measurable_const.indicator measurableSet_Ioo
  rw [lintegral_congr_ae parabolic_level_multiplicity_ae, lintegral_add_left hMeasurable,
    lintegral_indicator_const measurableSet_Ioo, lintegral_indicator_const measurableSet_Ioo,
    Real.volume_Ioo, Real.volume_Ioo]
  norm_num

private theorem lintegral_ofReal_id_Ioo {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) :
    (∫⁻ y in Ioo u v, ENNReal.ofReal y) = ENNReal.ofReal ((v ^ 2 - u ^ 2) / 2) := by
  have hIcc : IntegrableOn (fun y : ℝ => y) (Icc u v) :=
    continuous_id.continuousOn.integrableOn_Icc
  have hInt : IntegrableOn (fun y : ℝ => y) (Ioo u v) := hIcc.mono_set Ioo_subset_Icc_self
  have hNonneg : ∀ᵐ y ∂volume.restrict (Ioo u v), 0 ≤ y :=
    (ae_restrict_mem measurableSet_Ioo).mono fun _ hy => hu.trans hy.1.le
  rw [← ofReal_integral_eq_lintegral_ofReal hInt hNonneg, restrict_Ioo_eq_restrict_Ioc,
    ← intervalIntegral.integral_of_le huv, integral_id]

/-- Weighting the two actual multiplicity bands by the positive part of the level
produces the value `17/2`.

Math Workspace anchor: h-6087b7f993c0335e
-/
theorem parabolic_weighted_level_integral :
    (∫⁻ y, ENNReal.ofReal (max y 0) * (parabolic_level_count y).toENNReal) =
      ENNReal.ofReal (17 / 2) := by
  have hSplit : (fun y => ENNReal.ofReal (max y 0) * (parabolic_level_count y).toENNReal) =ᵐ[volume]
      (fun y => (Ioo (0 : ℝ) 1).indicator (fun x => 2 * ENNReal.ofReal x) y +
        (Ioo (1 : ℝ) 4).indicator ENNReal.ofReal y) := by
    filter_upwards [parabolic_level_multiplicity_ae] with y hy
    by_cases hLow : y ∈ Ioo (0 : ℝ) 1
    · have hHigh : y ∉ Ioo (1 : ℝ) 4 := fun h => (lt_asymm hLow.2 h.1)
      simp [hy, hLow, hHigh, max_eq_left hLow.1.le, mul_comm]
    · by_cases hHigh : y ∈ Ioo (1 : ℝ) 4
      · simp [hy, hLow, hHigh, max_eq_left (zero_lt_one.trans hHigh.1).le]
      · simp [hy, hLow, hHigh]
  have hMeasurable : Measurable ((Ioo (0 : ℝ) 1).indicator (fun x => 2 * ENNReal.ofReal x)) :=
    (measurable_const.mul ENNReal.measurable_ofReal).indicator measurableSet_Ioo
  rw [lintegral_congr_ae hSplit, lintegral_add_left hMeasurable,
    lintegral_indicator measurableSet_Ioo, lintegral_indicator measurableSet_Ioo,
    lintegral_const_mul 2 ENNReal.measurable_ofReal,
    lintegral_ofReal_id_Ioo (u := 0) (v := 1) (by norm_num) (by norm_num),
    lintegral_ofReal_id_Ioo (u := 1) (v := 4) (by norm_num) (by norm_num)]
  have hTwo : ENNReal.ofReal (2 : ℝ) = 2 := by norm_num
  rw [← hTwo, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
    ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  congr 1
  norm_num

/-- The corresponding time-parameter integral has the same exact value by the
weighted Banach substitution theorem.

Math Workspace anchor: h-6087b7f993c0335e
-/
theorem parabolic_weighted_time_integral :
    (∫⁻ t in Icc (0 : ℝ) 3, ENNReal.ofReal (max (parabolic_crossing_curve t) 0) *
      ENNReal.ofReal |deriv parabolic_crossing_curve t|) = ENNReal.ofReal (17 / 2) := by
  have hLip : LipschitzOnWith 4 parabolic_crossing_curve (uIcc 0 3) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro s hs t ht
    rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 3)] at hs ht
    rw [Real.dist_eq, Real.dist_eq]
    change |(s - 1) ^ 2 - (t - 1) ^ 2| ≤ 4 * |s - t|
    rw [show (s - 1) ^ 2 - (t - 1) ^ 2 = (s + t - 2) * (s - t) by ring, abs_mul]
    exact mul_le_mul_of_nonneg_right (abs_le.mpr ⟨by linarith [hs.1, ht.1],
      by linarith [hs.2, ht.2]⟩) (abs_nonneg _)
  have hWeight : Measurable (fun y : ℝ => ENNReal.ofReal (max y 0)) :=
    ENNReal.measurable_ofReal.comp (measurable_id.max measurable_const)
  have hSub := banach_weighted_substitution (by norm_num : (0 : ℝ) ≤ 3)
    hLip.absolutelyContinuousOnInterval hWeight
  exact hSub.trans parabolic_weighted_level_integral

end MathLibrary.Analysis
