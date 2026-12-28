import MathLibrary.Analysis.MonotoneComposition.MonotoneACSubstitution

namespace MathLibrary.Analysis

open Filter MeasureTheory Set
open scoped Interval Topology

noncomputable def flatAffineSubstitution (x : ℝ) : ℝ := max 0 (2 * x - 1)

theorem hasDerivAt_flatAffineSubstitution {x : ℝ} (hx : x ≠ 1 / 2) :
    HasDerivAt flatAffineSubstitution (if x < 1 / 2 then 0 else 2) x := by
  rcases lt_or_gt_of_ne hx with h | h
  · rw [if_pos h]
    have hEq : flatAffineSubstitution =ᶠ[𝓝 x] (fun _ : ℝ => 0) := by
      filter_upwards [isOpen_Iio.mem_nhds h] with t ht
      rw [flatAffineSubstitution, max_eq_left (by linarith [show t < 1 / 2 from ht] : 2 * t - 1 ≤ 0)]
    exact (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hEq
  · rw [if_neg h.not_gt]
    have hEq : flatAffineSubstitution =ᶠ[𝓝 x] (fun t : ℝ => 2 * t - 1) := by
      filter_upwards [isOpen_Ioi.mem_nhds h] with t ht
      rw [flatAffineSubstitution, max_eq_right (by linarith [show 1 / 2 < t from ht] : 0 ≤ 2 * t - 1)]
    have hAffine : HasDerivAt (fun t : ℝ => 2 * t - 1) 2 x := by
      simpa only [mul_one] using ((hasDerivAt_id' (x := x)).const_mul (2 : ℝ)).sub_const 1
    exact hAffine.congr_of_eventuallyEq hEq

theorem ae_hasDerivAt_flatAffineSubstitution :
    ∀ᵐ x ∂volume.restrict (Icc (0 : ℝ) 1),
      HasDerivAt flatAffineSubstitution (if x < 1 / 2 then 0 else 2) x := by
  have hPoint : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ 1 / 2 := by simp [ae_iff]
  exact (ae_restrict_of_ae hPoint).mono fun _ hx => hasDerivAt_flatAffineSubstitution hx

theorem flatAffineSubstitution_zero_fiber :
    {x ∈ Icc (0 : ℝ) 1 | flatAffineSubstitution x = 0} = Icc 0 (1 / 2) := by
  ext x
  have hFiber : flatAffineSubstitution x = 0 ↔ x ≤ 1 / 2 := by
    rw [flatAffineSubstitution, max_eq_left_iff]
    constructor <;> intro h <;> linarith
  simp only [mem_setOf_eq, mem_Icc, hFiber]
  exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, by linarith [h.2]⟩, h.2⟩⟩

theorem flatAffineSubstitution_first_third_preimage :
    {x ∈ Icc (0 : ℝ) 1 | flatAffineSubstitution x ∈ Icc 0 (1 / 3)} = Icc 0 (2 / 3) := by
  ext x
  rw [mem_setOf_eq, mem_Icc, flatAffineSubstitution, mem_Icc, max_le_iff]
  constructor
  · rintro ⟨hx, -, -, hTop⟩
    exact ⟨hx.1, by linarith⟩
  · intro hx
    exact ⟨⟨hx.1, by linarith [hx.2]⟩, le_max_left _ _, by norm_num, by linarith [hx.2]⟩

private theorem flatAffineSubstitution_indicator_integral {A : Set ℝ} (hA : MeasurableSet A) :
    (∫ x in (0 : ℝ)..1, A.indicator (fun _ => (1 : ℝ)) (flatAffineSubstitution x) *
      deriv flatAffineSubstitution x) = ∫ y in (0 : ℝ)..1, A.indicator (fun _ => (1 : ℝ)) y := by
  have hLin : LipschitzWith 2 (fun x : ℝ => 2 * x - 1) := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro x y
    change |2 * x - 1 - (2 * y - 1)| ≤ 2 * |x - y|
    rw [show 2 * x - 1 - (2 * y - 1) = 2 * (x - y) by ring, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  have hAC : AbsolutelyContinuousOnInterval flatAffineSubstitution 0 1 :=
    (hLin.const_max 0).lipschitzOnWith.absolutelyContinuousOnInterval
  have hMono : MonotoneOn flatAffineSubstitution (Icc 0 1) :=
    fun _ _ _ _ h => max_le_max le_rfl (by linarith)
  have hZero : flatAffineSubstitution 0 = 0 := by norm_num [flatAffineSubstitution]
  have hOne : flatAffineSubstitution 1 = 1 := by norm_num [flatAffineSubstitution]
  have hIntegrable : IntervalIntegrable (A.indicator (fun _ => (1 : ℝ))) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).2
      (((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).1
        (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume 0 1)).indicator hA)
  have hTarget : IntervalIntegrable (A.indicator (fun _ => (1 : ℝ))) volume
      (flatAffineSubstitution 0) (flatAffineSubstitution 1) := by rwa [hZero, hOne]
  have h := (intervalIntegrable_comp_mul_deriv_and_integral_eq_of_monotone_absolutelyContinuousOnInterval
    zero_le_one hAC hMono hTarget).2
  rwa [hZero, hOne] at h

private theorem intervalIntegral_indicator_unit_eq_length {A : Set ℝ} (hA : MeasurableSet A)
    (hSub : A ⊆ Icc (0 : ℝ) 1) :
    (∫ y in (0 : ℝ)..1, A.indicator (fun _ => (1 : ℝ)) y) = (volume A).toReal := by
  rw [intervalIntegral.integral_of_le zero_le_one, integral_indicator_const 1 hA, smul_eq_mul, mul_one, measureReal_def,
    Measure.restrict_apply hA,
    measure_congr ((Filter.EventuallyEq.rfl : A =ᵐ[volume] A).inter Ioc_ae_eq_Icc), inter_eq_left.mpr hSub]

/-- Math Workspace anchor: h-94683bc2fd77bf0a
-/
theorem flatAffineSubstitution_singleton_calculation :
    (∫ x in (0 : ℝ)..1, ({0} : Set ℝ).indicator (fun _ => (1 : ℝ)) (flatAffineSubstitution x) *
      deriv flatAffineSubstitution x) = 0 ∧
    (∫ y in (0 : ℝ)..1, ({0} : Set ℝ).indicator (fun _ => (1 : ℝ)) y) = 0 ∧
    volume {x ∈ Icc (0 : ℝ) 1 | flatAffineSubstitution x = 0} = ENNReal.ofReal (1 / 2 : ℝ) := by
  have hRight : (∫ y in (0 : ℝ)..1, ({0} : Set ℝ).indicator (fun _ => (1 : ℝ)) y) = 0 := by
    rw [intervalIntegral_indicator_unit_eq_length (measurableSet_singleton 0)
      (singleton_subset_iff.mpr ⟨le_rfl, zero_le_one⟩), Real.volume_singleton, ENNReal.toReal_zero]
  refine ⟨(flatAffineSubstitution_indicator_integral (measurableSet_singleton 0)).trans hRight, hRight, ?_⟩
  rw [flatAffineSubstitution_zero_fiber, Real.volume_Icc, sub_zero]

/-- Math Workspace anchor: h-94683bc2fd77bf0a
-/
theorem flatAffineSubstitution_first_third_calculation :
    (∫ x in (0 : ℝ)..1, (Icc (0 : ℝ) (1 / 3)).indicator (fun _ => (1 : ℝ)) (flatAffineSubstitution x) *
      deriv flatAffineSubstitution x) = 1 / 3 ∧
    (∫ y in (0 : ℝ)..1, (Icc (0 : ℝ) (1 / 3)).indicator (fun _ => (1 : ℝ)) y) = 1 / 3 ∧
    volume {x ∈ Icc (0 : ℝ) 1 | flatAffineSubstitution x ∈ Icc 0 (1 / 3)} = ENNReal.ofReal (2 / 3 : ℝ) := by
  have hRight : (∫ y in (0 : ℝ)..1, (Icc (0 : ℝ) (1 / 3)).indicator (fun _ => (1 : ℝ)) y) = 1 / 3 := by
    rw [intervalIntegral_indicator_unit_eq_length measurableSet_Icc (Icc_subset_Icc le_rfl (by norm_num)),
      Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal (by norm_num)]
  refine ⟨(flatAffineSubstitution_indicator_integral measurableSet_Icc).trans hRight, hRight, ?_⟩
  rw [flatAffineSubstitution_first_third_preimage, Real.volume_Icc, sub_zero]

end MathLibrary.Analysis
