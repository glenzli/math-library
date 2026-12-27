import MathLibrary.Analysis.MonotoneInverseMeasure.InverseSquareFatCantor
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Measure.OpenPos

namespace MathLibrary.Analysis

open Filter MeasureTheory Set
open scoped Topology

noncomputable def inverseSquareFatCantorComplement : Set ℝ := Icc 0 1 \ inverseSquareFatCantor

theorem measurableSet_inverseSquareFatCantorComplement : MeasurableSet inverseSquareFatCantorComplement :=
  measurableSet_Icc.diff isClosed_inverseSquareFatCantor.measurableSet

theorem volume_inverseSquareFatCantorComplement :
    volume inverseSquareFatCantorComplement = ENNReal.ofReal (1 / 2 : ℝ) := by
  have hFinite : volume inverseSquareFatCantor ≠ ⊤ := by
    rw [volume_inverseSquareFatCantor]
    exact ENNReal.ofReal_ne_top
  rw [inverseSquareFatCantorComplement, measure_diff inverseSquareFatCantor_subset_unitInterval
    isClosed_inverseSquareFatCantor.measurableSet.nullMeasurableSet hFinite, Real.volume_Icc,
    volume_inverseSquareFatCantor, ← ENNReal.ofReal_sub _ (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  norm_num

/-- The normalized integral of the complement indicator for the constructed set. -/
noncomputable def inverseSquareFatCantorForward (x : ℝ) : ℝ :=
  2 * ∫ t in (0 : ℝ)..x, inverseSquareFatCantorComplement.indicator (fun _ => (1 : ℝ)) t

private theorem integrable_inverseSquareFatCantorIndicator :
    Integrable (inverseSquareFatCantorComplement.indicator (fun _ => (1 : ℝ))) := by
  refine (integrable_indicator_iff measurableSet_inverseSquareFatCantorComplement).mpr ?_
  exact integrableOn_const (by rw [volume_inverseSquareFatCantorComplement]; exact ENNReal.ofReal_ne_top)

theorem inverseSquareFatCantorForward_sub {x y : ℝ} (hxy : x ≤ y) :
    inverseSquareFatCantorForward y - inverseSquareFatCantorForward x =
      2 * (volume (inverseSquareFatCantorComplement ∩ Ioc x y)).toReal := by
  rw [inverseSquareFatCantorForward, inverseSquareFatCantorForward, ← mul_sub,
    intervalIntegral.integral_interval_sub_left integrable_inverseSquareFatCantorIndicator.intervalIntegrable
      integrable_inverseSquareFatCantorIndicator.intervalIntegrable,
    intervalIntegral.integral_of_le hxy, integral_indicator_const 1 measurableSet_inverseSquareFatCantorComplement,
    smul_eq_mul, mul_one, measureReal_def,
    Measure.restrict_apply measurableSet_inverseSquareFatCantorComplement]

theorem inverseSquareFatCantorForward_zero : inverseSquareFatCantorForward 0 = 0 := by
  simp [inverseSquareFatCantorForward]

theorem inverseSquareFatCantorForward_one : inverseSquareFatCantorForward 1 = 1 := by
  have hTrim : volume (inverseSquareFatCantorComplement ∩ Ioc 0 1) =
      volume inverseSquareFatCantorComplement := by
    rw [measure_congr ((Filter.EventuallyEq.rfl : inverseSquareFatCantorComplement =ᵐ[volume]
      inverseSquareFatCantorComplement).inter Ioc_ae_eq_Icc)]
    rw [inter_eq_left.mpr (show inverseSquareFatCantorComplement ⊆ Icc 0 1 from diff_subset)]
  have h := inverseSquareFatCantorForward_sub (x := 0) (y := 1) zero_le_one
  rw [inverseSquareFatCantorForward_zero, sub_zero, hTrim, volume_inverseSquareFatCantorComplement,
    ENNReal.toReal_ofReal (by norm_num)] at h
  linarith

theorem lipschitzWith_inverseSquareFatCantorForward : LipschitzWith 2 inverseSquareFatCantorForward := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  wlog hxy : x ≤ y with hSwap
  · simpa only [dist_comm] using hSwap y x (le_of_not_ge hxy)
  have hInc := inverseSquareFatCantorForward_sub hxy
  have hNonneg : 0 ≤ inverseSquareFatCantorForward y - inverseSquareFatCantorForward x := by
    rw [hInc]
    positivity
  have hLe := ENNReal.toReal_mono (measure_Ioc_lt_top.ne : volume (Ioc x y) ≠ ⊤)
    (measure_mono (inter_subset_right : inverseSquareFatCantorComplement ∩ Ioc x y ⊆ Ioc x y))
  rw [Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr hxy)] at hLe
  rw [Real.dist_eq, abs_sub_comm (inverseSquareFatCantorForward x), abs_of_nonneg hNonneg,
    Real.dist_eq, abs_sub_comm x y, abs_of_nonneg (sub_nonneg.mpr hxy), hInc]
  exact mul_le_mul_of_nonneg_left hLe (by norm_num)

theorem absolutelyContinuousOnInterval_inverseSquareFatCantorForward :
    AbsolutelyContinuousOnInterval inverseSquareFatCantorForward 0 1 :=
  lipschitzWith_inverseSquareFatCantorForward.lipschitzOnWith.absolutelyContinuousOnInterval

theorem strictMonoOn_inverseSquareFatCantorForward :
    StrictMonoOn inverseSquareFatCantorForward (Icc 0 1) := by
  intro x hx y hy hxy
  have hOpen : IsOpen (Ioo x y \ inverseSquareFatCantor) := isOpen_Ioo.sdiff isClosed_inverseSquareFatCantor
  have hNonempty : (Ioo x y \ inverseSquareFatCantor).Nonempty := by
    by_contra hEmpty
    have hSub : Ioo x y ⊆ interior inverseSquareFatCantor :=
      interior_maximal (diff_eq_empty.mp (not_nonempty_iff_eq_empty.mp hEmpty)) isOpen_Ioo
    rw [interior_inverseSquareFatCantor] at hSub
    exact hSub (show (x + y) / 2 ∈ Ioo x y from ⟨by linarith, by linarith⟩)
  have hSub : Ioo x y \ inverseSquareFatCantor ⊆ inverseSquareFatCantorComplement ∩ Ioc x y := by
    intro z hz
    exact ⟨⟨⟨hx.1.trans hz.1.1.le, hz.1.2.le.trans hy.2⟩, hz.2⟩, hz.1.1, hz.1.2.le⟩
  have hPos := (hOpen.measure_pos volume hNonempty).trans_le (measure_mono hSub)
  have hFin : volume (inverseSquareFatCantorComplement ∩ Ioc x y) ≠ ⊤ :=
    ne_top_of_le_ne_top measure_Ioc_lt_top.ne (measure_mono inter_subset_right)
  apply sub_pos.mp
  rw [inverseSquareFatCantorForward_sub hxy.le]
  exact mul_pos two_pos (ENNReal.toReal_pos hPos.ne' hFin)

theorem bijOn_inverseSquareFatCantorForward :
    BijOn inverseSquareFatCantorForward (Icc 0 1) (Icc 0 1) := by
  have hMono := strictMonoOn_inverseSquareFatCantorForward.monotoneOn
  refine ⟨?_, strictMonoOn_inverseSquareFatCantorForward.injOn, ?_⟩
  · intro x hx
    have hLower := hMono (left_mem_Icc.mpr zero_le_one) hx hx.1
    have hUpper := hMono hx (right_mem_Icc.mpr zero_le_one) hx.2
    exact ⟨inverseSquareFatCantorForward_zero ▸ hLower, inverseSquareFatCantorForward_one ▸ hUpper⟩
  · have hRange := intermediate_value_Icc zero_le_one
      lipschitzWith_inverseSquareFatCantorForward.continuous.continuousOn
    rwa [inverseSquareFatCantorForward_zero, inverseSquareFatCantorForward_one] at hRange

theorem ae_hasDerivAt_inverseSquareFatCantorForward :
    ∀ᵐ x, HasDerivAt inverseSquareFatCantorForward
      (2 * inverseSquareFatCantorComplement.indicator (fun _ => (1 : ℝ)) x) x := by
  filter_upwards [LocallyIntegrable.ae_hasDerivAt_integral
    integrable_inverseSquareFatCantorIndicator.locallyIntegrable] with x hx
  exact (hx 0).const_mul 2

theorem hasDerivAt_inverseSquareFatCantorForward_of_mem_complement {x : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) 1 \ inverseSquareFatCantor) : HasDerivAt inverseSquareFatCantorForward 2 x := by
  have hXA : x ∈ inverseSquareFatCantorComplement := ⟨Ioo_subset_Icc_self hx.1, hx.2⟩
  have hOpen : IsOpen (Ioo (0 : ℝ) 1 \ inverseSquareFatCantor) := isOpen_Ioo.sdiff isClosed_inverseSquareFatCantor
  have hEvent : inverseSquareFatCantorComplement.indicator (fun _ => (1 : ℝ)) =ᶠ[𝓝 x] (fun _ => 1) :=
    mem_of_superset (hOpen.mem_nhds hx) fun y hy => by
      have hyA : y ∈ inverseSquareFatCantorComplement := ⟨Ioo_subset_Icc_self hy.1, hy.2⟩
      exact indicator_of_mem hyA _
  have h := intervalIntegral.integral_hasDerivAt_right
    (integrable_inverseSquareFatCantorIndicator.intervalIntegrable (a := 0) (b := x))
    integrable_inverseSquareFatCantorIndicator.aestronglyMeasurable.stronglyMeasurableAtFilter
    (continuousAt_const.congr_of_eventuallyEq hEvent)
  simpa only [indicator_of_mem hXA, mul_one] using h.const_mul (2 : ℝ)

end MathLibrary.Analysis
