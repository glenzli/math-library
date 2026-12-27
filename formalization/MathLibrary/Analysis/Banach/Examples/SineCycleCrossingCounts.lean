import MathLibrary.Analysis.Banach.BanachIndicatrix
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace MathLibrary.Analysis.SineCycleCrossingCounts

open Filter MeasureTheory Set
open scoped ENNReal Interval Real

noncomputable section

/-- One sine cycle, with parameter interval `[0, 1]`. -/
def sineCycle (t : ℝ) : ℝ := Real.sin (2 * π * t)

private def phaseFiber (y : ℝ) : Set ℝ := {x ∈ Icc 0 (2 * π) | Real.sin x = y}

private theorem sin_eq_on_first_half {x y : ℝ} (hx : x ∈ Icc 0 π)
    (hy : y ∈ Icc 0 1) (hSin : Real.sin x = y) :
    x = Real.arcsin y ∨ x = π - Real.arcsin y := by
  have hAt := Real.sin_arcsin' (show y ∈ Icc (-1 : ℝ) 1 from ⟨by linarith [hy.1], hy.2⟩)
  have hBranch := Real.arcsin_mem_Icc y
  rcases le_or_gt x (π / 2) with hLeft | hRight
  · exact Or.inl (Real.injOn_sin ⟨by linarith [hx.1, Real.pi_pos], hLeft⟩ hBranch
      (hSin.trans hAt.symm))
  · have hReflect : π - x = Real.arcsin y :=
      Real.injOn_sin ⟨by linarith [hx.2, Real.pi_pos], by linarith⟩ hBranch
        (by rw [Real.sin_pi_sub, hSin, hAt])
    exact Or.inr (by linarith)

private theorem mem_phaseFiber_reflection {x y : ℝ} :
    2 * π - x ∈ phaseFiber (-y) ↔ x ∈ phaseFiber y := by
  change (2 * π - x ∈ Icc 0 (2 * π) ∧ Real.sin (2 * π - x) = -y) ↔
    (x ∈ Icc 0 (2 * π) ∧ Real.sin x = y)
  rw [Real.sin_two_pi_sub, neg_inj]
  constructor <;> rintro ⟨⟨hLower, hUpper⟩, hSine⟩ <;>
    exact ⟨⟨by linarith, by linarith⟩, hSine⟩

private theorem phaseFiber_positive {y : ℝ} (hy : y ∈ Ioc 0 1) :
    phaseFiber y = {Real.arcsin y, π - Real.arcsin y} := by
  have hAt := Real.sin_arcsin' (show y ∈ Icc (-1 : ℝ) 1 from ⟨by linarith [hy.1], hy.2⟩)
  have hLower := Real.arcsin_nonneg.mpr hy.1.le
  have hUpper := Real.arcsin_le_pi_div_two y
  ext x
  change (x ∈ Icc 0 (2 * π) ∧ Real.sin x = y) ↔
    (x ∈ {Real.arcsin y, π - Real.arcsin y})
  simp only [mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨hx, hSine⟩
    have hxπ : x ≤ π := by
      by_contra! h
      have hReflected : 0 ≤ Real.sin (2 * π - x) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hx.2]) (by linarith)
      rw [Real.sin_two_pi_sub, hSine] at hReflected
      linarith [hy.1]
    exact sin_eq_on_first_half ⟨hx.1, hxπ⟩ ⟨hy.1.le, hy.2⟩ hSine
  · rintro (rfl | rfl)
    · exact ⟨⟨hLower, by linarith [Real.pi_pos]⟩, hAt⟩
    · exact ⟨⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩,
        by rw [Real.sin_pi_sub, hAt]⟩

private theorem phaseFiber_negative {y : ℝ} (hy : y ∈ Ico (-1) 0) :
    phaseFiber y = {2 * π - Real.arcsin (-y), π + Real.arcsin (-y)} := by
  have hOpp : -y ∈ Ioc 0 1 := ⟨by linarith [hy.2], by linarith [hy.1]⟩
  ext x
  rw [← mem_phaseFiber_reflection, phaseFiber_positive hOpp]
  simp only [mem_insert_iff, mem_singleton_iff]
  constructor <;> rintro (hLeft | hRight)
  · exact Or.inl (by linarith)
  · exact Or.inr (by linarith)
  · exact Or.inl (by linarith)
  · exact Or.inr (by linarith)

private theorem phaseFiber_zero : phaseFiber 0 = {0, π, 2 * π} := by
  ext x
  change (x ∈ Icc 0 (2 * π) ∧ Real.sin x = 0) ↔ x ∈ ({0, π, 2 * π} : Set ℝ)
  simp only [mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨hx, hSine⟩
    have hZero : (0 : ℝ) ∈ Icc 0 1 := by norm_num
    rcases le_or_gt x π with hLeft | hRight
    · have h := sin_eq_on_first_half ⟨hx.1, hLeft⟩ hZero hSine
      rw [Real.arcsin_zero, sub_zero] at h
      exact h.elim Or.inl (fun hPi => Or.inr (Or.inl hPi))
    · have hx' : 2 * π - x ∈ Icc 0 π := ⟨by linarith [hx.2], by linarith⟩
      have hSine' : Real.sin (2 * π - x) = 0 := by rw [Real.sin_two_pi_sub, hSine, neg_zero]
      have h := sin_eq_on_first_half hx' hZero hSine'
      rw [Real.arcsin_zero, sub_zero] at h
      exact Or.inr (h.elim (fun hEnd => Or.inr (by linarith))
        (fun hPi => Or.inl (by linarith)))
  · rintro (rfl | rfl | rfl)
    · exact ⟨⟨le_rfl, by linarith [Real.pi_pos]⟩, Real.sin_zero⟩
    · exact ⟨⟨Real.pi_pos.le, by linarith [Real.pi_pos]⟩, Real.sin_pi⟩
    · exact ⟨⟨by linarith [Real.pi_pos], le_rfl⟩, Real.sin_two_pi⟩

private theorem time_fiber_eq_image (y : ℝ) :
    {t ∈ Icc 0 1 | sineCycle t = y} = (fun x : ℝ => x / (2 * π)) '' phaseFiber y := by
  have hScale : 0 < 2 * π := by positivity
  ext t
  constructor
  · rintro ⟨ht, hSine⟩
    refine ⟨2 * π * t, ⟨⟨mul_nonneg hScale.le ht.1, ?_⟩, hSine⟩, ?_⟩
    · calc
        2 * π * t ≤ 2 * π * 1 := mul_le_mul_of_nonneg_left ht.2 hScale.le
        _ = 2 * π := mul_one _
    · apply (div_eq_iff hScale.ne').mpr
      ring
  · rintro ⟨x, ⟨hx, hSine⟩, rfl⟩
    refine ⟨⟨div_nonneg hx.1 hScale.le, (div_le_iff₀ hScale).mpr ?_⟩, ?_⟩
    · simpa only [one_mul] using hx.2
    · rwa [sineCycle, mul_div_cancel₀ x hScale.ne']

private theorem time_fiber_encard (y : ℝ) :
    ({t ∈ Icc 0 1 | sineCycle t = y}).encard = (phaseFiber y).encard := by
  rw [time_fiber_eq_image]
  apply Function.Injective.encard_image
  intro x z h
  have hp : 2 * π ≠ 0 := by positivity
  apply (div_eq_iff hp).mp at h
  rwa [div_mul_cancel₀ z hp] at h

/-- Zero occurs at both endpoints and at the half-period. -/
theorem fiber_zero : {t ∈ Icc 0 1 | sineCycle t = 0} = {0, 1 / 2, 1} := by
  have hHalf : π / (2 * π) = 1 / 2 := by field_simp [Real.pi_ne_zero]
  have hFull : 2 * π / (2 * π) = 1 := div_self (by positivity)
  rw [time_fiber_eq_image, phaseFiber_zero]
  simp only [image_insert_eq, image_singleton, zero_div, hHalf, hFull]

/-- Math Workspace anchor: h-c1dee4b6de404c6e
-/
theorem fiber_encard_zero : ({t ∈ Icc 0 1 | sineCycle t = 0}).encard = 3 := by
  rw [fiber_zero]
  exact encard_eq_three.mpr ⟨0, 1 / 2, 1, by norm_num, by norm_num, by norm_num, rfl⟩

/-- Math Workspace anchor: h-c1dee4b6de404c6e
-/
theorem fiber_encard_positive {y : ℝ} (hy : y ∈ Ioo 0 1) :
    ({t ∈ Icc 0 1 | sineCycle t = y}).encard = 2 := by
  rw [time_fiber_encard, phaseFiber_positive ⟨hy.1, hy.2.le⟩]
  exact encard_pair (by linarith [Real.arcsin_lt_pi_div_two.mpr hy.2])

/-- Math Workspace anchor: h-c1dee4b6de404c6e
-/
theorem fiber_encard_negative {y : ℝ} (hy : y ∈ Ioo (-1) 0) :
    ({t ∈ Icc 0 1 | sineCycle t = y}).encard = 2 := by
  rw [time_fiber_encard, phaseFiber_negative ⟨hy.1.le, hy.2⟩]
  exact encard_pair (by linarith [Real.arcsin_lt_pi_div_two.mpr (by linarith [hy.1] : -y < 1)])

theorem fiber_encard_top : ({t ∈ Icc 0 1 | sineCycle t = 1}).encard = 1 := by
  rw [time_fiber_encard, phaseFiber_positive (by norm_num : (1 : ℝ) ∈ Ioc 0 1), Real.arcsin_one,
    show π - π / 2 = π / 2 by ring]
  simp

theorem fiber_encard_bottom : ({t ∈ Icc 0 1 | sineCycle t = -1}).encard = 1 := by
  rw [time_fiber_encard, phaseFiber_negative (by norm_num : (-1 : ℝ) ∈ Ico (-1) 0),
    neg_neg, Real.arcsin_one, show 2 * π - π / 2 = π + π / 2 by ring]
  simp

theorem fiber_encard_outside {y : ℝ} (hy : y < -1 ∨ 1 < y) :
    ({t ∈ Icc 0 1 | sineCycle t = y}).encard = 0 := by
  rw [encard_eq_zero]
  refine eq_empty_iff_forall_notMem.mpr ?_
  intro t ht
  have hy' : Real.sin (2 * π * t) = y := ht.2
  rcases hy with hLow | hHigh
  · linarith [Real.neg_one_le_sin (2 * π * t)]
  · linarith [Real.sin_le_one (2 * π * t)]

/-- The level multiplicity integrates to four over all real heights. -/
theorem lintegral_multiplicity :
    (∫⁻ y : ℝ, ({t ∈ Icc 0 1 | sineCycle t = y}).encard.toENNReal) = 4 := by
  have hNull : volume ({-1, 0, 1} : Set ℝ) = 0 :=
    (((finite_singleton (1 : ℝ)).insert 0).insert (-1)).countable.measure_zero volume
  have hExceptions : ∀ᵐ y : ℝ ∂volume, y ∉ ({-1, 0, 1} : Set ℝ) :=
    measure_eq_zero_iff_ae_notMem.mp hNull
  have hAE : (fun y : ℝ => ({t ∈ Icc 0 1 | sineCycle t = y}).encard.toENNReal)
      =ᵐ[volume] (Ioo (-1 : ℝ) 1).indicator (fun _ => (2 : ℝ≥0∞)) := by
    filter_upwards [hExceptions] with y hy
    simp only [mem_insert_iff, mem_singleton_iff, not_or] at hy
    by_cases hInside : y ∈ Ioo (-1 : ℝ) 1
    · have hCount : ({t ∈ Icc 0 1 | sineCycle t = y}).encard = 2 := by
        rcases lt_or_gt_of_ne hy.2.1 with hNeg | hPos
        · exact fiber_encard_negative ⟨hInside.1, hNeg⟩
        · exact fiber_encard_positive ⟨hPos, hInside.2⟩
      simp only [hCount, indicator_of_mem hInside, ENat.toENNReal_ofNat]
    · have hOutside : y < -1 ∨ 1 < y := by
        by_contra! h
        exact hInside ⟨lt_of_le_of_ne h.1 (Ne.symm hy.1), lt_of_le_of_ne h.2 hy.2.2⟩
      simp only [fiber_encard_outside hOutside, indicator_of_notMem hInside, ENat.toENNReal_zero]
  rw [lintegral_congr_ae hAE, lintegral_indicator measurableSet_Ioo, setLIntegral_const,
    Real.volume_Ioo]
  norm_num

/-- The Banach indicatrix gives variation four from the layer counts.

Math Workspace anchor: h-c1dee4b6de404c6e
-/
theorem variation_eq_four : eVariationOn sineCycle (Icc 0 1) = 4 := by
  have hContinuous : Continuous sineCycle :=
    Real.continuous_sin.comp (continuous_const.mul continuous_id)
  exact (banach_indicatrix zero_le_one hContinuous.continuousOn).2.trans lintegral_multiplicity

/-- The ordinary derivative with respect to the original parameter. -/
theorem deriv_sineCycle (t : ℝ) :
    deriv sineCycle t = (2 * π) * Real.cos (2 * π * t) := by
  simpa only [sineCycle, mul_one, mul_comm (Real.cos (2 * π * t))] using
    (((hasDerivAt_id' t).const_mul (2 * π)).sin).deriv

private theorem integral_abs_cos_on_cycle : (∫ x in (0 : ℝ)..(2 * π), |Real.cos x|) = 4 := by
  have hIntegrable (a b : ℝ) : IntervalIntegrable (fun x : ℝ => |Real.cos x|) volume a b :=
    Real.continuous_cos.abs.intervalIntegrable a b
  have hQuarter : 0 ≤ π / 2 := Real.pi_div_two_pos.le
  have hMiddle : π / 2 ≤ π + π / 2 := by linarith [Real.pi_pos]
  have hLast : π + π / 2 ≤ 2 * π := by linarith [Real.pi_pos]
  have hSinLast : Real.sin (π + π / 2) = -1 := by
    rw [Real.sin_add_pi_div_two, Real.cos_pi]
  have hFirstIntegral : (∫ x in (0 : ℝ)..(π / 2), |Real.cos x|) = 1 := by
    calc
      _ = ∫ x in (0 : ℝ)..(π / 2), Real.cos x := by
        apply intervalIntegral.integral_congr
        intro x hx
        rw [uIcc_of_le hQuarter] at hx
        exact abs_of_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith [hx.1], hx.2⟩)
      _ = 1 := by rw [integral_cos, Real.sin_pi_div_two, Real.sin_zero, sub_zero]
  have hMiddleIntegral : (∫ x in (π / 2)..(π + π / 2), |Real.cos x|) = 2 := by
    calc
      _ = ∫ x in (π / 2)..(π + π / 2), -Real.cos x := by
        apply intervalIntegral.integral_congr
        intro x hx
        rw [uIcc_of_le hMiddle] at hx
        exact abs_of_nonpos (Real.cos_nonpos_of_pi_div_two_le_of_le hx.1 hx.2)
      _ = 2 := by
        rw [intervalIntegral.integral_neg, integral_cos, hSinLast, Real.sin_pi_div_two]
        norm_num
  have hLastIntegral : (∫ x in (π + π / 2)..(2 * π), |Real.cos x|) = 1 := by
    calc
      _ = ∫ x in (π + π / 2)..(2 * π), Real.cos x := by
        apply intervalIntegral.integral_congr
        intro x hx
        rw [uIcc_of_le hLast] at hx
        have hReflected : 2 * π - x ∈ Icc (-(π / 2)) (π / 2) :=
          ⟨by linarith [hx.2, Real.pi_pos], by linarith [hx.1]⟩
        have hCos : 0 ≤ Real.cos x := by
          rw [← Real.cos_two_pi_sub x]
          exact Real.cos_nonneg_of_mem_Icc hReflected
        exact abs_of_nonneg hCos
      _ = 1 := by rw [integral_cos, Real.sin_two_pi, hSinLast]; norm_num
  calc
    _ = (∫ x in (0 : ℝ)..(π / 2), |Real.cos x|) +
        (∫ x in (π / 2)..(π + π / 2), |Real.cos x|) +
        (∫ x in (π + π / 2)..(2 * π), |Real.cos x|) := by
      rw [intervalIntegral.integral_add_adjacent_intervals (hIntegrable 0 (π / 2))
        (hIntegrable (π / 2) (π + π / 2)),
        intervalIntegral.integral_add_adjacent_intervals (hIntegrable 0 (π + π / 2))
          (hIntegrable (π + π / 2) (2 * π))]
    _ = 4 := by rw [hFirstIntegral, hMiddleIntegral, hLastIntegral]; norm_num

/-- The absolute derivative has interval integral four.

Math Workspace anchor: h-c1dee4b6de404c6e
-/
theorem integral_abs_deriv_eq_four : (∫ t in (0 : ℝ)..1, |deriv sineCycle t|) = 4 := by
  have hScale : 0 < 2 * π := by positivity
  have hMagnitude (t : ℝ) : |deriv sineCycle t| = (2 * π) * |Real.cos (2 * π * t)| := by
    rw [deriv_sineCycle, abs_mul, abs_of_pos hScale]
  calc
    _ = (2 * π) • (∫ t in (0 : ℝ)..1, |Real.cos (2 * π * t)|) := by
      simp only [hMagnitude, smul_eq_mul, intervalIntegral.integral_const_mul]
    _ = ∫ x in (0 : ℝ)..(2 * π), |Real.cos x| := by
      simpa only [mul_zero, mul_one] using
        (intervalIntegral.smul_integral_comp_mul_left (fun x : ℝ => |Real.cos x|)
          (a := (0 : ℝ)) (b := (1 : ℝ)) (2 * π))
    _ = 4 := integral_abs_cos_on_cycle

end
end MathLibrary.Analysis.SineCycleCrossingCounts
