import MathLibrary.GeometricMeasureTheory.FractionalIntervalPerimeter.FractionalIntervalKernel
import MathLibrary.GeometricMeasureTheory.FractionalIntervalPerimeter.FractionalIntervalLocal
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! # Fractional perimeter of a real interval -/

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology

namespace MathLibrary.GeometricMeasureTheory

/-- The fractional perimeter is the double integral across the two sides of a set. -/
def realFractionalPerimeter (s : ℝ) (E : Set ℝ) : ℝ≥0∞ :=
  ∫⁻ x in E, ∫⁻ y in Eᶜ, fractional_interval_kernel s x y

private theorem interval_integral_left_power {L s : ℝ} (hL : 0 < L) (hs : 0 < s)
    (hsOne : s < 1) :
    (∫⁻ x in Ioo (0 : ℝ) L, ENNReal.ofReal (x ^ (-s) / s)) =
      ENNReal.ofReal (L ^ (1 - s) / (s * (1 - s))) := by
  have hsPow : -1 < -s := by linarith
  have hInt : IntegrableOn (fun x : ℝ => x ^ (-s) / s) (Ioc 0 L) :=
    ((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := L) hsPow).1).div_const s
  have hNonnegative : 0 ≤ᵐ[volume.restrict (Ioc (0 : ℝ) L)] (fun x : ℝ => x ^ (-s) / s) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact div_nonneg (Real.rpow_nonneg (mem_Ioc.mp hx).1.le _) hs.le
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← ofReal_integral_eq_lintegral_ofReal hInt hNonnegative,
    ← intervalIntegral.integral_of_le hL.le, intervalIntegral.integral_div,
    integral_rpow (Or.inl hsPow), show -s + 1 = 1 - s by ring,
    Real.zero_rpow (sub_ne_zero.mpr hsOne.ne'), sub_zero]
  congr 1
  rw [div_div, mul_comm (1 - s) s]

private theorem interval_integral_right_power {L s : ℝ} (hL : 0 < L) (hs : 0 < s)
    (hsOne : s < 1) :
    (∫⁻ x in Ioo (0 : ℝ) L, ENNReal.ofReal ((L - x) ^ (-s) / s)) =
      ENNReal.ofReal (L ^ (1 - s) / (s * (1 - s))) := by
  have hPreserving : MeasurePreserving (fun x : ℝ => L - x) volume volume := by
    simpa only [Function.comp_def, sub_eq_add_neg] using
      (measurePreserving_add_left (volume : Measure ℝ) L).comp (Measure.measurePreserving_neg volume)
  have hPreimage : (fun x : ℝ => L - x) ⁻¹' Ioo 0 L = Ioo 0 L := by
    ext x
    simp only [mem_preimage, mem_Ioo]
    constructor
    · intro h
      exact ⟨by linarith [h.2], by linarith [h.1]⟩
    · intro h
      exact ⟨by linarith [h.2], by linarith [h.1]⟩
  have hMeasurable : Measurable fun x : ℝ => ENNReal.ofReal (x ^ (-s) / s) := by fun_prop
  have hReflection := hPreserving.setLIntegral_comp_preimage
    (measurableSet_Ioo (a := (0 : ℝ)) (b := L)) hMeasurable
  rwa [hPreimage, interval_integral_left_power hL hs hsOne] at hReflection

/-- The source's direct computation of the positive, finite fractional
perimeter for the open interval `(0,L)`.

Math Workspace anchor: h-66b266e0a8e17728
-/
theorem real_fractional_perimeter_interval {L s : ℝ} (hL : 0 < L) (hs : 0 < s)
    (hsOne : s < 1) :
    realFractionalPerimeter s (Ioo 0 L) =
      ENNReal.ofReal (2 * L ^ (1 - s) / (s * (1 - s))) := by
  let left (x : ℝ) := ENNReal.ofReal (x ^ (-s) / s)
  let right (x : ℝ) := ENNReal.ofReal ((L - x) ^ (-s) / s)
  have hLeft : Measurable left := by fun_prop
  calc
    _ = ∫⁻ x in Ioo (0 : ℝ) L, left x + right x := by
      refine setLIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
      rw [fractional_interval_kernel_outside hs hx]
      exact ENNReal.ofReal_add (div_nonneg (Real.rpow_nonneg hx.1.le _) hs.le)
        (div_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hx.2.le) _) hs.le)
    _ = (∫⁻ x in Ioo (0 : ℝ) L, left x) + (∫⁻ x in Ioo (0 : ℝ) L, right x) :=
      lintegral_add_left hLeft right
    _ = _ := by
      dsimp only [left, right]
      rw [interval_integral_left_power hL hs hsOne, interval_integral_right_power hL hs hsOne]
      have hNonnegative : 0 ≤ L ^ (1 - s) / (s * (1 - s)) :=
        div_nonneg (Real.rpow_nonneg hL.le _) (mul_nonneg hs.le (sub_nonneg.mpr hsOne.le))
      rw [← ENNReal.ofReal_add hNonnegative hNonnegative]
      congr 1
      ring

/-- The zero-dimensional unit ball has volume one for actual Euclidean volume. -/
theorem interval_zero_dimensional_unit_ball_volume :
    volume (ball (0 : EuclideanSpace ℝ (Fin 0)) 1) = 1 := by
  rw [volume_euclideanSpace_eq_dirac, Measure.dirac_apply' _ measurableSet_ball]
  simp

/-- The scaled fractional perimeter converges from below to the one-dimensional
normalization constant times the actual classical perimeter.

Math Workspace anchor: h-66b266e0a8e17728
-/
theorem tendsto_scaled_interval_fractional_perimeter {L : ℝ} (hL : 0 < L) :
    Tendsto (fun s : ℝ => (1 - s) * (realFractionalPerimeter s (Ioo 0 L)).toReal) (𝓝[<] 1)
      (𝓝 ((volume (ball (0 : EuclideanSpace ℝ (Fin 0)) 1)).toReal *
        (realTestPerimeter (Ioo 0 L)).toReal)) := by
  rw [interval_zero_dimensional_unit_ball_volume, real_test_perimeter_interval hL]
  have hContinuous : ContinuousAt (fun s : ℝ => (2 : ℝ) * L ^ (1 - s) / s) 1 := by
    have hExponent : ContinuousAt (fun s : ℝ => 1 - s) 1 := continuousAt_const.sub continuousAt_id
    have hPower := (Real.continuousAt_const_rpow hL.ne').comp hExponent
    exact (continuousAt_const.mul hPower).div continuousAt_id one_ne_zero
  have hLimit : Tendsto (fun s : ℝ => (2 : ℝ) * L ^ (1 - s) / s) (𝓝[<] 1) (𝓝 (2 : ℝ)) := by
    simpa using hContinuous.tendsto.mono_left nhdsWithin_le_nhds
  have hTarget : (𝓝 ((1 : ℝ≥0∞).toReal * (2 : ℝ≥0∞).toReal)) = 𝓝 (2 : ℝ) := by simp
  rw [hTarget]
  refine hLimit.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with s hs
  rw [real_fractional_perimeter_interval hL hs.1 hs.2,
    ENNReal.toReal_ofReal (div_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg hL.le _))
      (mul_nonneg hs.1.le (sub_nonneg.mpr hs.2.le)))]
  field_simp [hs.1.ne', (sub_pos.mpr hs.2).ne']

end MathLibrary.GeometricMeasureTheory
