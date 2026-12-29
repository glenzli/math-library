import MathLibrary.GeometricMeasureTheory.ShortIntervalCumulativeExample.ShortIntervalCumulativeExampleMeasures
import MathLibrary.GeometricMeasureTheory.ShortIntervalCumulativeFlatNorm.RealCumulativeMeasureCore

/-! # The actual absolute cumulative integrals in Example 35.3 -/

noncomputable section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace MathLibrary.GeometricMeasureTheory

private theorem dirac_real_closed_left_halfLine (a t : ℝ) :
    (Measure.dirac a).real (Iic t) = if a ≤ t then 1 else 0 := by
  by_cases h : a ≤ t <;> simp [Measure.real, Set.indicator, h]

/-- The signed cumulative values of the short source, including all atom locations. -/
theorem short_cumulative_example_cumulative (t : ℝ) :
    realSignedCumulative shortCumulativeExampleSource t =
      if t < 0 then 0 else if t < 1 then 1 / 2 else if t < 2 then -(1 / 2) else 0 := by
  obtain ⟨hp, hn⟩ := short_cumulative_example_jordan_parts
  rw [real_signed_cumulative_eq_jordan, hp, hn, measureReal_nnreal_smul_apply, measureReal_add_apply]
  simp only [dirac_real_closed_left_halfLine, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
  by_cases h₀ : t < 0
  · have h₁ : ¬(1 : ℝ) ≤ t := by linarith
    have h₂ : ¬(2 : ℝ) ≤ t := by linarith
    norm_num [h₀, not_le_of_gt h₀, h₁, h₂]
  have h₀' : 0 ≤ t := le_of_not_gt h₀
  by_cases h₁ : t < 1
  · have h₂ : ¬(2 : ℝ) ≤ t := by linarith
    norm_num [h₀, h₀', h₁, not_le_of_gt h₁, h₂]
  have h₁' : 1 ≤ t := le_of_not_gt h₁
  by_cases h₂ : t < 2
  · norm_num [h₀, h₀', h₁, h₁', h₂, not_le_of_gt h₂]
  · norm_num [h₀, h₀', h₁, h₁', h₂, le_of_not_gt h₂]

theorem short_cumulative_example_abs_indicator (t : ℝ) :
    |realSignedCumulative shortCumulativeExampleSource t| =
      (Ico (0 : ℝ) 2).indicator (fun _ => (1 / 2 : ℝ)) t := by
  rw [short_cumulative_example_cumulative]
  by_cases h₀ : t < 0
  · simp [h₀, Set.indicator, Set.mem_Ico, not_le_of_gt h₀]
  have h₀' : 0 ≤ t := le_of_not_gt h₀
  by_cases h₁ : t < 1
  · have h₂ : t < 2 := by linarith
    norm_num [h₀, h₀', h₁, h₂, Set.indicator, Set.mem_Ico]
  by_cases h₂ : t < 2 <;> norm_num [h₀, h₀', h₁, h₂, Set.indicator, Set.mem_Ico]

/-- The signed cumulative function of the long source is the real step of height one. -/
theorem long_cumulative_example_cumulative (t : ℝ) :
    realSignedCumulative longCumulativeExampleSource t =
      (Ico (0 : ℝ) 10).indicator (fun _ => (1 : ℝ)) t := by
  obtain ⟨hp, hn⟩ := long_cumulative_example_jordan_parts
  simp only [real_signed_cumulative_eq_jordan, hp, hn, dirac_real_closed_left_halfLine]
  by_cases h₀ : 0 ≤ t
  · by_cases h₁₀ : t < 10
    · norm_num [h₀, h₁₀, not_le_of_gt h₁₀, Set.indicator, Set.mem_Ico]
    · norm_num [h₀, h₁₀, le_of_not_gt h₁₀, Set.indicator, Set.mem_Ico]
  · have h₁₀ : ¬(10 : ℝ) ≤ t := by linarith
    norm_num [h₀, h₁₀, Set.indicator, Set.mem_Ico]

/-- The actual absolute cumulative integral of the short signed source. -/
theorem short_cumulative_example_abs_integral :
    (∫ t, |realSignedCumulative shortCumulativeExampleSource t|) = 1 := by
  simp_rw [short_cumulative_example_abs_indicator]
  rw [integral_indicator measurableSet_Ico, setIntegral_const, Real.volume_real_Ico]
  norm_num [smul_eq_mul]

/-- The actual absolute cumulative integral of the long signed source. -/
theorem long_cumulative_example_abs_integral :
    (∫ t, |realSignedCumulative longCumulativeExampleSource t|) = 10 := by
  have h (t : ℝ) : |realSignedCumulative longCumulativeExampleSource t| =
      (Ico (0 : ℝ) 10).indicator (fun _ => (1 : ℝ)) t := by
    rw [long_cumulative_example_cumulative]
    by_cases ht : t ∈ Ico (0 : ℝ) 10 <;> simp [ht]
  simp_rw [h]
  rw [integral_indicator measurableSet_Ico, setIntegral_const, Real.volume_real_Ico]
  norm_num [smul_eq_mul]

end MathLibrary.GeometricMeasureTheory
