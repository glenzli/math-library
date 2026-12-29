import MathLibrary.GeometricMeasureTheory.AtomicFlatUnitSegment.RealLineSegmentCurrent
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # The actual cumulative signed measure of the long-interval example -/

open MeasureTheory Set
open scoped ENNReal

namespace MathLibrary.GeometricMeasureTheory

/-- Unit atoms at 0 and 9, with negative unit atoms at 19/2 and 20. -/
noncomputable def longIntervalAtomicSource : SignedMeasure ℝ :=
  (realLineDiracSignedMeasure 0 + realLineDiracSignedMeasure 9) -
    (realLineDiracSignedMeasure (19 / 2) + realLineDiracSignedMeasure 20)

noncomputable def longIntervalAtomicCumulative (t : ℝ) : ℝ :=
  longIntervalAtomicSource (Iic t)

private theorem point_signed_measure_Iic (x t : ℝ) :
    realLineDiracSignedMeasure x (Iic t) = if x ≤ t then 1 else 0 := by
  rw [realLineDiracSignedMeasure, Measure.toSignedMeasure_apply_measurable measurableSet_Iic]
  by_cases h : x ≤ t <;> simp [Measure.real, h]

theorem long_interval_atomic_cumulative_eq_steps (t : ℝ) :
    longIntervalAtomicCumulative t =
      (if 0 ≤ t then 1 else 0) + (if 9 ≤ t then 1 else 0) -
      ((if 19 / 2 ≤ t then 1 else 0) + (if 20 ≤ t then 1 else 0)) := by
  simp only [longIntervalAtomicCumulative, longIntervalAtomicSource, VectorMeasure.sub_apply,
    VectorMeasure.add_apply, point_signed_measure_Iic]

private noncomputable def longIntervalCumulativeSteps (t : ℝ) : ℝ :=
  (Ico (0 : ℝ) 9).indicator (fun _ => 1) t +
    (Ico (9 : ℝ) (19 / 2)).indicator (fun _ => 2) t +
    (Ico (19 / 2 : ℝ) 20).indicator (fun _ => 1) t

private theorem abs_long_interval_atomic_cumulative (t : ℝ) :
    |longIntervalAtomicCumulative t| = longIntervalCumulativeSteps t := by
  rw [long_interval_atomic_cumulative_eq_steps]
  unfold longIntervalCumulativeSteps
  by_cases h0 : t < 0
  · have h9 : ¬ (9 : ℝ) ≤ t := by linarith
    have hHalf : ¬ (19 / 2 : ℝ) ≤ t := by linarith
    have h20 : ¬ (20 : ℝ) ≤ t := by linarith
    simp [Set.mem_Ico, h0.not_ge, h9, hHalf, h20]
  · have hPos : 0 ≤ t := le_of_not_gt h0
    by_cases h9 : t < 9
    · have hHalf : ¬ (19 / 2 : ℝ) ≤ t := by linarith
      have h20 : ¬ (20 : ℝ) ≤ t := by linarith
      simp [Set.mem_Ico, hPos, h9, h9.not_ge, hHalf, h20]
    · have hNine : 9 ≤ t := le_of_not_gt h9
      by_cases hHalf : t < 19 / 2
      · have h20 : ¬ (20 : ℝ) ≤ t := by linarith
        norm_num [Set.indicator_apply, Set.mem_Ico, hPos, h9, hNine, hHalf, hHalf.not_ge, h20]
      · have hNineteen : 19 / 2 ≤ t := le_of_not_gt hHalf
        by_cases h20 : t < 20
        · norm_num [Set.indicator_apply, Set.mem_Ico, hPos, h9, hNine, hHalf, hNineteen, h20, h20.not_ge]
        · norm_num [Set.indicator_apply, Set.mem_Ico, hPos, h9, hNine, hHalf, hNineteen, h20, le_of_not_gt h20]

private theorem real_Ico_indicator_const_integrable (a b c : ℝ) :
    Integrable ((Ico a b).indicator (fun _ => c)) volume :=
  (integrableOn_const (by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top)).integrable_indicator measurableSet_Ico

/-- The cumulative area uses all three gaps. -/
theorem long_interval_atomic_cumulative_integral :
    (∫ t : ℝ, |longIntervalAtomicCumulative t|) = 41 / 2 := by
  simp_rw [abs_long_interval_atomic_cumulative]
  unfold longIntervalCumulativeSteps
  have hFirst := real_Ico_indicator_const_integrable 0 9 1
  have hMiddle := real_Ico_indicator_const_integrable 9 (19 / 2) 2
  have hLast := real_Ico_indicator_const_integrable (19 / 2) 20 1
  have hFirstMiddle : Integrable (fun t : ℝ => (Ico (0 : ℝ) 9).indicator (fun _ => (1 : ℝ)) t +
      (Ico (9 : ℝ) (19 / 2)).indicator (fun _ => (2 : ℝ)) t) volume := hFirst.add hMiddle
  rw [integral_add hFirstMiddle hLast, integral_add hFirst hMiddle]
  simp only [integral_indicator_const _ measurableSet_Ico, smul_eq_mul]
  rw [Real.volume_real_Ico_of_le (by norm_num : (0 : ℝ) ≤ 9),
    Real.volume_real_Ico_of_le (by norm_num : (9 : ℝ) ≤ 19 / 2),
    Real.volume_real_Ico_of_le (by norm_num : (19 / 2 : ℝ) ≤ 20)]
  norm_num

end MathLibrary.GeometricMeasureTheory
