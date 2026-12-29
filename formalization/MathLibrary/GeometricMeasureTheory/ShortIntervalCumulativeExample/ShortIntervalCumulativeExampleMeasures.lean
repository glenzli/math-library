import MathLibrary.GeometricMeasureTheory.FractionalPolarVariation.BVSignedTestIntegral

/-! # The actual two signed measures in Example 35.3 -/

noncomputable section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace MathLibrary.GeometricMeasureTheory

/-- The half units at zero and two and the negative full unit at one. -/
def shortCumulativeExampleSource : SignedMeasure ℝ :=
  ((1 / 2 : ℝ≥0) • (Measure.dirac (0 : ℝ) + Measure.dirac 2)).toSignedMeasure -
    (Measure.dirac (1 : ℝ)).toSignedMeasure

/-- The opposite unit atoms a distance ten apart. -/
def longCumulativeExampleSource : SignedMeasure ℝ :=
  (Measure.dirac (0 : ℝ)).toSignedMeasure - (Measure.dirac (10 : ℝ)).toSignedMeasure

theorem short_cumulative_example_jordan_parts :
    shortCumulativeExampleSource.toJordanDecomposition.posPart =
      (1 / 2 : ℝ≥0) • (Measure.dirac 0 + Measure.dirac 2) ∧
    shortCumulativeExampleSource.toJordanDecomposition.negPart = Measure.dirac 1 := by
  have hSing : ((1 / 2 : ℝ≥0) • (Measure.dirac (0 : ℝ) + Measure.dirac 2)) ⟂ₘ Measure.dirac 1 := by
    refine ⟨{1}, MeasurableSet.singleton 1, ?_, ?_⟩ <;>
      norm_num [Measure.smul_apply, Measure.add_apply, Measure.dirac_apply, Set.indicator]
  let j : JordanDecomposition ℝ := ⟨(1 / 2 : ℝ≥0) • (Measure.dirac 0 + Measure.dirac 2), Measure.dirac 1, hSing⟩
  have hj : shortCumulativeExampleSource.toJordanDecomposition = j :=
    SignedMeasure.toJordanDecomposition_eq (show shortCumulativeExampleSource = j.toSignedMeasure from rfl)
  rw [hj]
  exact ⟨rfl, rfl⟩

theorem long_cumulative_example_jordan_parts :
    longCumulativeExampleSource.toJordanDecomposition.posPart = Measure.dirac 0 ∧
      longCumulativeExampleSource.toJordanDecomposition.negPart = Measure.dirac 10 := by
  have hSing : Measure.dirac (0 : ℝ) ⟂ₘ Measure.dirac (10 : ℝ) := by
    refine ⟨{10}, MeasurableSet.singleton 10, ?_, ?_⟩ <;> norm_num [Measure.dirac_apply, Set.indicator]
  let j : JordanDecomposition ℝ := ⟨Measure.dirac 0, Measure.dirac 10, hSing⟩
  have hj : longCumulativeExampleSource.toJordanDecomposition = j :=
    SignedMeasure.toJordanDecomposition_eq (show longCumulativeExampleSource = j.toSignedMeasure from rfl)
  rw [hj]
  exact ⟨rfl, rfl⟩

theorem short_cumulative_example_carrier :
    shortCumulativeExampleSource.totalVariation (Icc (0 : ℝ) 2)ᶜ = 0 := by
  obtain ⟨hp, hn⟩ := short_cumulative_example_jordan_parts
  rw [SignedMeasure.totalVariation, hp, hn]
  norm_num [Measure.add_apply, Measure.smul_apply, Measure.dirac_apply, Set.indicator, Set.mem_Icc]

theorem long_cumulative_example_carrier :
    longCumulativeExampleSource.totalVariation (Icc (0 : ℝ) 10)ᶜ = 0 := by
  obtain ⟨hp, hn⟩ := long_cumulative_example_jordan_parts
  rw [SignedMeasure.totalVariation, hp, hn]
  norm_num [Measure.add_apply, Measure.dirac_apply, Set.indicator, Set.mem_Icc]

theorem short_cumulative_example_zero_total : shortCumulativeExampleSource univ = 0 := by
  rw [shortCumulativeExampleSource, Measure.toSignedMeasure_sub_apply MeasurableSet.univ,
    measureReal_nnreal_smul_apply, measureReal_add_apply]
  norm_num [Measure.real]

theorem long_cumulative_example_zero_total : longCumulativeExampleSource univ = 0 := by
  rw [longCumulativeExampleSource, Measure.toSignedMeasure_sub_apply MeasurableSet.univ]
  norm_num [Measure.real]

theorem short_cumulative_example_mass : shortCumulativeExampleSource.totalVariation univ = 2 := by
  obtain ⟨hp, hn⟩ := short_cumulative_example_jordan_parts
  rw [SignedMeasure.totalVariation, hp, hn, Measure.add_apply, Measure.smul_apply, Measure.add_apply]
  norm_num [ENNReal.smul_def, smul_eq_mul]
  rw [ENNReal.inv_mul_cancel (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by simp)]
  norm_num

theorem long_cumulative_example_mass : longCumulativeExampleSource.totalVariation univ = 2 := by
  obtain ⟨hp, hn⟩ := long_cumulative_example_jordan_parts
  rw [SignedMeasure.totalVariation, hp, hn, Measure.add_apply]
  norm_num

theorem short_cumulative_example_test_integral (φ : ℝ → ℝ) :
    bvSignedTestIntegral shortCumulativeExampleSource φ = (1 / 2) * φ 0 + (1 / 2) * φ 2 - φ 1 := by
  obtain ⟨hp, hn⟩ := short_cumulative_example_jordan_parts
  rw [bvSignedTestIntegral, hp, hn, integral_smul_nnreal_measure,
    integral_add_measure (integrable_dirac (by finiteness)) (integrable_dirac (by finiteness))]
  simp only [integral_dirac, NNReal.smul_def, smul_eq_mul]
  push_cast
  ring

theorem long_cumulative_example_test_integral (φ : ℝ → ℝ) :
    bvSignedTestIntegral longCumulativeExampleSource φ = φ 0 - φ 10 := by
  obtain ⟨hp, hn⟩ := long_cumulative_example_jordan_parts
  rw [bvSignedTestIntegral, hp, hn]
  simp only [integral_dirac]

end MathLibrary.GeometricMeasureTheory
