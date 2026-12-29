import MathLibrary.InformationTheory.RateDistortion.VectorGaussian.WaterLevel.BudgetCalculus
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin

/-!
# Two explicit budgets for the spectrum (9, 4, 1)
-/

open scoped BigOperators NNReal
open Set

namespace MathLibrary.InformationTheory.RateDistortion.VectorGaussian

noncomputable section

def varianceNineFourOne : Fin 3 → ℝ := ![9, 4, 1]

private theorem variance_at_zero : varianceNineFourOne 0 = 9 := rfl
private theorem variance_at_one : varianceNineFourOne 1 = 4 := rfl
private theorem variance_at_two : varianceNineFourOne 2 = 1 := rfl

def allocatedResidual {ι : Type*} [Fintype ι] [Nonempty ι]
    (spectrum : ι → ℝ) (D : ℝ) (i : ι) : ℝ :=
  min (spectrum i) (waterLevel spectrum D)

private theorem varianceNineFourOne_nonneg (i : Fin 3) : 0 ≤ varianceNineFourOne i := by
  fin_cases i <;> norm_num [varianceNineFourOne]

private theorem waterLevel_five : waterLevel varianceNineFourOne 5 = 2 := by
  apply waterLevel_eq_of_fill _ varianceNineFourOne_nonneg
  · norm_num [totalVariance,Fin.sum_univ_three,variance_at_zero,variance_at_one,variance_at_two]
  · norm_num
  · norm_num [waterFill,Fin.sum_univ_three,variance_at_zero,variance_at_one,variance_at_two,min_def]

private theorem waterLevel_ten : waterLevel varianceNineFourOne 10 = 5 := by
  apply waterLevel_eq_of_fill _ varianceNineFourOne_nonneg
  · norm_num [totalVariance,Fin.sum_univ_three,variance_at_zero,variance_at_one,variance_at_two]
  · norm_num
  · norm_num [waterFill,Fin.sum_univ_three,variance_at_zero,variance_at_one,variance_at_two,min_def]

private theorem budgetRate_five : budgetRate varianceNineFourOne 5 = Real.log 3 := by
  rw [budgetRate,waterLevel_five]
  norm_num [levelRate,Fin.sum_univ_three,variance_at_zero,variance_at_one,variance_at_two]
  have h₉ : 0 ≤ Real.log (9/2:ℝ) := Real.log_nonneg (by norm_num)
  have h₂ : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have h₁ : Real.log (1/2:ℝ) ≤ 0 := Real.log_nonpos (by norm_num) (by norm_num)
  have hsum : Real.log (9/2:ℝ)+Real.log 2 = 2*Real.log 3 := by
    rw [← Real.log_mul (by norm_num : (9/2:ℝ) ≠ 0) (by norm_num : (2:ℝ) ≠ 0),
      show (9/2:ℝ)*2 = 3^2 by norm_num, Real.log_pow]
    norm_num
  rw [max_eq_right h₉,max_eq_right h₂,max_eq_left h₁]
  linarith only [hsum]

private theorem budgetRate_ten : budgetRate varianceNineFourOne 10 = Real.log (9/5:ℝ)/2 := by
  rw [budgetRate,waterLevel_ten]
  norm_num [levelRate,Fin.sum_univ_three,variance_at_zero,variance_at_one,variance_at_two]
  have h₉ : 0 ≤ Real.log (9/5:ℝ) := Real.log_nonneg (by norm_num)
  have h₄ : Real.log (4/5:ℝ) ≤ 0 := Real.log_nonpos (by norm_num) (by norm_num)
  have h₁ : Real.log (1/5:ℝ) ≤ 0 := Real.log_nonpos (by norm_num) (by norm_num)
  simp only [max_eq_right h₉,max_eq_left h₄,max_eq_left h₁,zero_div,add_zero]

/-- Math Workspace anchor: #h-57438ee91cf90cc9

The water levels, residual allocations and rates for both budgets in the
textbook's spectrum (9, 4, 1). -/
theorem waterLevel_exercise_16_1 :
    waterLevel varianceNineFourOne 5 = 2 ∧
      waterLevel varianceNineFourOne 10 = 5 ∧
      (1 < waterLevel varianceNineFourOne 5 ∧ waterLevel varianceNineFourOne 5 < 4) ∧
      (4 < waterLevel varianceNineFourOne 10 ∧ waterLevel varianceNineFourOne 10 < 9) ∧
      allocatedResidual varianceNineFourOne 5 = ![2,2,1] ∧
      allocatedResidual varianceNineFourOne 10 = ![5,4,1] ∧
      budgetRate varianceNineFourOne 5 = Real.log 3 ∧
      budgetRate varianceNineFourOne 10 = Real.log (9/5:ℝ)/2 := by
  refine ⟨waterLevel_five,waterLevel_ten,by rw [waterLevel_five]; norm_num,
    by rw [waterLevel_ten]; norm_num,?_,?_,budgetRate_five,budgetRate_ten⟩
  · funext i
    rw [allocatedResidual,waterLevel_five]
    fin_cases i <;> norm_num [varianceNineFourOne,min_def]
  · funext i
    rw [allocatedResidual,waterLevel_ten]
    fin_cases i <;> norm_num [varianceNineFourOne,min_def]

end

end MathLibrary.InformationTheory.RateDistortion.VectorGaussian
