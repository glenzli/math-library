import MathLibrary.InformationTheory.ChannelCoding.ParallelGaussian.PowerAllocation.Allocation
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FinCases

/-!
# Evaluating the optimal power-allocation formula in concrete examples
-/

open scoped BigOperators
open Classical
open MathLibrary.InformationTheory.ChannelCoding

namespace MathLibrary.InformationTheory.ChannelCoding.ParallelGaussian

noncomputable section

theorem filledRate_eq_log_product {ι : Type*} [Fintype ι] [Nonempty ι]
    (noise : ι → ℝ) (hN : ∀ i, 0 < noise i) (P : ℝ) :
    filledRate noise P = Real.log (∏ i, max (noise i) (powerWaterLevel noise P) / noise i) / 2 := by
  rw [filledRate_as_waterLevel noise hN, ← Finset.sum_div, Real.log_prod]
  intro i _
  exact (div_pos ((hN i).trans_le (le_max_left _ _)) (hN i)).ne'

def threeNoise : Fin 3 → ℝ := ![1, 4, 10]

@[simp] private theorem threeNoise_at_zero : threeNoise 0 = 1 := rfl
@[simp] private theorem threeNoise_at_one : threeNoise 1 = 4 := rfl
@[simp] private theorem threeNoise_at_two : threeNoise 2 = 10 := rfl

private theorem threeNoise_pos (i : Fin 3) : 0 < threeNoise i := by
  fin_cases i <;> norm_num [threeNoise]

private theorem threeNoise_level_eight : powerWaterLevel threeNoise 8 = 13/2 := by
  apply powerWaterLevel_eq_of_fill threeNoise (by norm_num)
  · exact (minNoise_le threeNoise 0).trans (by norm_num [threeNoise])
  · norm_num [fillPower, Fin.sum_univ_three, powerAbove, max_def]

private theorem threeNoise_level_eighteen : powerWaterLevel threeNoise 18 = 11 := by
  apply powerWaterLevel_eq_of_fill threeNoise (by norm_num)
  · exact (minNoise_le threeNoise 0).trans (by norm_num [threeNoise])
  · norm_num [fillPower, Fin.sum_univ_three, powerAbove, max_def]

private theorem threeNoise_level_fifteen : powerWaterLevel threeNoise 15 = 10 := by
  apply powerWaterLevel_eq_of_fill threeNoise (by norm_num)
  · exact (minNoise_le threeNoise 0).trans (by norm_num [threeNoise])
  · norm_num [fillPower, Fin.sum_univ_three, powerAbove, max_def]

theorem threeNoise_third_active_iff {P : ℝ} (hP : 0 ≤ P) :
    0 < optimalPower threeNoise P 2 ↔ 15 < P := by
  rw [optimalPower, powerAbove, lt_max_iff]
  simp only [lt_irrefl, or_false, sub_pos, threeNoise_at_two, ← threeNoise_level_fifteen]
  constructor
  · intro h
    by_contra! hu
    exact (not_lt_of_ge (powerWaterLevel_monotoneOn threeNoise hP (by norm_num) hu)) h
  · exact powerWaterLevel_strict threeNoise (by norm_num)

/-- Math Workspace anchor: #h-e8e9779252946d81

The allocations, optimal values and third-channel threshold of Exercise
18.1, evaluated for the objective in (18.1). -/
theorem parallel_three_noise_exercise_18_1 :
    powerWaterLevel threeNoise 8 = 13/2 ∧ optimalPower threeNoise 8 = ![11/2, 5/2, 0] ∧
    filledRate threeNoise 8 = Real.log (169/16)/2 ∧
    powerWaterLevel threeNoise 18 = 11 ∧ optimalPower threeNoise 18 = ![10, 7, 1] ∧
    filledRate threeNoise 18 = Real.log (1331/40)/2 ∧
    ∀ P, 0 ≤ P → (0 < optimalPower threeNoise P 2 ↔ 15 < P) := by
  refine ⟨threeNoise_level_eight, ?_, ?_, threeNoise_level_eighteen, ?_, ?_,
    fun _ => threeNoise_third_active_iff⟩
  · funext i
    rw [optimalPower, threeNoise_level_eight]
    fin_cases i <;> norm_num [threeNoise, powerAbove, max_def]
  · rw [filledRate_eq_log_product threeNoise threeNoise_pos, threeNoise_level_eight]
    norm_num [Fin.prod_univ_three, max_def]
  · funext i
    rw [optimalPower, threeNoise_level_eighteen]
    fin_cases i <;> norm_num [threeNoise, powerAbove, max_def]
  · rw [filledRate_eq_log_product threeNoise threeNoise_pos, threeNoise_level_eighteen]
    norm_num [Fin.prod_univ_three, max_def]

variable {ι : Type*} [Fintype ι] [Nonempty ι]

theorem equalNoise_waterLevel (N : ℝ) {P : ℝ} (hP : 0 ≤ P) :
    powerWaterLevel (fun _ : ι => N) P = N + P / (Fintype.card ι : ℝ) := by
  have hCard : 0 < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have h := div_nonneg hP hCard.le
  obtain ⟨i,hi⟩ := exists_noise_eq_minNoise (fun _ : ι => N)
  apply powerWaterLevel_eq_of_fill _ hP
  · rw [hi]
    exact le_add_of_nonneg_right h
  · simp only [fillPower, powerAbove, add_sub_cancel_left, max_eq_left h, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
    field_simp [hCard.ne']

theorem equalNoise_allocation (N : ℝ) {P : ℝ} (hP : 0 ≤ P) (i : ι) :
    optimalPower (fun _ : ι => N) P i = P / (Fintype.card ι : ℝ) := by
  have hCard : 0 < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [optimalPower, equalNoise_waterLevel N hP, powerAbove, add_sub_cancel_left,
    max_eq_left (div_nonneg hP hCard.le)]

/-- Math Workspace anchor: #h-c3a79ebabb369e29

Identical noise variances give a common allocation at all nonnegative
budgets and the closed form of the objective in Exercise 18.2. -/
theorem parallel_equal_noise_exercise_18_2 (N P : ℝ) (hN : 0 < N) (hP : 0 ≤ P) :
    powerWaterLevel (fun _ : ι => N) P = N + P / (Fintype.card ι : ℝ) ∧
    (∀ i : ι, optimalPower (fun _ : ι => N) P i = P / (Fintype.card ι : ℝ)) ∧
    (P > 0 → ∀ i : ι, 0 < optimalPower (fun _ : ι => N) P i) ∧
    filledRate (fun _ : ι => N) P =
      ((Fintype.card ι : ℝ) / 2) * Real.log (1 + P/((Fintype.card ι : ℝ) * N)) := by
  have hCard : 0 < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  refine ⟨equalNoise_waterLevel N hP, equalNoise_allocation N hP, ?_, ?_⟩
  · intro h i
    rw [equalNoise_allocation N hP i]
    exact div_pos h hCard
  · unfold filledRate allocationRate channelRate
    have hfrac : (P / (Fintype.card ι : ℝ)) / N = P / ((Fintype.card ι : ℝ) * N) := by
      field_simp [hCard.ne', hN.ne']
    simp_rw [equalNoise_allocation N hP, hfrac]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring

end

end MathLibrary.InformationTheory.ChannelCoding.ParallelGaussian
