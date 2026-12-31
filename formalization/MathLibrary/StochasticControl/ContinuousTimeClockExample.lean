import MathLibrary.StochasticControl.ContinuousTimeClockDiscount

/-! The exact two-state clock rows and discounted period costs of Exercise 15.3. -/

open scoped BigOperators
open MeasureTheory ProbabilityTheory

namespace MathLibrary.StochasticControl.ContinuousTime.ClockExample

noncomputable section

abbrev actionFamily (i : Fin 2) : Type :=
  Fin (if i = 0 then 1 else 2)

private def exerciseRate (i : Fin 2) (a : actionFamily i) (j : Fin 2) : ℝ :=
  if i = 0 then (if j = 1 then 2 else 0) else (if j = 0 then (if a.val = 0 then 1 else 3) else 0)

private def exerciseCost (i : Fin 2) (a : actionFamily i) : ℝ :=
  if i = 0 then 0 else (if a.val = 0 then 1 else 4 / 3)

/-- Math Workspace anchor: h-bf95735c4eb79f05

The source two-state model has the stated transition and cost rates at all three actions. -/
def repairRates : RateControl (Fin 2) where
  Action := actionFamily
  actionFintype _ := inferInstanceAs (Fintype (Fin _))
  actionNonempty i := ⟨⟨0, by split_ifs <;> decide⟩⟩
  rate := exerciseRate
  rate_nonneg i a j := by
    intro _
    by_cases hi : i = 0
    · by_cases hj : j = 1 <;> simp [exerciseRate, hi, hj]
    · by_cases hj : j = 0
      · by_cases ha : a.val = 0 <;> simp [exerciseRate, hi, hj, ha]
      · simp [exerciseRate, hi, hj]
  cost := exerciseCost

private theorem repair_exitRate (i : Fin 2) (a : repairRates.Action i) :
    repairRates.exitRate i a =
      (if (0 : Fin 2) = i then 0 else repairRates.rate i a 0) +
      (if (1 : Fin 2) = i then 0 else repairRates.rate i a 1) := by
  classical
  rw [repairRates.exitRate_eq_sum, Fin.sum_univ_two]
  by_cases h₀ : (0 : Fin 2) = i <;> by_cases h₁ : (1 : Fin 2) = i <;> simp [h₀, h₁]

private theorem repair_rate_zero (a : repairRates.Action 0) : repairRates.rate 0 a 1 = 2 := by
  change exerciseRate 0 a 1 = 2
  norm_num [exerciseRate]

private theorem repair_rate_one (a : repairRates.Action 1) :
    repairRates.rate 1 a 0 = if a.val = 0 then 1 else 3 := by
  change exerciseRate 1 a 0 = _
  norm_num [exerciseRate]

private theorem repair_cost_slow : repairRates.cost 1 (0 : Fin 2) = 1 := by
  change exerciseCost 1 (0 : Fin 2) = 1
  norm_num [exerciseCost]

private theorem repair_cost_fast : repairRates.cost 1 (1 : Fin 2) = 4 / 3 := by
  change exerciseCost 1 (1 : Fin 2) = 4 / 3
  norm_num [exerciseCost]

/-- Math Workspace anchor: h-bf95735c4eb79f05

The proposed clock rate dominates the exit rate of every legal action. -/
theorem repair_clock_bound (i : Fin 2) (a : repairRates.Action i) : repairRates.exitRate i a ≤ 3 := by
  fin_cases i
  · change repairRates.exitRate 0 a ≤ 3
    norm_num [repair_exitRate, repair_rate_zero]
  · change repairRates.exitRate 1 a ≤ 3
    have h₀ : (0 : Fin 2) ≠ 1 := by decide
    rw [repair_exitRate, if_neg h₀, if_pos rfl, add_zero, repair_rate_one]
    by_cases ha : a.val = 0
    · exact (if_pos ha).trans_le (by norm_num)
    · exact (if_neg ha).le

/-- Math Workspace anchor: h-bf95735c4eb79f05

The three original probability rows and the noncertain slow transition are computed exactly. -/
theorem repair_clock_rows :
    let p := repairRates.uniformizedRow (show (0 : ℝ) < 3 by norm_num)
    let p0 := p 0 (0 : Fin 1) (repair_clock_bound 0 (0 : Fin 1))
    let pslow := p 1 (0 : Fin 2) (repair_clock_bound 1 (0 : Fin 2))
    let pfast := p 1 (1 : Fin 2) (repair_clock_bound 1 (1 : Fin 2))
    (p0.weight 0, p0.weight 1) = (1 / 3, 2 / 3) ∧
      (pslow.weight 0, pslow.weight 1) = (1 / 3, 2 / 3) ∧
      (pfast.weight 0, pfast.weight 1) = (1, 0) ∧ pslow.weight 0 < 1 := by
  dsimp only
  simp only [repairRates.uniformizedRow_self, repairRates.uniformizedRow_off _ _ _ _ 1 (by decide : (1 : Fin 2) ≠ 0),
    repairRates.uniformizedRow_off _ _ _ _ 0 (by decide : (0 : Fin 2) ≠ 1)]
  norm_num [repair_exitRate, repair_rate_zero, repair_rate_one]

/-- Math Workspace anchor: h-bf95735c4eb79f05

Uses the actual exponential measure to obtain the stated discount and both period costs. -/
theorem repair_clock_expected_discount_and_cost :
    (∫ s : ℝ, Real.exp (-s) ∂expMeasure 3) = 3 / 4 ∧
      (∫ s : ℝ, (∫ t in (0 : ℝ)..s, repairRates.cost 1 (0 : Fin 2) * Real.exp (-t)) ∂expMeasure 3) = 1 / 4 ∧
      (∫ s : ℝ, (∫ t in (0 : ℝ)..s, repairRates.cost 1 (1 : Fin 2) * Real.exp (-t)) ∂expMeasure 3) = 1 / 3 := by
  have hρ : (0 : ℝ) < 1 := by norm_num
  have hΛ : (0 : ℝ) < 3 := by norm_num
  refine ⟨?_, ?_, ?_⟩
  · have he := expClock_expected_discount hρ hΛ
    norm_num [RateControl.uniformizedDiscount] at he ⊢
    exact he
  · have he := expClock_expected_running_cost hρ hΛ (repairRates.cost 1 (0 : Fin 2))
    norm_num [repair_cost_slow] at he ⊢
    exact he
  · have he := expClock_expected_running_cost hρ hΛ (repairRates.cost 1 (1 : Fin 2))
    norm_num [repair_cost_fast] at he ⊢
    exact he

end

end MathLibrary.StochasticControl.ContinuousTime.ClockExample
