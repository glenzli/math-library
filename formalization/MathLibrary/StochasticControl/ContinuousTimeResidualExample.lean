import MathLibrary.StochasticControl.ContinuousTimeGeneratorResidual
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

/-! The exact Bellman solution and residual certificate of Exercises 15.1 and 15.4. -/

open scoped BigOperators

namespace MathLibrary.StochasticControl.ContinuousTime.ResidualExample

noncomputable section

/-- Math Workspace anchor: h-89ffbe9a5394eed5

The source single-action process has the precise state transition rates and costs. -/
def singleActionRates : RateControl.{0, 0} (Fin 2) where
  Action := fun _ => PUnit
  actionFintype := fun _ => inferInstance
  actionNonempty := fun _ => inferInstance
  rate := fun i _ j => if i = 0 then (if j = 1 then 2 else 0) else (if j = 0 then 1 else 0)
  rate_nonneg := by intro i a j _; split_ifs <;> norm_num
  cost := fun i _ => if i = 0 then 0 else 1

private theorem rate_zero_one : singleActionRates.rate 0 PUnit.unit 1 = 2 := rfl
private theorem rate_one_zero : singleActionRates.rate 1 PUnit.unit 0 = 1 := rfl
private theorem cost_zero : singleActionRates.cost 0 PUnit.unit = 0 := rfl
private theorem cost_one : singleActionRates.cost 1 PUnit.unit = 1 := rfl

private theorem exitRate_zero : singleActionRates.exitRate 0 PUnit.unit = 2 := by
  rw [singleActionRates.exitRate_eq_sum, Fin.sum_univ_two]
  norm_num [rate_zero_one]

private theorem exitRate_one : singleActionRates.exitRate 1 PUnit.unit = 1 := by
  rw [singleActionRates.exitRate_eq_sum, Fin.sum_univ_two]
  norm_num [rate_one_zero]

private theorem generator_min_single (w : Fin 2 → ℝ) (i : Fin 2) :
    singleActionRates.generatorMinimum w i =
      singleActionRates.cost i PUnit.unit + singleActionRates.generatorAction w i PUnit.unit := by
  let f (a : singleActionRates.Action i) := singleActionRates.cost i a + singleActionRates.generatorAction w i a
  change Finset.univ.inf' Finset.univ_nonempty f = f PUnit.unit
  apply le_antisymm (Finset.inf'_le f (Finset.mem_univ PUnit.unit))
  refine Finset.le_inf' _ _ fun a _ => ?_
  cases a
  exact le_rfl

/-- Math Workspace anchor: h-89ffbe9a5394eed5

The actual generator action minima are the two stated right-hand sides. -/
theorem singleAction_generator_rows (w : Fin 2 → ℝ) :
    singleActionRates.generatorMinimum w 0 = 2 * (w 1 - w 0) ∧
      singleActionRates.generatorMinimum w 1 = 1 + w 0 - w 1 := by
  constructor
  · rw [generator_min_single, singleActionRates.generatorAction_eq_row, Fin.sum_univ_two]
    norm_num [RateControl.generatorEntry, exitRate_zero, rate_zero_one, cost_zero]
    ring
  · rw [generator_min_single, singleActionRates.generatorAction_eq_row, Fin.sum_univ_two]
    norm_num [RateControl.generatorEntry, exitRate_one, rate_one_zero, cost_one]
    ring

/-- Math Workspace anchor: h-89ffbe9a5394eed5

The two original starting-state values are represented in the same order. -/
def singleActionValue (i : Fin 2) : ℝ :=
  if i = 0 then 1 / 2 else 3 / 4

/-- Math Workspace anchor: h-89ffbe9a5394eed5

The concrete two-state value table satisfies both original Bellman equations. -/
theorem singleActionValue_solves (i : Fin 2) :
    (1 : ℝ) * singleActionValue i = singleActionRates.generatorMinimum singleActionValue i := by
  have h := singleAction_generator_rows singleActionValue
  fin_cases i
  · change _ = singleActionRates.generatorMinimum singleActionValue 0
    rw [h.1]
    norm_num [singleActionValue]
  · change _ = singleActionRates.generatorMinimum singleActionValue 1
    rw [h.2]
    norm_num [singleActionValue]

/-- Math Workspace anchor: h-89ffbe9a5394eed5

Every solution has the stated two values and their stated difference. -/
theorem singleActionValue_components (w : Fin 2 → ℝ) (h : ∀ i, (1 : ℝ) * w i = singleActionRates.generatorMinimum w i) :
    w 0 = 1 / 2 ∧ w 1 = 3 / 4 ∧ w 1 - w 0 = 1 / 4 := by
  obtain ⟨h₀, h₁⟩ := singleAction_generator_rows w
  have e₀ := h 0
  have e₁ := h 1
  rw [h₀, one_mul] at e₀
  rw [h₁, one_mul] at e₁
  exact ⟨by linarith only [e₀, e₁], by linarith only [e₀, e₁], by linarith only [e₀, e₁]⟩

private theorem sup_norm_fin_two (f : Fin 2 → ℝ) :
    Discounted.sup_norm f = max |f 0| |f 1| := by
  refine le_antisymm (Discounted.sup_norm_le fun i => ?_)
    (max_le (Discounted.abs_le_sup_norm f 0) (Discounted.abs_le_sup_norm f 1))
  fin_cases i
  · exact le_max_left _ _
  · exact le_max_right _ _

/-- Math Workspace anchor: h-a2d9edb3a351318c

The original trial vector gives the two residuals, their supremum, the certified bound and the actual value error. -/
theorem singleAction_residual_example :
    let w : Fin 2 → ℝ := fun _ => 1 / 2
    let R := singleActionRates.generatorResidual 1 w
    R 0 = -(1 / 2) ∧ R 1 = 1 / 2 ∧ Discounted.sup_norm R = 1 / 2 ∧
      Discounted.sup_norm (w - singleActionValue) = 1 / 4 ∧
      Discounted.sup_norm (w - singleActionValue) ≤
        Discounted.sup_norm R / (1 : ℝ) := by
  let w : Fin 2 → ℝ := fun _ => 1 / 2
  let R := singleActionRates.generatorResidual 1 w
  obtain ⟨hn₀, hn₁⟩ := singleAction_generator_rows w
  have h₀ : R 0 = -(1 / 2) := by
    change singleActionRates.generatorMinimum w 0 - 1 * w 0 = _
    rw [hn₀]
    norm_num [w]
  have h₁ : R 1 = 1 / 2 := by
    change singleActionRates.generatorMinimum w 1 - 1 * w 1 = _
    rw [hn₁]
    norm_num [w]
  have hbound (i : Fin 2) (a : singleActionRates.Action i) : singleActionRates.exitRate i a ≤ 2 := by
    cases a
    fin_cases i
    · change singleActionRates.exitRate 0 PUnit.unit ≤ 2
      rw [exitRate_zero]
    · change singleActionRates.exitRate 1 PUnit.unit ≤ 2
      rw [exitRate_one]
      norm_num
  refine ⟨h₀, h₁, ?_, ?_, singleActionRates.generatorResidual_error_bound (by norm_num) (by norm_num)
    hbound singleActionValue_solves w⟩
  · change Discounted.sup_norm R = 1 / 2
    rw [sup_norm_fin_two, h₀, h₁]
    norm_num
  · rw [sup_norm_fin_two]
    norm_num [singleActionValue, w]

end

end MathLibrary.StochasticControl.ContinuousTime.ResidualExample
