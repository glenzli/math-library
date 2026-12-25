import MathLibrary.InformationTheory.MaximumEntropy
import Mathlib.Data.Fin.VecNotation

/-! An entropy calculation with four labels but only three positive masses. -/

namespace MathLibrary.InformationTheory

open scoped BigOperators ENNReal NNReal

noncomputable section

/-- Masses one half, one quarter, one quarter, and zero on four labels. -/
def halfTwoQuarters : PMF (Fin 4) :=
  PMF.ofFintype (fun i => ((![1 / 2, 1 / 4, 1 / 4, 0] : Fin 4 → ℝ≥0) i : ℝ≥0∞)) (by
    rw [← ENNReal.coe_finset_sum, ← ENNReal.coe_one]
    congr 1
    norm_num [Fin.sum_univ_succ])

theorem halfTwoQuarters_support : halfTwoQuarters.support = (({0, 1, 2} : Finset (Fin 4)) : Set _) := by
  ext i
  fin_cases i <;> norm_num [halfTwoQuarters, PMF.ofFintype_apply, PMF.mem_support_iff] <;> decide

private theorem log_four : Real.log 4 = 2 * Real.log 2 := by
  rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  ring

/-- Exact entropy and both strict upper bounds for the four-label law. -/
theorem halfTwoQuarters_entropy_and_bounds :
    entropy halfTwoQuarters = 3 / 2 ∧ halfTwoQuarters.support.ncard = 3 ∧
      Real.logb 2 (Fintype.card (Fin 4)) = 2 ∧
      entropy halfTwoQuarters < Real.logb 2 3 ∧ Real.logb 2 3 < 2 ∧ entropy halfTwoQuarters < 2 := by
  have logTwoNonzero : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have logHalf : Real.log (1 / 2 : ℝ) = -Real.log 2 := by
    rw [Real.log_div (by norm_num) (by norm_num), Real.log_one, zero_sub]
  have logQuarter : Real.log (1 / 4 : ℝ) = -(2 * Real.log 2) := by
    rw [Real.log_div (by norm_num) (by norm_num), Real.log_one, zero_sub, log_four]
  have he : entropy halfTwoQuarters = 3 / 2 := by
    unfold entropy
    norm_num [halfTwoQuarters, PMF.ofFintype_apply, Fin.sum_univ_succ, Real.negMulLog_def]
    apply (div_eq_iff logTwoNonzero).mpr
    rw [logHalf, logQuarter]
    ring
  have hcard : halfTwoQuarters.support.ncard = 3 := by
    rw [halfTwoQuarters_support, Set.ncard_coe_finset]
    decide
  have hfull : Real.logb 2 (Fintype.card (Fin 4)) = 2 := by
    rw [Fintype.card_fin]
    change Real.log 4 / Real.log 2 = _
    rw [log_four, mul_div_cancel_right₀ _ logTwoNonzero]
  have hsupportStrict : entropy halfTwoQuarters < Real.logb 2 3 := by
    have hle := (entropy_support_upper_bounds halfTwoQuarters).1
    rw [hcard] at hle
    refine lt_of_le_of_ne hle fun heq => ?_
    have huniform := (entropy_eq_log_support_card_iff halfTwoQuarters).mp (by simpa only [hcard] using heq)
    have hm : (0 : Fin 4) ∈ halfTwoQuarters.support := by simp [halfTwoQuarters_support]
    have hw := huniform 0 hm
    rw [hcard] at hw
    have hw' := congrArg ENNReal.toReal hw
    norm_num [halfTwoQuarters, PMF.ofFintype_apply] at hw'
  have hbetter : Real.logb 2 3 < 2 := by
    calc
      Real.logb 2 3 < Real.logb 2 4 :=
        Real.logb_lt_logb (by norm_num) (by norm_num) (by norm_num)
      _ = 2 := by simpa only [Fintype.card_fin] using hfull
  exact ⟨he, hcard, hfull, hsupportStrict, hbetter, hsupportStrict.trans hbetter⟩

end

end MathLibrary.InformationTheory
