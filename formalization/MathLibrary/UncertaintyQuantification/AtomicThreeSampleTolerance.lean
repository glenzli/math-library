import MathLibrary.UncertaintyQuantification.FiniteTwoInputANOVA
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace MathLibrary.UncertaintyQuantification

open scoped BigOperators

noncomputable section

/-- The original two-point population, with support in the order `0,1`. -/
def toleranceAtomLaw : FiniteInputLaw (Fin 2) where
  mass i := if i = 0 then 4 / 5 else 1 / 5
  positive i := by fin_cases i <;> norm_num
  total := by norm_num [Fin.sum_univ_two]

/-- Probability content of the closed interval from the sample minimum to its maximum. -/
def threeObservationContent (a b c : Fin 2) : ℝ :=
  toleranceAtomLaw.mean fun j =>
    if min (min a.val b.val) c.val ≤ j.val ∧ j.val ≤ max (max a.val b.val) c.val then 1 else 0

theorem threeObservationContent_cases (a b c : Fin 2) :
    threeObservationContent a b c =
      if a = 0 ∧ b = 0 ∧ c = 0 then 4 / 5 else if a = 1 ∧ b = 1 ∧ c = 1 then 1 / 5 else 1 := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    norm_num [threeObservationContent, FiniteInputLaw.mean, toleranceAtomLaw, Fin.sum_univ_two]

theorem threeObservationContent_threshold (a b c : Fin 2) :
    (9 / 10 : ℝ) ≤ threeObservationContent a b c ↔
      ¬ (a = 0 ∧ b = 0 ∧ c = 0) ∧ ¬ (a = 1 ∧ b = 1 ∧ c = 1) := by
  rw [threeObservationContent_cases]
  split_ifs <;> norm_num [*]

/-- Three independently drawn observations, all with the original population law. -/
def threeObservationCoverageProbability (p : ℝ) : ℝ :=
  toleranceAtomLaw.mean fun a => productMean toleranceAtomLaw toleranceAtomLaw fun b c =>
    if p ≤ threeObservationContent a b c then 1 else 0

/-- Math Workspace anchor: h-ca7ec8c41dd7c02e

Exercise 22.4. The actual closed-interval coverage and the fixed-rank lower bound. -/
theorem atomic_three_sample_tolerance_coverage :
    threeObservationCoverageProbability (9 / 10) = 1 - (4 / 5 : ℝ) ^ 3 - (1 / 5 : ℝ) ^ 3 ∧
    threeObservationCoverageProbability (9 / 10) = 12 / 25 ∧
    (∑ j ∈ Finset.range 2, (Nat.choose 3 j : ℝ) * (9 / 10) ^ j * (1 - 9 / 10) ^ (3 - j)) = 7 / 250 ∧
    (7 / 250 : ℝ) < threeObservationCoverageProbability (9 / 10) := by
  have hExact : threeObservationCoverageProbability (9 / 10) = (12 / 25 : ℝ) := by
    norm_num [threeObservationCoverageProbability, productMean, FiniteInputLaw.mean,
      Fin.sum_univ_two, threeObservationContent_threshold, toleranceAtomLaw]
  rw [hExact]
  norm_num [Finset.sum_range_succ]

end

end MathLibrary.UncertaintyQuantification
