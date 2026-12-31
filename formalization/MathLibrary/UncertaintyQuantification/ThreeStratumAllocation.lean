import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace MathLibrary.UncertaintyQuantification

noncomputable section

/-- The stratified variance with the exercise's three coefficients. -/
def threeStratumVariance (a b c : ℝ) : ℝ := 9 / a + 4 / b + 1 / c

/-- The gain from adding a sample to the selected stratum. -/
def threeStratumGain (n : Fin 3 → ℕ) (j : Fin 3) : ℝ :=
  let count : ℝ := n j
  (if j = 0 then 9 else if j = 1 then 4 else 1) / (count * (count + 1))

/-- Increase the selected count by one, leaving the two other counts fixed. -/
def addStratumSample (n : Fin 3 → ℕ) (j : Fin 3) : Fin 3 → ℕ :=
  fun i => n i + if i = j then 1 else 0

theorem three_stratum_continuous_optimum (a b c : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hBudget : a + b + c = 8) :
    9 / 2 ≤ threeStratumVariance a b c ∧
      (threeStratumVariance a b c = 9 / 2 ↔ (a, b, c) = (4, 8 / 3, 4 / 3)) := by
  let dAB := (3 * b - 2 * a) ^ 2 / (a * b)
  let dAC := (3 * c - a) ^ 2 / (a * c)
  let dBC := (2 * c - b) ^ 2 / (b * c)
  have hGap : threeStratumVariance a b c * 8 - 36 = dAB + dAC + dBC := by
    rw [← hBudget]
    dsimp only [threeStratumVariance, dAB, dAC, dBC]
    field_simp [ha.ne', hb.ne', hc.ne']
    ring
  have hAB : 0 ≤ dAB := div_nonneg (sq_nonneg _) (mul_nonneg ha.le hb.le)
  have hAC : 0 ≤ dAC := div_nonneg (sq_nonneg _) (mul_nonneg ha.le hc.le)
  have hBC : 0 ≤ dBC := div_nonneg (sq_nonneg _) (mul_nonneg hb.le hc.le)
  have hNonneg : 0 ≤ threeStratumVariance a b c * 8 - 36 :=
    hGap.symm ▸ add_nonneg (add_nonneg hAB hAC) hBC
  refine ⟨by linarith, ?_⟩
  constructor
  · intro hVariance
    have hSum : dAB + dAC + dBC = 0 := by
      rw [← hGap, hVariance]
      norm_num
    obtain ⟨hFirst, _⟩ := (add_eq_zero_iff_of_nonneg (add_nonneg hAB hAC) hBC).mp hSum
    obtain ⟨hAB0, hAC0⟩ := (add_eq_zero_iff_of_nonneg hAB hAC).mp hFirst
    have hABsq : (3 * b - 2 * a) ^ 2 = (0 : ℝ) * (a * b) :=
      (div_eq_iff (mul_ne_zero ha.ne' hb.ne')).mp hAB0
    have hACsq : (3 * c - a) ^ 2 = (0 : ℝ) * (a * c) :=
      (div_eq_iff (mul_ne_zero ha.ne' hc.ne')).mp hAC0
    have hABline := sq_eq_zero_iff.mp (hABsq.trans (zero_mul _))
    have hACline := sq_eq_zero_iff.mp (hACsq.trans (zero_mul _))
    exact congrArg₂ Prod.mk (by linarith) (congrArg₂ Prod.mk (by linarith) (by linarith))
  · intro h
    rcases Prod.mk.inj h with ⟨rfl, hbc⟩
    rcases Prod.mk.inj hbc with ⟨rfl, rfl⟩
    norm_num [threeStratumVariance]

theorem three_stratum_integer_lower_bound (a b c : ℕ)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hBudget : a + b + c = 8) :
    55 / 12 ≤ threeStratumVariance a b c := by
  have hA : a ≤ 6 := by omega
  have hB : b ≤ 6 := by omega
  have hC : c = 8 - a - b := by omega
  subst c
  interval_cases a <;> interval_cases b <;> first | omega | norm_num [threeStratumVariance]

/-- Math Workspace anchor: h-7da10fbbb00cef03

Exercise 6.2. The five greedy choices, the attained integer optimum, its comparison
with every admissible integer allocation, and the continuous optimum and gap. -/
theorem three_stratum_budget_eight :
    let start : Fin 3 → ℕ := fun _ => 1
    let first := addStratumSample start 0
    let second := addStratumSample first 1
    let third := addStratumSample second 0
    let fourth := addStratumSample third 0
    let final := addStratumSample fourth 1
    (∀ j, threeStratumGain start j ≤ threeStratumGain start 0 ∧
      threeStratumGain first j ≤ threeStratumGain first 1 ∧
      threeStratumGain second j ≤ threeStratumGain second 0 ∧
      threeStratumGain third j ≤ threeStratumGain third 0 ∧
      threeStratumGain fourth j ≤ threeStratumGain fourth 1) ∧
    (final 0, final 1, final 2) = (4, 3, 1) ∧
    threeStratumVariance (final 0) (final 1) (final 2) = 55 / 12 ∧
    (∀ a b c : ℕ, 1 ≤ a → 1 ≤ b → 1 ≤ c → a + b + c = 8 →
      55 / 12 ≤ threeStratumVariance a b c) ∧
    threeStratumVariance 4 (8 / 3) (4 / 3) = 9 / 2 ∧
    (∀ a b c : ℝ, 0 < a → 0 < b → 0 < c → a + b + c = 8 →
      9 / 2 ≤ threeStratumVariance a b c ∧
        (threeStratumVariance a b c = 9 / 2 ↔ (a, b, c) = (4, 8 / 3, 4 / 3))) ∧
    (55 / 12 - 9 / 2 : ℝ) = 1 / 12 := by
  dsimp only
  have h20 : (2 : Fin 3) ≠ 0 := by decide
  have h21 : (2 : Fin 3) ≠ 1 := by decide
  refine ⟨?_, ?_, ?_, three_stratum_integer_lower_bound, ?_, three_stratum_continuous_optimum, ?_⟩
  · intro j
    fin_cases j <;> norm_num [threeStratumGain, addStratumSample, h20, h21]
  · norm_num [addStratumSample, h20, h21]
  · norm_num [addStratumSample, threeStratumVariance, h20, h21]
  · norm_num [threeStratumVariance]
  · norm_num

end

end MathLibrary.UncertaintyQuantification
