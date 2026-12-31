import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Real.Archimedean
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace MathLibrary.UncertaintyQuantification

/-- Math Workspace anchor: h-0e00ee71d87d0da8

Exercise 20.2. Substituting the specified mesh and tolerance in the finite-grid
bound gives the exact sufficient integer sample budget. -/
theorem cdf_finite_grid_sample_budget (n : ℕ) :
    let δ : ℝ := 1 / 20
    let m : ℕ := 20
    δ + 1 / (m : ℝ) = 1 / 10 ∧
    2 * ((m : ℝ) - 1) * Real.exp (-2 * (n : ℝ) * δ ^ 2) = 38 * Real.exp (-(n : ℝ) / 200) ∧
    (2 * ((m : ℝ) - 1) * Real.exp (-2 * (n : ℝ) * δ ^ 2) ≤ 1 / 20 ↔
      ⌈200 * Real.log 760⌉₊ ≤ n) := by
  have hBound : 2 * ((20 : ℝ) - 1) * Real.exp (-2 * (n : ℝ) * (1 / 20) ^ 2) =
      38 * Real.exp (-(n : ℝ) / 200) := by
    rw [show 2 * ((20 : ℝ) - 1) = 38 by norm_num,
      show -2 * (n : ℝ) * (1 / 20) ^ 2 = -(n : ℝ) / 200 by ring]
  refine ⟨by norm_num, hBound, ?_⟩
  change 2 * ((20 : ℝ) - 1) * Real.exp (-2 * (n : ℝ) * (1 / 20) ^ 2) ≤ 1 / 20 ↔
    ⌈200 * Real.log 760⌉₊ ≤ n
  rw [hBound]
  have hLog : Real.exp (-Real.log 760) = 1 / 760 := by
    rw [Real.exp_neg, Real.exp_log (by norm_num : 0 < (760 : ℝ)), one_div]
  calc
    38 * Real.exp (-(n : ℝ) / 200) ≤ 1 / 20 ↔ Real.exp (-(n : ℝ) / 200) ≤ 1 / 760 := by
      constructor <;> intro h <;> linarith
    _ ↔ Real.exp (-(n : ℝ) / 200) ≤ Real.exp (-Real.log 760) := by rw [hLog]
    _ ↔ -(n : ℝ) / 200 ≤ -Real.log 760 := Real.exp_le_exp
    _ ↔ 200 * Real.log 760 ≤ (n : ℝ) := by constructor <;> intro h <;> linarith
    _ ↔ ⌈200 * Real.log 760⌉₊ ≤ n := Nat.ceil_le.symm

/-- Apply the sample budget to the failure probability bounded by the book's inequality (20.3). -/
theorem cdf_finite_grid_sample_budget_sufficient {n : ℕ} {failureProbability : ℝ}
    (hGrid : failureProbability ≤ 2 * ((20 : ℝ) - 1) * Real.exp (-2 * (n : ℝ) * (1 / 20) ^ 2))
    (hn : ⌈200 * Real.log 760⌉₊ ≤ n) : failureProbability ≤ 1 / 20 :=
  hGrid.trans ((cdf_finite_grid_sample_budget n).2.2.mpr hn)

end MathLibrary.UncertaintyQuantification
