import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Real.Archimedean
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace MathLibrary.UncertaintyQuantification

/-- Compare the two consecutive candidate sample sizes by exact rational computations. -/
theorem one_sided_tolerance_power_cutoff (n : ℕ) :
    ((19 / 20 : ℝ) ^ n ≤ 1 / 100 ↔ 90 ≤ n) ∧
    (1 / 100 : ℝ) < (19 / 20) ^ (89 : ℕ) ∧
    (19 / 20 : ℝ) ^ (90 : ℕ) < 1 / 100 := by
  have h89 : (1 / 100 : ℝ) < (19 / 20) ^ (89 : ℕ) := by norm_num
  have h90 : (19 / 20 : ℝ) ^ (90 : ℕ) < 1 / 100 := by norm_num
  have h₀ : (0 : ℝ) ≤ 19 / 20 := by norm_num
  have h₁ : (19 / 20 : ℝ) ≤ 1 := by norm_num
  refine ⟨?_, h89, h90⟩
  constructor
  · intro h
    by_contra hn
    have hn89 : n ≤ 89 := Nat.le_of_lt_succ (lt_of_not_ge hn)
    exact h89.not_ge ((pow_le_pow_of_le_one h₀ h₁ hn89).trans h)
  · intro hn
    exact (pow_le_pow_of_le_one h₀ h₁ hn).trans h90.le

/-- Math Workspace anchor: h-392cb2c97d357890

Exercise 22.3. For the continuous-law confidence formula `1 - p^n`, the minimum
sample size at the stated content and confidence is exactly ninety. -/
theorem minimum_one_sided_tolerance_sample_size (n : ℕ) :
    ((99 / 100 : ℝ) ≤ 1 - (19 / 20) ^ n ↔ 90 ≤ n) ∧
    (Real.log (1 / 100) / Real.log (19 / 20) ≤ (n : ℝ) ↔ 90 ≤ n) ∧
    ⌈Real.log (1 / 100) / Real.log (19 / 20)⌉₊ = 90 := by
  have hP : (0 : ℝ) < 19 / 20 := by norm_num
  have hDelta : (0 : ℝ) < 1 / 100 := by norm_num
  have hLogNeg : Real.log (19 / 20) < 0 := Real.log_neg hP (by norm_num)
  have hLogBudget (m : ℕ) : Real.log (1 / 100) / Real.log (19 / 20) ≤ (m : ℝ) ↔ 90 ≤ m := by
    calc
      Real.log (1 / 100) / Real.log (19 / 20) ≤ (m : ℝ) ↔
          (m : ℝ) * Real.log (19 / 20) ≤ Real.log (1 / 100) := div_le_iff_of_neg hLogNeg
      _ ↔ Real.log ((19 / 20) ^ m) ≤ Real.log (1 / 100) := by rw [Real.log_pow]
      _ ↔ (19 / 20 : ℝ) ^ m ≤ 1 / 100 := Real.log_le_log_iff (pow_pos hP _) hDelta
      _ ↔ 90 ≤ m := (one_sided_tolerance_power_cutoff m).1
  refine ⟨?_, hLogBudget n, ?_⟩
  · rw [← (one_sided_tolerance_power_cutoff n).1]
    constructor <;> intro h <;> linarith
  · exact Nat.le_antisymm (Nat.ceil_le.2 ((hLogBudget 90).2 le_rfl))
      ((hLogBudget _).1 (Nat.le_ceil _))

/-- The same budget is sufficient whenever the book's conservative atom-aware bound applies. -/
theorem one_sided_tolerance_atom_budget_sufficient {n : ℕ} {confidence : ℝ}
    (hConservative : 1 - (19 / 20 : ℝ) ^ n ≤ confidence) (hn : 90 ≤ n) : 99 / 100 ≤ confidence :=
  ((minimum_one_sided_tolerance_sample_size n).1.2 hn).trans hConservative

end MathLibrary.UncertaintyQuantification
