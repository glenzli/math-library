import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum

namespace MathLibrary.UncertaintyQuantification

open scoped BigOperators

/-- Math Workspace anchor: h-a11de83cce92d442

Exercise 22.2. Substitute the sample size and rank gap into the book's
continuous-law tolerance formula, and compare to the requested confidence. -/
theorem ten_sample_range_tolerance_confidence :
    let n : ℕ := 10
    let k : ℕ := n - 1
    let p : ℝ := 4 / 5
    let confidence : ℝ := ∑ j ∈ Finset.range k, (Nat.choose n j : ℝ) * p ^ j * (1 - p) ^ (n - j)
    confidence = 1 - (Nat.choose n k : ℝ) * p ^ k * (1 - p) - p ^ n ∧
    confidence = 1 - 14 * (4 : ℝ) ^ 9 / (5 : ℝ) ^ 10 ∧
    confidence = 6095609 / 9765625 ∧ confidence < 19 / 20 := by
  norm_num [Finset.sum_range_succ, Nat.choose]

end MathLibrary.UncertaintyQuantification
