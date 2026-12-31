import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

namespace MathLibrary.UncertaintyQuantification

/-- Math Workspace anchor: h-c646edbf8a389126

The book's two deterministic sequences have the same observed prefix and the
prescribed limits, in the real epsilon definition of convergence. -/
theorem equal_prefix_with_arbitrary_limit (L : ℕ) (A : ℝ) :
    ∃ Q₀ Q₁ : ℕ → ℝ,
      (∀ n, Q₀ n = 0) ∧
      (∀ n ≤ L, Q₁ n = Q₀ n) ∧ (∀ n > L, Q₁ n = A) ∧
      (∀ ε : ℝ, 0 < ε → ∃ N, ∀ n ≥ N, |Q₀ n - 0| < ε) ∧
      (∀ ε : ℝ, 0 < ε → ∃ N, ∀ n ≥ N, |Q₁ n - A| < ε) := by
  refine ⟨fun _ => 0, fun n => if n ≤ L then 0 else A, fun _ => rfl, ?_, ?_, ?_, ?_⟩
  · intro n hn
    exact if_pos hn
  · intro n hn
    exact if_neg (not_le_of_gt hn)
  · intro ε hε
    exact ⟨0, fun _ _ => by simpa using hε⟩
  · intro ε hε
    refine ⟨L + 1, fun n hn => ?_⟩
    have hAfter : L < n := by omega
    simpa [not_le_of_gt hAfter] using hε

/-- Math Workspace anchor: h-c646edbf8a389126

Exercise 10.5. The all-zero finite prefix does not imply a finite uniform bound
on the error from treating the observed zero as the limiting mean. -/
theorem finite_zero_prefix_precludes_uniform_bias_bound (L : ℕ) :
    ¬ ∃ B : ℝ, ∀ (Q : ℕ → ℝ) (A : ℝ),
      (∀ n ≤ L, Q n = 0) →
      (∀ ε : ℝ, 0 < ε → ∃ N, ∀ n ≥ N, |Q n - A| < ε) → |A| ≤ B := by
  rintro ⟨B, hBound⟩
  let A := max B 0 + 1
  obtain ⟨Q₀, Q₁, hZero, hPrefix, _, _, hLimit⟩ := equal_prefix_with_arbitrary_limit L A
  have hUpper := hBound Q₁ A (fun n hn => (hPrefix n hn).trans (hZero n)) hLimit
  have hA : 0 ≤ A := by
    change 0 ≤ max B 0 + 1
    exact add_nonneg (le_max_right B 0) zero_le_one
  rw [abs_of_nonneg hA] at hUpper
  change max B 0 + 1 ≤ B at hUpper
  linarith [le_max_left B (0 : ℝ)]

end MathLibrary.UncertaintyQuantification
