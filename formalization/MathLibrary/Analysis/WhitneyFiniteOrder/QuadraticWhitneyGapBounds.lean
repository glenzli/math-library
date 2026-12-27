import MathLibrary.Analysis.WhitneyFiniteOrder.WhitneyGapPolynomialComparison
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace MathLibrary.Analysis.WhitneyFiniteOrder

open Set

/-- The exact quadratic recentering and its first two derivatives.

Math Workspace anchor: h-58e66d0bcf9941cd
-/
theorem quadratic_jet_gap_recentered (f : ℕ → ℝ → ℝ) (a b x : ℝ) :
    let P := (jetPolynomial 2 f a).eval
    let Q := (jetPolynomial 2 f b - jetPolynomial 2 f a).eval
    let e₀ := f 0 b - P b
    let e₁ := f 1 b - deriv P b
    let e₂ := f 2 b - iteratedDeriv 2 P b
    Q x = e₀ + e₁ * (x - b) + (e₂ / 2) * (x - b) ^ 2 ∧
      deriv Q x = e₁ + e₂ * (x - b) ∧ iteratedDeriv 2 Q x = e₂ := by
  have ha₀ : jetTaylor 2 0 f a b = (jetPolynomial 2 f a).eval b := by
    simpa only [iteratedDeriv_zero] using
      (iteratedDeriv_jetPolynomial_eq_jetTaylor (m := 2) (j := 0) (by norm_num) f a b).symm
  have ha₁ : jetTaylor 2 1 f a b = deriv (jetPolynomial 2 f a).eval b := by
    simpa only [iteratedDeriv_one] using
      (iteratedDeriv_jetPolynomial_eq_jetTaylor (m := 2) (j := 1) (by norm_num) f a b).symm
  have ha₂ : jetTaylor 2 2 f a b = iteratedDeriv 2 (jetPolynomial 2 f a).eval b :=
    (iteratedDeriv_jetPolynomial_eq_jetTaylor (m := 2) (j := 2) le_rfl f a b).symm
  have h₀ := iteratedDeriv_jetPolynomial_sub_recenter (m := 2) (j := 0) (by norm_num) f a b x
  have h₁ := iteratedDeriv_jetPolynomial_sub_recenter (m := 2) (j := 1) (by norm_num) f a b x
  have h₂ := iteratedDeriv_jetPolynomial_sub_recenter (m := 2) (j := 2) le_rfl f a b x
  norm_num [Finset.sum_range_succ, Nat.factorial, ha₀, ha₁, ha₂] at h₀
  norm_num [Finset.sum_range_succ, Nat.factorial, ha₁, ha₂] at h₁
  norm_num [Finset.sum_range_succ, Nat.factorial, ha₂] at h₂
  refine ⟨?_, ?_, ?_⟩
  · simpa using h₀
  · simpa using h₁
  · simpa using h₂

/-- The three explicit bounds for a quadratic jet difference on its closed gap.

Math Workspace anchor: h-58e66d0bcf9941cd
-/
theorem quadratic_jet_gap_derivative_bounds (f : ℕ → ℝ → ℝ) {a b ε : ℝ} (hab : a < b)
    (h₀ : |f 0 b - (jetPolynomial 2 f a).eval b| ≤ ε * (b - a) ^ 2)
    (h₁ : |f 1 b - deriv (jetPolynomial 2 f a).eval b| ≤ ε * (b - a))
    (h₂ : |f 2 b - iteratedDeriv 2 (jetPolynomial 2 f a).eval b| ≤ ε) :
    ∀ x ∈ Icc a b,
      let Q := (jetPolynomial 2 f b - jetPolynomial 2 f a).eval
      |Q x| ≤ (5 / 2 : ℝ) * ε * (b - a) ^ 2 ∧
        |deriv Q x| ≤ 2 * ε * (b - a) ∧ |iteratedDeriv 2 Q x| ≤ ε := by
  intro x hx
  let ℓ := b - a
  let P := (jetPolynomial 2 f a).eval
  let Q := (jetPolynomial 2 f b - jetPolynomial 2 f a).eval
  let e₀ := f 0 b - P b
  let e₁ := f 1 b - deriv P b
  let e₂ := f 2 b - iteratedDeriv 2 P b
  have hLength : 0 < ℓ := sub_pos.mpr hab
  have hε : 0 ≤ ε := (abs_nonneg e₂).trans h₂
  have hDist : |x - b| ≤ ℓ := by
    rw [abs_of_nonpos (sub_nonpos.mpr hx.2)]
    change -(x - b) ≤ b - a
    linarith only [hx.1]
  have hLinear : |e₁ * (x - b)| ≤ ε * ℓ ^ 2 := by
    rw [abs_mul]
    calc
      _ ≤ (ε * ℓ) * ℓ :=
        mul_le_mul h₁ hDist (abs_nonneg _) (mul_nonneg hε hLength.le)
      _ = _ := by ring
  have hQuadratic : |(e₂ / 2) * (x - b) ^ 2| ≤ (ε / 2) * ℓ ^ 2 := by
    rw [abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_pow]
    exact mul_le_mul (div_le_div_of_nonneg_right h₂ (by norm_num))
      (pow_le_pow_left₀ (abs_nonneg _) hDist 2) (sq_nonneg _) (by positivity)
  have hFirstTerm : |e₂ * (x - b)| ≤ ε * ℓ := by
    rw [abs_mul]
    exact mul_le_mul h₂ hDist (abs_nonneg _) hε
  obtain ⟨hValue, hFirst, hSecond⟩ := quadratic_jet_gap_recentered f a b x
  change Q x = e₀ + e₁ * (x - b) + (e₂ / 2) * (x - b) ^ 2 at hValue
  change deriv Q x = e₁ + e₂ * (x - b) at hFirst
  change iteratedDeriv 2 Q x = e₂ at hSecond
  change |Q x| ≤ (5 / 2 : ℝ) * ε * ℓ ^ 2 ∧ |deriv Q x| ≤ 2 * ε * ℓ ∧
    |iteratedDeriv 2 Q x| ≤ ε
  refine ⟨?_, ?_, ?_⟩
  · rw [hValue]
    calc
      _ ≤ (|e₀| + |e₁ * (x - b)|) + |(e₂ / 2) * (x - b) ^ 2| :=
        (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ ≤ (ε * ℓ ^ 2 + ε * ℓ ^ 2) + (ε / 2) * ℓ ^ 2 :=
        add_le_add (add_le_add h₀ hLinear) hQuadratic
      _ = _ := by ring
  · rw [hFirst]
    calc
      _ ≤ |e₁| + |e₂ * (x - b)| := abs_add_le _ _
      _ ≤ ε * ℓ + ε * ℓ := add_le_add h₁ hFirstTerm
      _ = _ := by ring
  · rw [hSecond]
    exact h₂

end MathLibrary.Analysis.WhitneyFiniteOrder
