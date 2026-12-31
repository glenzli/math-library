import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace MathLibrary.UncertaintyQuantification

noncomputable section

/-- The sampling variance for the exercise's corrections of variances 4 and 1. -/
def twoLevelVariance (n₀ n₁ : ℝ) : ℝ := 4 / n₀ + 1 / n₁

/-- The work for the two levels of costs 1 and 4 per sample. -/
def twoLevelCost (n₀ n₁ : ℝ) : ℝ := n₀ + 4 * n₁

theorem two_level_budget_optimal (n₀ n₁ : ℝ) (h₀ : 0 < n₀) (h₁ : 0 < n₁)
    (hBudget : twoLevelVariance n₀ n₁ ≤ 1 / 4) :
    64 ≤ twoLevelCost n₀ n₁ ∧
      (twoLevelCost n₀ n₁ = 64 ↔ (n₀, n₁) = (32, 8)) := by
  have hGap : twoLevelVariance n₀ n₁ * twoLevelCost n₀ n₁ - 16 =
      (n₀ - 4 * n₁) ^ 2 / (n₀ * n₁) := by
    unfold twoLevelVariance twoLevelCost
    field_simp [h₀.ne', h₁.ne']
    ring
  have hCost : 0 ≤ twoLevelCost n₀ n₁ := by
    unfold twoLevelCost
    linarith
  have hUpper := mul_le_mul_of_nonneg_right hBudget hCost
  have hLower : 0 ≤ twoLevelVariance n₀ n₁ * twoLevelCost n₀ n₁ - 16 :=
    hGap.symm ▸ div_nonneg (sq_nonneg _) (mul_nonneg h₀.le h₁.le)
  refine ⟨by linarith, ?_⟩
  constructor
  · intro hEqual
    rw [hEqual] at hUpper hLower hGap
    have hQuot : (n₀ - 4 * n₁) ^ 2 / (n₀ * n₁) = 0 := by linarith
    have hSq := (div_eq_iff (mul_ne_zero h₀.ne' h₁.ne')).mp hQuot
    have hRelation := sq_eq_zero_iff.mp (hSq.trans (zero_mul _))
    change n₀ + 4 * n₁ = 64 at hEqual
    exact Prod.ext (by linarith) (by linarith)
  · intro h
    rcases Prod.mk.inj h with ⟨rfl, rfl⟩
    norm_num [twoLevelCost]

/-- Math Workspace anchor: h-3bf5ddc28af9a44c

Exercise 10.2. The continuous optimum uses both the full variance allowance and
integer sample counts. -/
theorem two_level_allocation_exercise :
    (∀ r s : ℝ, 0 ≤ r → 0 ≤ s → r ^ 2 = 4 * 1 → s ^ 2 = 1 * 4 → r + s = 4) ∧
    (4 / (1 / 4) : ℝ) = 16 ∧
    (∀ n₀ n₁ : ℝ, 0 < n₀ → 0 < n₁ → twoLevelVariance n₀ n₁ ≤ 1 / 4 →
      64 ≤ twoLevelCost n₀ n₁ ∧ (twoLevelCost n₀ n₁ = 64 ↔ (n₀, n₁) = (32, 8))) ∧
    ∃ n₀ n₁ : ℕ, n₀ = 32 ∧ n₁ = 8 ∧ 0 < n₀ ∧ 0 < n₁ ∧
      twoLevelVariance n₀ n₁ = 1 / 4 ∧ twoLevelCost n₀ n₁ = 64 := by
  refine ⟨?_, by norm_num, two_level_budget_optimal, 32, 8, ?_⟩
  · intro r s hr hs hrSq hsSq
    have hrFactor : (r - 2) * (r + 2) = 0 := by nlinarith only [hrSq]
    have hsFactor : (s - 2) * (s + 2) = 0 := by nlinarith only [hsSq]
    have hrRoot := (mul_eq_zero.mp hrFactor).resolve_right (by linarith)
    have hsRoot := (mul_eq_zero.mp hsFactor).resolve_right (by linarith)
    linarith
  · norm_num [twoLevelVariance, twoLevelCost]

end

end MathLibrary.UncertaintyQuantification
