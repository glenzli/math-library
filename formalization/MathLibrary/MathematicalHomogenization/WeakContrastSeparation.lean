import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Separation of equal-covariance conductivities from the cubic term -/

set_option autoImplicit false

namespace MathLibrary.MathematicalHomogenization

/-- Exercise 19.5. For the two dimensionless scalars of (19.2), arbitrary
remainders satisfying the stated fourth-order bounds still give a positive
cubic gap, also after converting back to physical conductivity.
Math Workspace anchor: h-644050c09cfc3abe -/
theorem weak_contrast_scalar_gap {ε a₀ rPlus rMinus : ℝ}
    (hε : 0 < ε) (hεUpper : ε ≤ 1 / 128) (ha₀ : 0 < a₀)
    (hrPlus : |rPlus| ≤ 32 * ε ^ 4 / (1 - 4 * ε)) (hrMinus : |rMinus| ≤ 32 * ε ^ 4 / (1 - 4 * ε)) :
    let aPlus := 1 - ε ^ 2 + 3 / 4 * ε ^ 3 + rPlus
    let aMinus := 1 - ε ^ 2 - 3 / 4 * ε ^ 3 + rMinus
    (3 / 2 - 64 * ε / (1 - 4 * ε)) * ε ^ 3 ≤ aPlus - aMinus ∧
    0 < 61 / 62 * ε ^ 3 ∧ 61 / 62 * ε ^ 3 ≤ aPlus - aMinus ∧
    0 < a₀ * (61 / 62 * ε ^ 3) ∧ a₀ * (61 / 62 * ε ^ 3) ≤ a₀ * aPlus - a₀ * aMinus := by
  let aPlus := 1 - ε ^ 2 + 3 / 4 * ε ^ 3 + rPlus
  let aMinus := 1 - ε ^ 2 - 3 / 4 * ε ^ 3 + rMinus
  have hden : 0 < 1 - 4 * ε := by linarith
  have hscaled : 64 * ε / (1 - 4 * ε) ≤ 16 / 31 := by
    rw [div_le_iff₀ hden]
    linarith
  have hgap : (3 / 2 - 64 * ε / (1 - 4 * ε)) * ε ^ 3 ≤ aPlus - aMinus := by
    calc
      _ = 3 / 2 * ε ^ 3 - 2 * (32 * ε ^ 4 / (1 - 4 * ε)) := by ring
      _ ≤ aPlus - aMinus := by
        have hplus := (abs_le.mp hrPlus).1
        have hminus := (abs_le.mp hrMinus).2
        dsimp [aPlus, aMinus]
        linarith
  have hcubic : 61 / 62 * ε ^ 3 ≤ aPlus - aMinus := by
    refine (mul_le_mul_of_nonneg_right ?_ (pow_nonneg hε.le 3)).trans hgap
    linarith
  have hpositive : 0 < 61 / 62 * ε ^ 3 := by
    exact mul_pos (by norm_num) (pow_pos hε 3)
  refine ⟨hgap, hpositive, hcubic, mul_pos ha₀ hpositive, ?_⟩
  rw [← mul_sub]
  exact mul_le_mul_of_nonneg_left hcubic ha₀.le

end MathLibrary.MathematicalHomogenization
