import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace MathLibrary.Analysis

/-- The sharp constant in (35.3), with interval length `ℓ`,
height residual `R` and endpoint slope difference `Δ`. -/
noncomputable def endpointOptimalSlopeConstant (ℓ R Δ : ℝ) : ℝ :=
  (2 * |R| + Real.sqrt (4 * R ^ 2 + ℓ ^ 2 * Δ ^ 2)) / ℓ ^ 2

theorem endpointOptimalSlopeConstant_nonneg (ℓ R Δ : ℝ) :
    0 ≤ endpointOptimalSlopeConstant ℓ R Δ := by
  unfold endpointOptimalSlopeConstant
  positivity

private theorem endpoint_residual_bound_iff_quadratic {ℓ R Δ M : ℝ} (hM : 0 < M) :
    |R| ≤ M * ℓ ^ 2 / 4 - Δ ^ 2 / (4 * M) ↔
      0 ≤ ℓ ^ 2 * M ^ 2 - 4 * |R| * M - Δ ^ 2 := by
  have hM4 : 0 < 4 * M := by positivity
  rw [show M * ℓ ^ 2 / 4 - Δ ^ 2 / (4 * M) = (ℓ ^ 2 * M ^ 2 - Δ ^ 2) / (4 * M) by
    field_simp [hM.ne'], le_div_iff₀ hM4]
  constructor <;> intro h <;> nlinarith only [h]

private theorem endpoint_quadratic_iff_optimal_le {ℓ R Δ M : ℝ} (hℓ : 0 < ℓ) (hM : 0 < M) :
    0 ≤ ℓ ^ 2 * M ^ 2 - 4 * |R| * M - Δ ^ 2 ↔ endpointOptimalSlopeConstant ℓ R Δ ≤ M := by
  let D := 4 * R ^ 2 + ℓ ^ 2 * Δ ^ 2
  let S := Real.sqrt D
  let A := ℓ ^ 2 * M - 2 * |R|
  have hℓ₂ : 0 < ℓ ^ 2 := sq_pos_of_pos hℓ
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  have hS₂ : S ^ 2 = D := Real.sq_sqrt hD
  have hRadical : 2 * |R| ≤ S := by
    apply (Real.le_sqrt (by positivity) hD).mpr
    dsimp only [D]
    rw [mul_pow, sq_abs]
    have hProduct : 0 ≤ ℓ ^ 2 * Δ ^ 2 := mul_nonneg (sq_nonneg _) (sq_nonneg _)
    linarith only [hProduct]
  have hSum : 0 < A + S := by
    dsimp only [A]
    linarith only [hRadical, mul_pos hℓ₂ hM]
  have hFactor : (A - S) * (A + S) = ℓ ^ 2 * (ℓ ^ 2 * M ^ 2 - 4 * |R| * M - Δ ^ 2) := by
    calc
      _ = A ^ 2 - S ^ 2 := by ring
      _ = _ := by
        rw [hS₂]
        dsimp only [A, D]
        rw [← sq_abs R]
        ring
  have hThreshold : endpointOptimalSlopeConstant ℓ R Δ ≤ M ↔ 0 ≤ A - S := by
    unfold endpointOptimalSlopeConstant
    rw [div_le_iff₀ hℓ₂]
    change 2 * |R| + S ≤ M * ℓ ^ 2 ↔ 0 ≤ ℓ ^ 2 * M - 2 * |R| - S
    rw [mul_comm M (ℓ ^ 2)]
    constructor <;> intro h <;> linarith only [h]
  rw [hThreshold]
  constructor
  · intro h
    apply nonneg_of_mul_nonneg_left ?_ hSum
    rw [hFactor]
    exact mul_nonneg hℓ₂.le h
  · intro h
    apply nonneg_of_mul_nonneg_right ?_ hℓ₂
    rw [← hFactor]
    exact mul_nonneg h hSum.le

/-- For a positive bound and a positive length, the residual inequality
already forces the endpoint slope condition. -/
theorem endpoint_slope_difference_le_of_residual_bound {ℓ R Δ M : ℝ}
    (hℓ : 0 < ℓ) (hM : 0 < M)
    (hResidual : |R| ≤ M * ℓ ^ 2 / 4 - Δ ^ 2 / (4 * M)) :
    |Δ| ≤ M * ℓ := by
  have hQuadratic := (endpoint_residual_bound_iff_quadratic hM).mp hResidual
  have hTerm : 0 ≤ 4 * |R| * M := by positivity
  apply (sq_le_sq₀ (abs_nonneg _) (mul_nonneg hM.le hℓ.le)).mp
  rw [sq_abs]
  nlinarith only [hQuadratic, hTerm]

/-- Conditions (35.2) are exactly the bounds above the sharp constant (35.3)
when the proposed derivative Lipschitz constant is positive. -/
theorem endpoint_slope_and_residual_bounds_iff_optimal_le {ℓ R Δ M : ℝ}
    (hℓ : 0 < ℓ) (hM : 0 < M) :
    (|Δ| ≤ M * ℓ ∧ |R| ≤ M * ℓ ^ 2 / 4 - Δ ^ 2 / (4 * M)) ↔
      endpointOptimalSlopeConstant ℓ R Δ ≤ M := by
  have hResidual := (endpoint_residual_bound_iff_quadratic (ℓ := ℓ) (R := R) (Δ := Δ) hM).trans
    (endpoint_quadratic_iff_optimal_le hℓ hM)
  constructor
  · intro h
    exact hResidual.mp h.2
  · intro h
    have hR := hResidual.mpr h
    exact ⟨endpoint_slope_difference_le_of_residual_bound hℓ hM hR, hR⟩

/-- The zero optimal constant is precisely the zero residual and zero
slope difference case. -/
theorem endpointOptimalSlopeConstant_eq_zero_iff {ℓ R Δ : ℝ} (hℓ : 0 < ℓ) :
    endpointOptimalSlopeConstant ℓ R Δ = 0 ↔ R = 0 ∧ Δ = 0 := by
  rw [endpointOptimalSlopeConstant, div_eq_zero_iff, or_iff_left (sq_pos_of_pos hℓ).ne']
  constructor
  · intro h
    have hRadicalNonneg := Real.sqrt_nonneg (4 * R ^ 2 + ℓ ^ 2 * Δ ^ 2)
    have hAbs : |R| = 0 := by linarith only [h, hRadicalNonneg, abs_nonneg R]
    have hRadical : Real.sqrt (4 * R ^ 2 + ℓ ^ 2 * Δ ^ 2) = 0 := by
      linarith only [h, hAbs]
    have hD := (Real.sqrt_eq_zero (by positivity : 0 ≤ 4 * R ^ 2 + ℓ ^ 2 * Δ ^ 2)).mp hRadical
    refine ⟨abs_eq_zero.mp hAbs, ?_⟩
    by_contra hΔ
    have hPositive := mul_pos (sq_pos_of_pos hℓ) (sq_pos_of_ne_zero hΔ)
    nlinarith only [hD, hPositive, sq_nonneg R]
  · rintro ⟨rfl, rfl⟩
    simp

/-- In endpoint variables the zero branch is exactly affine data. -/
theorem endpointOptimalSlopeConstant_eq_zero_iff_affine_data
    {ℓ a b u v : ℝ} (hℓ : 0 < ℓ) :
    endpointOptimalSlopeConstant ℓ (b - a - ℓ * (u + v) / 2) (v - u) = 0 ↔
      u = v ∧ b - a = ℓ * u := by
  rw [endpointOptimalSlopeConstant_eq_zero_iff hℓ]
  constructor
  · rintro ⟨hHeight, hSlope⟩
    have huv := (sub_eq_zero.mp hSlope).symm
    rw [← huv] at hHeight
    exact ⟨huv, by linarith only [hHeight]⟩
  · rintro ⟨rfl, hHeight⟩
    exact ⟨by linarith only [hHeight], sub_self _⟩

end MathLibrary.Analysis
