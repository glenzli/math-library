import MathLibrary.MathematicalHomogenization.FiniteLayerMeans
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-! # A vanishing cubic corrector coefficient can leave a fourth-order term -/

set_option autoImplicit false

open scoped BigOperators

namespace MathLibrary.MathematicalHomogenization

noncomputable section

/-- Thickness fractions of the three-layer contrast example. -/
def symmetricLayerFractions : Fin 3 → ℝ := ![1 / 8, 3 / 4, 1 / 8]

/-- Dimensionless contrast of each of the three layers. -/
def symmetricLayerContrast : Fin 3 → ℝ := ![-2, 0, 2]

/-- Exact normal conductivity of the three layers, divided by the reference conductivity. -/
def symmetricLayerResponse (ε : ℝ) : ℝ :=
  weightedLayerHarmonic symmetricLayerFractions (fun i => 1 + ε * symmetricLayerContrast i)

private theorem symmetric_layer_response_formula {ε : ℝ} (hε : 0 < ε) (hεUpper : ε ≤ 1 / 8) :
    symmetricLayerResponse ε = 1 - ε ^ 2 - 3 * ε ^ 4 / (1 - 3 * ε ^ 2) := by
  have hPlus : 0 < 1 + ε * 2 := by linarith
  have hεSq : ε ^ 2 ≤ (1 / 8 : ℝ) ^ 2 :=
    (sq_le_sq₀ hε.le (by norm_num)).mpr hεUpper
  have hFour : 0 < 1 - 4 * ε ^ 2 := by linarith
  have hThree : 0 < 1 - 3 * ε ^ 2 := by linarith
  rw [symmetricLayerResponse, weightedLayerHarmonic, Fin.sum_univ_three]
  change ((1 / 8) / (1 + ε * (-2)) + (3 / 4) / (1 + ε * 0) +
    (1 / 8) / (1 + ε * 2))⁻¹ = _
  rw [mul_zero, add_zero]
  have hWeighted : (1 / 8) / (1 + ε * (-2)) + (3 / 4) / 1 + (1 / 8) / (1 + ε * 2) =
      (1 - 3 * ε ^ 2) / (1 - 4 * ε ^ 2) := by
    have hMinus' : 1 - ε * 2 ≠ 0 := ne_of_gt (by linarith)
    have hFour' : 1 - ε ^ 2 * 4 ≠ 0 := ne_of_gt (by linarith)
    rw [show 1 + ε * (-2) = 1 - ε * 2 by ring]
    field_simp [hMinus', hPlus.ne', hFour.ne', hFour']
    ring
  rw [hWeighted, inv_div]
  have hThree' : 1 - ε ^ 2 * 3 ≠ 0 := ne_of_gt (by linarith)
  field_simp [hThree.ne', hThree']
  ring

/-- Exercise 18.4. The numerical bound follows from (18.2). An explicit
three-layer example with variance one has zero cubic coefficient and a
strictly nonzero fourth-order remainder, excluding a fifth-order bound.
Math Workspace anchor: h-76c3645b2460c694 -/
theorem fourth_order_corrector_remainder :
    (∀ β r : ℝ, 0 ≤ β → β ≤ 2 → r ≤ (1 / 8) ^ 4 * β ^ 2 / (1 - (1 / 8) * β) →
      r ≤ 1 / 768) ∧
    (∀ i, 0 < symmetricLayerFractions i) ∧ (∑ i, symmetricLayerFractions i) = 1 ∧
    (∀ i, |symmetricLayerContrast i| ≤ 2) ∧
    (∑ i, symmetricLayerFractions i * symmetricLayerContrast i) = 0 ∧
    (∑ i, symmetricLayerFractions i * symmetricLayerContrast i ^ 2) = 1 ∧
    (∑ i, symmetricLayerFractions i * symmetricLayerContrast i ^ 3) = 0 ∧
    (∀ ε : ℝ, 0 < ε → ε ≤ 1 / 8 →
      (∀ i, 0 < 1 + ε * symmetricLayerContrast i) ∧
      symmetricLayerResponse ε - (1 - ε ^ 2) = -3 * ε ^ 4 / (1 - 3 * ε ^ 2)) ∧
    (∀ C δ : ℝ, 0 < δ → ∃ ε : ℝ, 0 < ε ∧ ε < δ ∧ ε ≤ 1 / 8 ∧
      C * ε ^ 5 < |symmetricLayerResponse ε - (1 - ε ^ 2)|) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro β r hβ hβUpper hr
    have hDen : 0 < 1 - (1 / 8 : ℝ) * β := by linarith
    have hβSq : β ^ 2 ≤ (2 : ℝ) ^ 2 := (sq_le_sq₀ hβ (by norm_num)).mpr hβUpper
    apply hr.trans
    rw [div_le_iff₀ hDen]
    linarith
  · intro i
    fin_cases i <;> norm_num [symmetricLayerFractions]
  · rw [Fin.sum_univ_three]
    change (1 / 8 : ℝ) + 3 / 4 + 1 / 8 = 1
    norm_num
  · intro i
    fin_cases i <;> norm_num [symmetricLayerContrast]
  · rw [Fin.sum_univ_three]
    change (1 / 8 : ℝ) * (-2) + (3 / 4) * 0 + (1 / 8) * 2 = 0
    norm_num
  · rw [Fin.sum_univ_three]
    change (1 / 8 : ℝ) * (-2) ^ 2 + (3 / 4) * 0 ^ 2 + (1 / 8) * 2 ^ 2 = 1
    norm_num
  · rw [Fin.sum_univ_three]
    change (1 / 8 : ℝ) * (-2) ^ 3 + (3 / 4) * 0 ^ 3 + (1 / 8) * 2 ^ 3 = 0
    norm_num
  · intro ε hε hεUpper
    refine ⟨?_, ?_⟩
    · intro i
      fin_cases i <;> simp [symmetricLayerContrast] <;> linarith
    · rw [symmetric_layer_response_formula hε hεUpper]
      ring
  · intro C δ hδ
    let ε := min (δ / 2) (min (1 / 8) ((|C| + 1)⁻¹))
    have hC : 0 < |C| + 1 := by linarith [abs_nonneg C]
    have hε : 0 < ε := lt_min (by linarith) (lt_min (by norm_num) (inv_pos.mpr hC))
    have hεLt : ε < δ := (min_le_left _ _).trans_lt (by linarith)
    have hεUpper : ε ≤ 1 / 8 := (min_le_right _ _).trans (min_le_left _ _)
    have hεSmall : ε ≤ (|C| + 1)⁻¹ := (min_le_right _ _).trans (min_le_right _ _)
    have hScale : C * ε ≤ 1 := calc
      C * ε ≤ |C| * ε := mul_le_mul_of_nonneg_right (le_abs_self _) hε.le
      _ ≤ (|C| + 1) * ε := mul_le_mul_of_nonneg_right (by linarith) hε.le
      _ ≤ (|C| + 1) * (|C| + 1)⁻¹ := mul_le_mul_of_nonneg_left hεSmall hC.le
      _ = 1 := mul_inv_cancel₀ hC.ne'
    have hεSq : ε ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := (sq_le_sq₀ hε.le (by norm_num)).mpr hεUpper
    have hDen : 0 < 1 - 3 * ε ^ 2 := by linarith
    have hEpsPow : 0 < ε ^ 4 := pow_pos hε 4
    have hCoeff : (1 : ℝ) ≤ 1 / (1 - 3 * ε ^ 2) := by
      rw [le_div_iff₀ hDen, one_mul]
      nlinarith [sq_nonneg ε]
    have hAbs : |symmetricLayerResponse ε - (1 - ε ^ 2)| = 3 * ε ^ 4 / (1 - 3 * ε ^ 2) := by
      rw [symmetric_layer_response_formula hε hεUpper]
      rw [show 1 - ε ^ 2 - 3 * ε ^ 4 / (1 - 3 * ε ^ 2) - (1 - ε ^ 2) =
        -(3 * ε ^ 4 / (1 - 3 * ε ^ 2)) by ring, abs_neg, abs_of_pos]
      exact div_pos (mul_pos (by norm_num) hEpsPow) hDen
    refine ⟨ε, hε, hεLt, hεUpper, ?_⟩
    rw [hAbs]
    calc
      C * ε ^ 5 = (C * ε) * ε ^ 4 := by ring
      _ ≤ 1 * ε ^ 4 := mul_le_mul_of_nonneg_right hScale hEpsPow.le
      _ < 3 * ε ^ 4 := mul_lt_mul_of_pos_right (by norm_num) hEpsPow
      _ = (3 * ε ^ 4) * 1 := (mul_one _).symm
      _ ≤ (3 * ε ^ 4) * (1 / (1 - 3 * ε ^ 2)) :=
        mul_le_mul_of_nonneg_left hCoeff (mul_nonneg (by norm_num) hEpsPow.le)
      _ = 3 * ε ^ 4 / (1 - 3 * ε ^ 2) := by ring

end

end MathLibrary.MathematicalHomogenization
