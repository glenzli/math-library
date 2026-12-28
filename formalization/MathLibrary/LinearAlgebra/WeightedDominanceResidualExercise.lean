import MathLibrary.LinearAlgebra.ComparisonMatrixInverseBounds
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases

namespace MathLibrary.LinearAlgebra

open Matrix
open scoped BigOperators Matrix.Norms.Operator NNReal

/-- The explicit diagonally dominant example attains the inverse operator-norm
bound. Its signed residual gives strictly smaller actual component errors and
a strictly smaller error norm.
Math Workspace anchor: h-1888960bdda13700 -/
theorem weighted_dominance_residual_exercise :
    let A : Matrix (Fin 2) (Fin 2) ℂ := !![4, -1; -2, 5]
    let C := entrywise_comparison_matrix A
    let w : Fin 2 → ℝ := fun _ => 1
    let δ := weighted_dominance_margin A w
    let r : Fin 2 → ℂ := ![1, -1]
    let e := A⁻¹ *ᵥ r
    let b := C⁻¹ *ᵥ (fun i => ‖r i‖)
    (∀ i, weighted_row_gap A w i = 3) ∧ δ = 3 ∧
      C.map Complex.ofReal = A ∧
      A⁻¹ = (18 : ℂ)⁻¹ • !![5, 1; 2, 4] ∧ C⁻¹ = (18 : ℝ)⁻¹ • !![5, 1; 2, 4] ∧
      (∀ i, ∑ j, ‖A⁻¹ i j‖ = 1 / 3) ∧ ‖A⁻¹‖ = 1 / 3 ∧
      weighted_operator_norm w A⁻¹ = 1 / δ ∧
      e = (18 : ℂ)⁻¹ • ![4, -2] ∧ b = (18 : ℝ)⁻¹ • ![6, 6] ∧
      (fun i => ‖e i‖) = ![(2 : ℝ) / 9, (1 : ℝ) / 9] ∧
      (∀ i, ‖e i‖ < b i) ∧ weighted_sup_norm w r = 1 ∧
      weighted_sup_norm w r / δ = 1 / 3 ∧ weighted_sup_norm w e = 2 / 9 ∧
      weighted_sup_norm w e < weighted_sup_norm w r / δ := by
  intro A C w δ r e b
  have hGaps (i : Fin 2) : weighted_row_gap A w i = 3 := by
    fin_cases i <;> norm_num [weighted_row_gap, Finset.univ_fin2, w, A]
  have hDelta : δ = 3 := by
    change Finset.univ.inf' Finset.univ_nonempty (weighted_row_gap A w) = 3
    simp [hGaps]
  have hW (i : Fin 2) : 0 < w i := by norm_num [w]
  have hDominant (i : Fin 2) :
      (∑ j ∈ Finset.univ.erase i, ‖A i j‖ * w j) < ‖A i i‖ * w i := by
    fin_cases i <;> norm_num [Finset.univ_fin2, w, A]
  obtain ⟨_, _, hUnit, hInverseBound⟩ := weighted_diagonal_dominance_inverse_bound hW hDominant
  have hC : C = !![4, -1; -2, 5] := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [C, A, entrywise_comparison_matrix]
  have hComplexify : C.map Complex.ofReal = A := by
    rw [hC]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [A]
  have hInvA : A⁻¹ = (18 : ℂ)⁻¹ • !![5, 1; 2, 4] := by
    apply Matrix.inv_eq_right_inv
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [A, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_two]
  have hInvC : C⁻¹ = (18 : ℝ)⁻¹ • !![5, 1; 2, 4] := by
    apply Matrix.inv_eq_right_inv
    rw [hC]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_two]
  have hRow (i : Fin 2) : ∑ j, ‖A⁻¹ i j‖ = 1 / 3 := by
    rw [hInvA]
    fin_cases i <;> norm_num [Fin.sum_univ_two, norm_mul, norm_inv]
  have hNNRow (i : Fin 2) : (∑ j, ‖A⁻¹ i j‖₊) = (1 / 3 : ℝ≥0) := by
    apply NNReal.eq
    simpa only [NNReal.coe_sum, coe_nnnorm, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
      using hRow i
  have hNormA : ‖A⁻¹‖ = 1 / 3 := by
    rw [Matrix.linfty_opNorm_def]
    simp [hNNRow, Finset.sup_const Finset.univ_nonempty]
  have hWeightedA : weighted_operator_norm w A⁻¹ = ‖A⁻¹‖ := by
    change ‖Matrix.diagonal (fun i => ((w i : ℂ)⁻¹)) * A⁻¹ *
      Matrix.diagonal (fun i => (w i : ℂ))‖ = ‖A⁻¹‖
    simp [w]
  have hInverseEquality : weighted_operator_norm w A⁻¹ = 1 / δ := by
    refine le_antisymm hInverseBound ?_
    change 1 / δ ≤ weighted_operator_norm w A⁻¹
    rw [hWeightedA, hNormA, hDelta]
  have hError : e = (18 : ℂ)⁻¹ • ![4, -2] := by
    change A⁻¹ *ᵥ r = _
    rw [hInvA]
    funext i
    fin_cases i <;> norm_num [r, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hBound : b = (18 : ℝ)⁻¹ • ![6, 6] := by
    change C⁻¹ *ᵥ (fun i => ‖r i‖) = _
    rw [hInvC]
    funext i
    fin_cases i <;> norm_num [r, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hAbs : (fun i => ‖e i‖) = ![(2 : ℝ) / 9, (1 : ℝ) / 9] := by
    rw [hError]
    funext i
    fin_cases i <;> norm_num [norm_mul, norm_inv]
  have hStrict (i : Fin 2) : ‖e i‖ < b i := by
    change (fun j => ‖e j‖) i < b i
    rw [hAbs, hBound]
    fin_cases i <;> norm_num
  have hWeightNorm (x : Fin 2 → ℂ) : weighted_sup_norm w x = ‖x‖ := by
    change ‖Matrix.diagonal (fun i => ((w i : ℂ)⁻¹)) *ᵥ x‖ = ‖x‖
    simp [w]
  have hRNorm : weighted_sup_norm w r = 1 := by
    rw [hWeightNorm]
    apply le_antisymm
    · rw [pi_norm_le_iff_of_nonempty]
      intro i
      fin_cases i <;> norm_num [r]
    · simpa [r] using norm_le_pi_norm r (0 : Fin 2)
  have hENorm : weighted_sup_norm w e = 2 / 9 := by
    rw [hWeightNorm]
    apply le_antisymm
    · rw [pi_norm_le_iff_of_nonempty]
      intro i
      change (fun j => ‖e j‖) i ≤ _
      rw [hAbs]
      fin_cases i <;> norm_num
    · have hZero : ‖e 0‖ = 2 / 9 := congrFun hAbs 0
      rw [← hZero]
      exact norm_le_pi_norm e 0
  have hNormBound : weighted_sup_norm w r / δ = 1 / 3 := by rw [hRNorm, hDelta]
  exact ⟨hGaps, hDelta, hComplexify, hInvA, hInvC, hRow, hNormA, hInverseEquality,
    hError, hBound, hAbs, hStrict, hRNorm, hNormBound, hENorm, by rw [hENorm, hNormBound]; norm_num⟩

end MathLibrary.LinearAlgebra
