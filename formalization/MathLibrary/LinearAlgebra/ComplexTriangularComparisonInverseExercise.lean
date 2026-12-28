import MathLibrary.LinearAlgebra.ComparisonMatrixInverseBounds
import MathLibrary.LinearAlgebra.NonnegativeMatrixSpectralWeights
import Mathlib.FieldTheory.IsAlgClosed.Spectrum
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases

namespace MathLibrary.LinearAlgebra

open Matrix
open scoped BigOperators ENNReal NNReal

/-- For the given complex upper triangular matrix, all four entries attain the
comparison-inverse bound. The normalized comparison is square zero.
Math Workspace anchor: h-115242ae76d4bbc8 -/
theorem complex_triangular_comparison_inverse_exercise :
    let A : Matrix (Fin 2) (Fin 2) ℂ := !![2, 1 + Complex.I; 0, 3]
    let C := entrywise_comparison_matrix A
    let B : Matrix (Fin 2) (Fin 2) ℝ := !![0, Real.sqrt 2 / 2; 0, 0]
    ‖(1 : ℂ) + Complex.I‖ = Real.sqrt 2 ∧
      C = !![2, -Real.sqrt 2; 0, 3] ∧
      (∀ i j, B i j = if i = j then 0 else ‖A i j‖ / ‖A i i‖) ∧
      B ^ 2 = 0 ∧ realMatrixSpectralRadius B = 0 ∧
      IsUnit A ∧ IsUnit C ∧ C⁻¹ = !![1 / 2, Real.sqrt 2 / 6; 0, 1 / 3] ∧
      A⁻¹ = !![1 / 2, -(1 + Complex.I) / 6; 0, 1 / 3] ∧
      (∀ i j, ‖A⁻¹ i j‖ ≤ C⁻¹ i j) ∧
      ∀ i j, ‖A⁻¹ i j‖ = C⁻¹ i j := by
  intro A C B
  have hNorm : ‖(1 : ℂ) + Complex.I‖ = Real.sqrt 2 := by
    rw [Complex.norm_eq_sqrt_sq_add_sq]
    norm_num
  have hC : C = !![2, -Real.sqrt 2; 0, 3] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [C, A, entrywise_comparison_matrix, hNorm]
  have hB (i j : Fin 2) : B i j = if i = j then 0 else ‖A i j‖ / ‖A i i‖ := by
    fin_cases i <;> fin_cases j <;> norm_num [A, B, hNorm]
  have hBSq : B ^ 2 = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [B, pow_two, Matrix.mul_apply, Fin.sum_univ_two]
  let K := B.map Complex.ofReal
  have hKSq : K ^ 2 = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [K, B, pow_two, Matrix.mul_apply, Fin.sum_univ_two]
  have hSpectrum (z : ℂ) (hz : z ∈ spectrum ℂ K) : z = 0 := by
    have h := spectrum.pow_mem_pow K 2 hz
    rw [hKSq, spectrum.zero_eq, Set.mem_singleton_iff] at h
    exact eq_zero_of_pow_eq_zero h
  have hRadius : realMatrixSpectralRadius B = 0 := by
    change (spectralRadius ℂ K).toReal = 0
    have hr : spectralRadius ℂ K = 0 := by
      unfold spectralRadius
      refine le_antisymm (iSup₂_le fun z hz => ?_) bot_le
      rw [hSpectrum z hz]
      simp
    rw [hr, ENNReal.toReal_zero]
  have hSqrt : Real.sqrt 2 < 2 := (Real.sqrt_lt' (by norm_num : (0 : ℝ) < 2)).mpr (by norm_num)
  have hRows (i : Fin 2) : (∑ j ∈ Finset.univ.erase i, ‖A i j‖) < ‖A i i‖ := by
    fin_cases i <;> norm_num [A, Finset.univ_fin2, hNorm, hSqrt]
  obtain ⟨hAUnit, hCUnit, _, _, hEntryBound⟩ :=
    comparison_matrix_inverse_bounds A (fun _ => 1) (fun _ => by norm_num)
      (fun i => by simpa only [mul_one] using hRows i)
  have hInvC : C⁻¹ = !![1 / 2, Real.sqrt 2 / 6; 0, 1 / 3] := by
    apply Matrix.inv_eq_right_inv
    rw [hC]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_two]
    all_goals ring
  have hInvA : A⁻¹ = !![1 / 2, -(1 + Complex.I) / 6; 0, 1 / 3] := by
    apply Matrix.inv_eq_right_inv
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [A, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_two]
    all_goals ring
  have hEquality (i j : Fin 2) : ‖A⁻¹ i j‖ = C⁻¹ i j := by
    rw [hInvA, hInvC]
    fin_cases i <;> fin_cases j <;> norm_num [norm_div, hNorm]
    rw [← neg_add, norm_neg, add_comm Complex.I 1, hNorm]
  exact ⟨hNorm, hC, hB, hBSq, hRadius, hAUnit, hCUnit, hInvC, hInvA, hEntryBound, hEquality⟩

end MathLibrary.LinearAlgebra
