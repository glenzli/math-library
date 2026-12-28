import MathLibrary.LinearAlgebra.ComparisonMatrixInverseBounds
import MathLibrary.LinearAlgebra.NonnegativeMatrixSpectralWeights
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FinCases

namespace MathLibrary.LinearAlgebra

open Matrix Polynomial
open scoped BigOperators ENNReal NNReal

/-- This two-by-two matrix is invertible for every positive parameter.
There is no strictly dominant positive row weighting.
Its normalized nonnegative comparison has spectral radius one.
Math Workspace anchor: h-e9974b1e0937d222 -/
theorem strict_weighted_dominance_counterexample_exercise (h : ℝ) (hh : 0 < h) :
    let A : Matrix (Fin 2) (Fin 2) ℂ := !![1, (h : ℂ); -((h : ℂ)⁻¹), 1]
    let B : Matrix (Fin 2) (Fin 2) ℝ := !![0, h; h⁻¹, 0]
    let StrictRows := fun w : Fin 2 → ℝ =>
      ∀ i, (∑ j ∈ Finset.univ.erase i, ‖A i j‖ * w j) < ‖A i i‖ * w i
    A.det = 2 ∧ IsUnit A ∧
      (∀ w, StrictRows w ↔ h * w 1 < w 0 ∧ h⁻¹ * w 0 < w 1) ∧
      (¬ ∃ w, (∀ i, 0 < w i) ∧ StrictRows w) ∧
      (∀ i j, B i j = if i = j then 0 else ‖A i j‖ / ‖A i i‖) ∧
      (∀ i j, 0 ≤ B i j) ∧ entrywise_comparison_matrix A = 1 - B ∧
      B ^ 2 = 1 ∧ spectrum ℂ (B.map Complex.ofReal) = {1, -1} ∧
      realMatrixSpectralRadius B = 1 ∧
      ¬ ∃ w : Fin 2 → ℝ, (∀ i, 0 < w i) ∧ ∀ i, (B *ᵥ w) i < w i := by
  intro A B StrictRows
  have hc : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh.ne'
  have hDet : A.det = 2 := by
    rw [Matrix.det_fin_two]
    norm_num [A, mul_neg, mul_inv_cancel₀ hc]
  have hUnit : IsUnit A := (Matrix.isUnit_iff_isUnit_det A).mpr <| by rw [hDet]; norm_num
  have hRows (w : Fin 2 → ℝ) : StrictRows w ↔ h * w 1 < w 0 ∧ h⁻¹ * w 0 < w 1 := by
    simp [StrictRows, Fin.forall_fin_two, Finset.univ_fin2, A, abs_of_nonneg hh.le, norm_inv]
  have hNoRows : ¬ ∃ w, (∀ i, 0 < w i) ∧ StrictRows w := by
    rintro ⟨w, _, hw⟩
    obtain ⟨hLeft, hRight⟩ := (hRows w).mp hw
    have hContradiction := mul_lt_mul_of_pos_left hRight hh
    rw [← mul_assoc, mul_inv_cancel₀ hh.ne', one_mul] at hContradiction
    exact lt_asymm hLeft hContradiction
  have hNormalized (i j : Fin 2) :
      B i j = if i = j then 0 else ‖A i j‖ / ‖A i i‖ := by
    fin_cases i <;> fin_cases j <;> norm_num [A, B, abs_of_nonneg hh.le, norm_inv]
  have hNonnegative (i j : Fin 2) : 0 ≤ B i j := by
    rw [hNormalized]
    split_ifs
    · exact le_rfl
    · exact div_nonneg (norm_nonneg _) (norm_nonneg _)
  have hComparison : entrywise_comparison_matrix A = 1 - B := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [A, B, entrywise_comparison_matrix, Matrix.one_apply, abs_of_nonneg hh.le, norm_inv]
  have hBSquare : B ^ 2 = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [B, pow_two, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_two,
        inv_mul_cancel₀ hh.ne', mul_inv_cancel₀ hh.ne']
  let C := B.map Complex.ofReal
  have hC : C = !![0, (h : ℂ); (h : ℂ)⁻¹, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [C, B]
  have hCharpoly : C.charpoly = (X - Polynomial.C 1) * (X - Polynomial.C (-1)) := by
    rw [hC, Matrix.charpoly_fin_two]
    norm_num [Matrix.trace, Matrix.det_fin_two, Fin.sum_univ_two, mul_inv_cancel₀ hc]
    ring
  have hSpectrum : spectrum ℂ C = {1, -1} := by
    ext z
    rw [Matrix.mem_spectrum_iff_isRoot_charpoly, hCharpoly]
    simp only [Polynomial.IsRoot, eval_mul, eval_sub, eval_X, eval_C, mul_eq_zero,
      sub_eq_zero, Set.mem_insert_iff, Set.mem_singleton_iff]
  have hRadius : realMatrixSpectralRadius B = 1 := by
    change (spectralRadius ℂ C).toReal = 1
    have hr : spectralRadius ℂ C = 1 := by
      unfold spectralRadius
      refine le_antisymm (iSup₂_le fun z hz => ?_) (le_iSup₂_of_le (1 : ℂ) ?_ ?_)
      · rw [hSpectrum] at hz
        rcases (show z = 1 ∨ z = -1 by simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hz)
          with rfl | rfl <;> simp
      · simp [hSpectrum]
      · simp
    rw [hr, ENNReal.toReal_one]
  have hNoNormalized : ¬ ∃ w : Fin 2 → ℝ, (∀ i, 0 < w i) ∧ ∀ i, (B *ᵥ w) i < w i := by
    intro hw
    have := (nonnegative_matrix_positive_weight_iff_radius_lt_one hNonnegative).mp hw
    exact (lt_irrefl (1 : ℝ)) (hRadius ▸ this)
  exact ⟨hDet, hUnit, hRows, hNoRows, hNormalized, hNonnegative, hComparison, hBSquare,
    hSpectrum, hRadius, hNoNormalized⟩

end MathLibrary.LinearAlgebra
