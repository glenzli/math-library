import MathLibrary.LinearAlgebra.NonnegativeMatrixSpectralWeights
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases

namespace MathLibrary.LinearAlgebra

open Matrix Polynomial
open scoped BigOperators ENNReal NNReal

/-- The exact normalized spectral radius and a strict positive weighting for
the specified two-by-two matrix.
Math Workspace anchor: h-cc2dcee04bd4219f -/
theorem normalized_dominance_witness_exercise :
    let A : Matrix (Fin 2) (Fin 2) ℂ := !![2, 3; 1, 2]
    let B : Matrix (Fin 2) (Fin 2) ℝ := !![0, 3 / 2; 1 / 2, 0]
    let t : ℝ := Real.sqrt 3 / 2
    let w : Fin 2 → ℝ := ![7 / 4, 1]
    (∀ i j, B i j = if i = j then 0 else ‖A i j‖ / ‖A i i‖) ∧
      (B.map Complex.ofReal).charpoly = X ^ 2 - C (3 / 4) ∧
      spectrum ℂ (B.map Complex.ofReal) = {(t : ℂ), -(t : ℂ)} ∧
      realMatrixSpectralRadius B = t ∧ realMatrixSpectralRadius B < 1 ∧
      (∃ v : Fin 2 → ℝ, (∀ i, 0 < v i) ∧ ∀ i, (B *ᵥ v) i < v i) ∧
      (∀ i, 0 < w i) ∧ B *ᵥ w = ![3 / 2, 7 / 8] ∧ (∀ i, (B *ᵥ w) i < w i) ∧
      (∀ i, (∑ j ∈ Finset.univ.erase i, ‖A i j‖ * w j) < ‖A i i‖ * w i) ∧
      A.det = 1 ∧ IsUnit A := by
  intro A B t w
  have hNormalized (i j : Fin 2) :
      B i j = if i = j then 0 else ‖A i j‖ / ‖A i i‖ := by
    fin_cases i <;> fin_cases j <;> norm_num [A, B]
  have hNonnegative (i j : Fin 2) : 0 ≤ B i j := by
    fin_cases i <;> fin_cases j <;> norm_num [B]
  let K := B.map Complex.ofReal
  have hK : K = !![0, (3 : ℂ) / 2; (1 : ℂ) / 2, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [K, B]
  have hChar : K.charpoly = X ^ 2 - C (3 / 4) := by
    rw [hK, Matrix.charpoly_fin_two]
    norm_num [Matrix.trace, Matrix.det_fin_two, Fin.sum_univ_two]
    rw [sub_eq_add_neg]
  have htSq : t ^ 2 = 3 / 4 := by
    change (Real.sqrt 3 / 2) ^ 2 = 3 / 4
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    norm_num
  have htSqC : (t : ℂ) ^ 2 = 3 / 4 := by
    rw [← Complex.ofReal_pow, htSq]
    norm_num
  have htNonnegative : 0 ≤ t := div_nonneg (Real.sqrt_nonneg 3) (by norm_num)
  have htLt : t < 1 := by
    change Real.sqrt 3 / 2 < 1
    rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 2), one_mul]
    exact (Real.sqrt_lt' (by norm_num : (0 : ℝ) < 2)).mpr (by norm_num)
  have hFactor : (X - C (t : ℂ)) * (X - C (-(t : ℂ))) = X ^ 2 - C (3 / 4) := by
    calc
      _ = X ^ 2 - (C (t : ℂ)) ^ 2 := by simp only [map_neg, sub_neg_eq_add]; ring
      _ = _ := by rw [← map_pow, htSqC]
  have hSpectrum : spectrum ℂ K = {(t : ℂ), -(t : ℂ)} := by
    ext z
    rw [Matrix.mem_spectrum_iff_isRoot_charpoly, hChar, ← hFactor]
    simp only [Polynomial.IsRoot, eval_mul, eval_sub, eval_X, eval_C, mul_eq_zero,
      sub_eq_zero, Set.mem_insert_iff, Set.mem_singleton_iff]
  have hNorm (z : ℂ) (hz : z ∈ spectrum ℂ K) : ‖z‖ = t := by
    rw [hSpectrum] at hz
    rcases (show z = (t : ℂ) ∨ z = -(t : ℂ) by
      simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hz) with rfl | rfl <;>
      simp [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg htNonnegative]
  have htMem : (t : ℂ) ∈ spectrum ℂ K := by simp [hSpectrum]
  have hRadius : realMatrixSpectralRadius B = t := by
    change (spectralRadius ℂ K).toReal = t
    have h : spectralRadius ℂ K = ENNReal.ofReal t := by
      unfold spectralRadius
      refine le_antisymm (iSup₂_le fun z hz => ?_) (le_iSup₂_of_le (t : ℂ) htMem ?_)
      · rw [← ENNReal.ofReal_coe_nnreal, coe_nnnorm, hNorm z hz]
      · rw [← ENNReal.ofReal_coe_nnreal, coe_nnnorm, hNorm _ htMem]
    rw [h, ENNReal.toReal_ofReal htNonnegative]
  have hRadiusLt : realMatrixSpectralRadius B < 1 := hRadius ▸ htLt
  have hWeightExists : ∃ v : Fin 2 → ℝ, (∀ i, 0 < v i) ∧ ∀ i, (B *ᵥ v) i < v i :=
    (nonnegative_matrix_positive_weight_iff_radius_lt_one hNonnegative).mpr hRadiusLt
  have hPositive (i : Fin 2) : 0 < w i := by fin_cases i <;> norm_num [w]
  have hProduct : B *ᵥ w = ![3 / 2, 7 / 8] := by
    funext i
    fin_cases i <;> norm_num [B, w, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hProductLt (i : Fin 2) : (B *ᵥ w) i < w i := by
    rw [hProduct]
    fin_cases i <;> norm_num [w]
  have hRows (i : Fin 2) : (∑ j ∈ Finset.univ.erase i, ‖A i j‖ * w j) < ‖A i i‖ * w i := by
    fin_cases i <;> norm_num [A, w, Finset.univ_fin2]
  have hUnit : IsUnit A := (weighted_diagonal_dominance_inverse_bound hPositive hRows).2.2.1
  have hDet : A.det = 1 := by norm_num [A, Matrix.det_fin_two]
  exact ⟨hNormalized, hChar, hSpectrum, hRadius, hRadiusLt, hWeightExists, hPositive, hProduct,
    hProductLt, hRows, hDet, hUnit⟩

end MathLibrary.LinearAlgebra
