import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The adapted infinity norm of a two-dimensional matrix

This example uses the infinity operator norm on complex matrices and the
supremum of the actual norm ratios in the rescaled coordinates.
-/

namespace MathLibrary.LinearAlgebra

open Matrix Polynomial
open scoped BigOperators ENNReal Matrix.Norms.Operator NNReal

private theorem norm_half_upper (t : ℝ) (ht : 0 ≤ t) :
    ‖(!![1 / 2, (t : ℂ); 0, 1 / 2] : Matrix (Fin 2) (Fin 2) ℂ)‖ = 1 / 2 + t := by
  let M : Matrix (Fin 2) (Fin 2) ℂ := !![1 / 2, (t : ℂ); 0, 1 / 2]
  change ‖M‖ = _
  have hFirst : (∑ j, ‖M 0 j‖₊) = (1 / 2 : ℝ≥0) + Real.toNNReal t := by
    apply NNReal.eq
    norm_num [M, Fin.sum_univ_two, coe_nnnorm, Complex.norm_div, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg ht, Real.coe_toNNReal _ ht]
  have hSecond : (∑ j, ‖M 1 j‖₊) = (1 / 2 : ℝ≥0) := by
    apply NNReal.eq
    norm_num [M, Fin.sum_univ_two, coe_nnnorm, Complex.norm_div]
  rw [Finset.univ_fin2] at hFirst hSecond
  rw [Matrix.linfty_opNorm_def, Finset.univ_fin2, Finset.sup_insert, Finset.sup_singleton,
    hFirst, hSecond, max_eq_left (le_add_of_nonneg_right (zero_le _))]
  norm_num [Real.coe_toNNReal _ ht]

private theorem charpoly_half_upper (t : ℂ) :
    ( !![1 / 2, t; 0, 1 / 2] : Matrix (Fin 2) (Fin 2) ℂ).charpoly =
      (X - C (1 / 2)) ^ 2 := by
  rw [Matrix.charpoly_fin_two, Matrix.trace_fin_two, Matrix.det_fin_two]
  norm_num
  have halfSquare : C (1 / 2 : ℂ) ^ 2 = C (1 / 4) := by
    rw [← map_pow]
    norm_num
  calc
    _ = X ^ 2 - (2 : ℂ[X]) * C (1 / 2) * X + C (1 / 4) := by
      rw [← map_ofNat C 2, ← map_mul]
      norm_num
    _ = (X - C (1 / 2)) ^ 2 := by rw [← halfSquare]; ring

/-- The matrices, norms, and spectrum in Example 44.3, including the exact
operator norm induced by `x ↦ ‖P⁻¹ *ᵥ x‖`.

Math Workspace anchor: h-da33d3462fdb90a3
-/
theorem example_44_3_adapted_similarity_norm :
    let A : Matrix (Fin 2) (Fin 2) ℂ := !![1 / 2, 10; 0, 1 / 2]
    let P : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![1, 1 / 100]
    let B := P⁻¹ * A * P
    IsUnit P ∧ P⁻¹ = diagonal ![1, 100] ∧ B = !![1 / 2, 1 / 10; 0, 1 / 2] ∧
      ‖A‖ = 21 / 2 ∧ ‖B‖ = 3 / 5 ∧
      A.charpoly = (X - C (1 / 2)) ^ 2 ∧ B.charpoly = A.charpoly ∧
      spectrum ℂ A = {1 / 2} ∧ spectrum ℂ B = spectrum ℂ A ∧
      (spectralRadius ℂ A).toReal = 1 / 2 ∧ (spectralRadius ℂ B).toReal = 1 / 2 ∧
      sSup { r : ℝ | ∃ x : Fin 2 → ℂ, x ≠ 0 ∧
        r = ‖P⁻¹ *ᵥ (A *ᵥ x)‖ / ‖P⁻¹ *ᵥ x‖ } = 3 / 5 := by
  intro A P B
  have hInverseProduct : P * diagonal ![1, 100] = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [P, Matrix.mul_apply, Matrix.one_apply, Matrix.diagonal, Fin.sum_univ_two]
  have hP : P⁻¹ = diagonal ![1, 100] := Matrix.inv_eq_right_inv hInverseProduct
  have hRight : P * P⁻¹ = 1 := hP ▸ hInverseProduct
  have hUnit : IsUnit P := IsUnit.of_mul_eq_one P⁻¹ hRight
  have hB : B = !![1 / 2, 1 / 10; 0, 1 / 2] := by
    change P⁻¹ * A * P = _
    rw [hP]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [A, P, Matrix.mul_apply, Matrix.diagonal, Fin.sum_univ_two]
  have hNormA : ‖A‖ = 21 / 2 := by
    convert norm_half_upper 10 (by norm_num) using 1
    norm_num [A]
  have hNormB : ‖B‖ = 3 / 5 := by
    rw [hB]
    convert norm_half_upper (1 / 10) (by norm_num) using 1 <;> norm_num
  have hCharA : A.charpoly = (X - C (1 / 2)) ^ 2 := charpoly_half_upper 10
  have hCharB : B.charpoly = A.charpoly := by
    rw [hB, hCharA, charpoly_half_upper]
  have hSpectrumA : spectrum ℂ A = {1 / 2} := by
    ext z
    rw [Matrix.mem_spectrum_iff_isRoot_charpoly, hCharA]
    simp [Polynomial.IsRoot, sub_eq_zero]
  have hSpectrumB : spectrum ℂ B = spectrum ℂ A := by
    ext z
    rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Matrix.mem_spectrum_iff_isRoot_charpoly, hCharB]
  have hRadius (M : Matrix (Fin 2) (Fin 2) ℂ) (hM : spectrum ℂ M = {1 / 2}) :
      (spectralRadius ℂ M).toReal = 1 / 2 := by
    unfold spectralRadius
    rw [hM]
    simp
  have hChange (x : Fin 2 → ℂ) : P⁻¹ *ᵥ (A *ᵥ x) = B *ᵥ (P⁻¹ *ᵥ x) := by
    change _ = (P⁻¹ * A * P) *ᵥ (P⁻¹ *ᵥ x)
    simp only [Matrix.mulVec_mulVec, mul_assoc, hRight, mul_one]
  have hNonzero (x : Fin 2 → ℂ) (hx : x ≠ 0) : P⁻¹ *ᵥ x ≠ 0 := by
    intro hZero
    apply hx
    calc
      x = (P * P⁻¹) *ᵥ x := by rw [hRight, Matrix.one_mulVec]
      _ = P *ᵥ (P⁻¹ *ᵥ x) := (Matrix.mulVec_mulVec ..).symm
      _ = 0 := by rw [hZero, Matrix.mulVec_zero]
  have hBound (x : Fin 2 → ℂ) (hx : x ≠ 0) :
      ‖P⁻¹ *ᵥ (A *ᵥ x)‖ / ‖P⁻¹ *ᵥ x‖ ≤ 3 / 5 := by
    rw [div_le_iff₀ (norm_pos_iff.mpr (hNonzero x hx)), hChange, ← hNormB]
    exact Matrix.linfty_opNorm_mulVec B (P⁻¹ *ᵥ x)
  let x : Fin 2 → ℂ := ![1, 1 / 100]
  have hx : x ≠ 0 := by
    intro hZero
    have := congrFun hZero (0 : Fin 2)
    norm_num [x] at this
  have hInput : P⁻¹ *ᵥ x = ![1, 1] := by
    rw [hP]
    funext i
    fin_cases i <;> norm_num [x, Matrix.mulVec, Matrix.diagonal, dotProduct, Fin.sum_univ_two]
  have hOutput : P⁻¹ *ᵥ (A *ᵥ x) = ![3 / 5, 1 / 2] := by
    rw [hChange, hInput, hB]
    funext i
    fin_cases i <;> norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hRatio : ‖P⁻¹ *ᵥ (A *ᵥ x)‖ / ‖P⁻¹ *ᵥ x‖ = 3 / 5 := by
    have hMax : (1 / 2 : ℝ≥0) ≤ 3 / 5 := by
      change ((1 / 2 : ℝ≥0) : ℝ) ≤ ((3 / 5 : ℝ≥0) : ℝ)
      norm_num
    rw [hInput, hOutput]
    norm_num [Pi.norm_def, Finset.univ_fin2, Finset.sup_insert, Finset.sup_singleton,
      Complex.norm_div, max_eq_left hMax]
  let ratios := {r : ℝ | ∃ x : Fin 2 → ℂ, x ≠ 0 ∧
    r = ‖P⁻¹ *ᵥ (A *ᵥ x)‖ / ‖P⁻¹ *ᵥ x‖}
  have hMember : (3 / 5 : ℝ) ∈ ratios := ⟨x, hx, hRatio.symm⟩
  have hUpper : (3 / 5 : ℝ) ∈ upperBounds ratios := by
    rintro r ⟨v, hv, rfl⟩
    exact hBound v hv
  have hAdapt : sSup ratios = 3 / 5 :=
    le_antisymm (csSup_le ⟨_, hMember⟩ hUpper) (le_csSup ⟨_, hUpper⟩ hMember)
  exact ⟨hUnit, hP, hB, hNormA, hNormB, hCharA, hCharB, hSpectrumA, hSpectrumB,
    hRadius A hSpectrumA, hRadius B (hSpectrumB.trans hSpectrumA), hAdapt⟩

end MathLibrary.LinearAlgebra
