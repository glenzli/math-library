import MathLibrary.LinearAlgebra.PrincipalSquareRootExistenceUniqueness
import Mathlib.Analysis.RCLike.Sqrt
import Mathlib.Algebra.Polynomial.Div
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases

namespace MathLibrary.LinearAlgebra

open Matrix Polynomial

local notation "M" => Matrix (Fin 2) (Fin 2) ℂ

/-- Evaluating the first-degree binomial truncation on the given Jordan block
gives its unique principal square root.
Math Workspace anchor: h-4c48fae0e2186afa -/
theorem jordan_principal_square_root_exercise :
    let A : M := !![4, 1; 0, 4]
    let N : M := !![0, 1; 0, 0]
    let q : ℝ[X] := 1 + C (1 / 2) * X
    let K := (4 : ℂ)⁻¹ • N
    let s := (4 : ℂ).sqrt
    let S := s • Polynomial.aeval K q
    A = (4 : ℂ) • (1 : M) + N ∧ N ^ 2 = 0 ∧ K ^ 2 = 0 ∧
      (X ^ 2 ∣ q ^ 2 - (1 + X)) ∧
      (∀ c : ℝ, X ^ 2 ∣ (1 + C c * X) ^ 2 - (1 + X) → c = 1 / 2) ∧
      s = 2 ∧ S = (2 : ℂ) • (1 : M) + (4 : ℂ)⁻¹ • N ∧ S = !![2, 1 / 4; 0, 2] ∧
      S ^ 2 = A ∧ (S ^ 2) 0 1 = 1 ∧ S.charpoly = (X - C 2) ^ 2 ∧
      spectrum ℂ S = {2} ∧ (∀ z ∈ spectrum ℂ S, 0 < z.re) ∧
      ∀ T : M, (T ^ 2 = A ∧ ∀ z ∈ spectrum ℂ T, 0 < z.re) → T = S := by
  intro A N q K s S
  have hA : A = (4 : ℂ) • (1 : M) + N := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [A, N, Matrix.one_apply]
  have hN : N ^ 2 = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [N, pow_two, Matrix.mul_apply, Fin.sum_univ_two]
  have hK : K ^ 2 = 0 := by
    change ((4 : ℂ)⁻¹ • N) ^ 2 = 0
    rw [smul_pow, hN, smul_zero]
  have hExpansion (c : ℝ) :
      (1 + C c * X) ^ 2 - (1 + X) = C (2 * c - 1) * X + X ^ 2 * C (c ^ 2) := by
    simp only [map_sub, map_mul, map_pow, map_one, map_ofNat]
    ring
  have hQ : X ^ 2 ∣ q ^ 2 - (1 + X) := by
    change X ^ 2 ∣ (1 + C (1 / 2 : ℝ) * X) ^ 2 - (1 + X)
    rw [hExpansion]
    refine ⟨C ((1 / 2 : ℝ) ^ 2), ?_⟩
    norm_num
  have hCoefficient (c : ℝ) (hc : X ^ 2 ∣ (1 + C c * X) ^ 2 - (1 + X)) : c = 1 / 2 := by
    have h := (Polynomial.X_pow_dvd_iff.mp hc) 1 (by decide)
    rw [hExpansion] at h
    simp only [coeff_add, coeff_C_mul_X, coeff_X_pow_mul'] at h
    norm_num at h
    linarith
  have hs : s = 2 := by
    change (4 : ℂ) ^ (2⁻¹ : ℂ) = 2
    simpa only [show (2 : ℂ) ^ 2 = 4 by norm_num] using
      Complex.sq_cpow_two_inv (x := 2) (by norm_num)
  have hEval : Polynomial.aeval K q = 1 + (2 : ℂ)⁻¹ • K := by
    simp only [q, map_add, map_mul, map_one, aeval_X, aeval_C, ← Algebra.smul_def]
    rw [← IsScalarTower.algebraMap_smul ℂ (1 / 2 : ℝ) K]
    norm_num
  have hFormula : S = (2 : ℂ) • (1 : M) + (4 : ℂ)⁻¹ • N := by
    change s • Polynomial.aeval K q = _
    rw [hEval, hs]
    simp only [smul_add, K, smul_smul]
    norm_num
  have hEntries : S = !![2, 1 / 4; 0, 2] := by
    rw [hFormula]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [N, Matrix.one_apply]
  have hSquare : S ^ 2 = A := by
    rw [hEntries]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [A, pow_two, Matrix.mul_apply, Fin.sum_univ_two]
  have hOffDiagonal : (S ^ 2) 0 1 = 1 := by rw [hSquare]; rfl
  have hAChar : A.charpoly = (X - C 4) ^ 2 := by
    rw [Matrix.charpoly_fin_two]
    norm_num [A, Matrix.trace, Matrix.det_fin_two, Fin.sum_univ_two, Polynomial.C_ofNat]
    ring
  have hSChar : S.charpoly = (X - C 2) ^ 2 := by
    rw [hEntries, Matrix.charpoly_fin_two]
    norm_num [Matrix.trace, Matrix.det_fin_two, Fin.sum_univ_two, Polynomial.C_ofNat]
    ring
  have hSpectrum (B : M) (z : ℂ) (hChar : B.charpoly = (X - C z) ^ 2) :
      spectrum ℂ B = {z} := by
    ext x
    rw [Matrix.mem_spectrum_iff_isRoot_charpoly, hChar]
    simp [Polynomial.IsRoot, eval_pow, eval_sub, sub_eq_zero]
  have hASpectrum := hSpectrum A 4 hAChar
  have hSSpectrum := hSpectrum S 2 hSChar
  have hPositive (z : ℂ) (hz : z ∈ spectrum ℂ S) : 0 < z.re := by
    rw [hSSpectrum] at hz
    rw [Set.mem_singleton_iff.mp hz]
    norm_num
  have hAxis : Disjoint (spectrum ℂ A) {z : ℂ | z.im = 0 ∧ z.re ≤ 0} := by
    apply Set.disjoint_left.mpr
    intro z hz hBad
    rw [hASpectrum] at hz
    have hn := hBad.2
    rw [Set.mem_singleton_iff.mp hz] at hn
    norm_num at hn
  obtain ⟨U, _, hUnique⟩ := principal_square_root_exists_unique A hAxis
  exact ⟨hA, hN, hK, hQ, hCoefficient, hs, hFormula, hEntries, hSquare, hOffDiagonal, hSChar,
    hSSpectrum, hPositive, fun T hT => (hUnique T hT).trans (hUnique S ⟨hSquare, hPositive⟩).symm⟩

end MathLibrary.LinearAlgebra
