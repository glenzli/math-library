import MathLibrary.LinearAlgebra.SimpleRootSpectralProjection
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Two adjugate projections for a non-Hermitian triangular matrix

Exercise 200.3 computes the actual simple-root projections using the published
adjugate normalization. The projections annihilate each other algebraically,
and each fails the Hermitian test in the standard basis.
-/

namespace MathLibrary.LinearAlgebra

open Matrix Polynomial

/-- The characteristic roots, normalized adjugates and algebraic identities
of the two projections in Exercise 200.3.

Math Workspace anchor: h-e47fedb8bb31a0b0 -/
theorem exercise_200_3_two_simple_root_projections :
    let A : Matrix (Fin 2) (Fin 2) ℂ := !![1, 2; 0, 3]
    let P₁ := simple_root_spectral_projection A 1
    let P₃ := simple_root_spectral_projection A 3
    A.charpoly = (X - C 1) * (X - C 3) ∧
      (∀ z : ℂ, A.charpoly.IsRoot z ↔ z = 1 ∨ z = 3) ∧
      A.charpoly.derivative.eval 1 = -2 ∧ A.charpoly.derivative.eval 3 = 2 ∧
      (∀ z : ℂ, (z • (1 : Matrix (Fin 2) (Fin 2) ℂ) - A).adjugate =
        !![z - 3, 2; 0, z - 1]) ∧
      P₁ = !![1, -1; 0, 0] ∧ P₃ = !![0, 1; 0, 1] ∧
      P₁ + P₃ = 1 ∧ P₁ * P₃ = 0 ∧ P₃ * P₁ = 0 ∧
      P₁ * P₁ = P₁ ∧ P₃ * P₃ = P₃ ∧ ¬P₁.IsHermitian ∧ ¬P₃.IsHermitian := by
  intro A P₁ P₃
  have hTrace : A.trace = 4 := by norm_num [A, Matrix.trace_fin_two]
  have hDet : A.det = 3 := by norm_num [A, Matrix.det_fin_two]
  have hChar : A.charpoly = (X - C 1) * (X - C 3) := by
    rw [Matrix.charpoly_fin_two, hTrace, hDet]
    norm_num [map_ofNat]
    ring
  have hRoots (z : ℂ) : A.charpoly.IsRoot z ↔ z = 1 ∨ z = 3 := by
    rw [Polynomial.IsRoot, hChar]
    simp [sub_eq_zero]
  have hDerivativeOne : A.charpoly.derivative.eval 1 = -2 := by
    norm_num [hChar, Polynomial.derivative_mul]
  have hDerivativeThree : A.charpoly.derivative.eval 3 = 2 := by
    norm_num [hChar, Polynomial.derivative_mul]
  have hAdjugate (z : ℂ) : (z • (1 : Matrix (Fin 2) (Fin 2) ℂ) - A).adjugate =
      !![z - 3, 2; 0, z - 1] := by
    rw [Matrix.adjugate_fin_two]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [A, Matrix.one_apply, smul_eq_mul]
  have hSimpleOne : A.charpoly.derivative.eval 1 ≠ 0 := by rw [hDerivativeOne]; norm_num
  have hSimpleThree : A.charpoly.derivative.eval 3 ≠ 0 := by rw [hDerivativeThree]; norm_num
  have hSpecOne := simple_root_spectral_projection_spec A 1 ((hRoots 1).mpr (Or.inl rfl)) hSimpleOne
  have hSpecThree := simple_root_spectral_projection_spec A 3 ((hRoots 3).mpr (Or.inr rfl)) hSimpleThree
  have hProjectionOne : P₁ = !![1, -1; 0, 0] := by
    change simple_root_spectral_projection A 1 = _
    rw [hSpecOne.1, hDerivativeOne, hAdjugate 1]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.smul_apply, smul_eq_mul]
  have hProjectionThree : P₃ = !![0, 1; 0, 1] := by
    change simple_root_spectral_projection A 3 = _
    rw [hSpecThree.1, hDerivativeThree, hAdjugate 3]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.smul_apply, smul_eq_mul]
  have hSum : P₁ + P₃ = 1 := by
    rw [hProjectionOne, hProjectionThree]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.one_apply]
  have hProductOne : P₁ * P₃ = 0 := by
    rw [hProjectionOne, hProjectionThree]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]
  have hProductThree : P₃ * P₁ = 0 := by
    rw [hProjectionOne, hProjectionThree]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]
  have hNonHermitianOne : ¬P₁.IsHermitian := by
    rw [hProjectionOne]
    intro h
    have hEntry := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 1) h.eq
    norm_num at hEntry
  have hNonHermitianThree : ¬P₃.IsHermitian := by
    rw [hProjectionThree]
    intro h
    have hEntry := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 1) h.eq
    norm_num at hEntry
  exact ⟨hChar, hRoots, hDerivativeOne, hDerivativeThree, hAdjugate, hProjectionOne,
    hProjectionThree, hSum, hProductOne, hProductThree, hSpecOne.2.2.2.1, hSpecThree.2.2.2.1,
    hNonHermitianOne, hNonHermitianThree⟩

end MathLibrary.LinearAlgebra
