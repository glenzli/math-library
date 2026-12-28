import MathLibrary.LinearAlgebra.PrincipalSquareRootBlockSign
import MathLibrary.LinearAlgebra.PrincipalSquareRootExistenceUniqueness
import Mathlib.LinearAlgebra.Eigenspace.Matrix
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The block sign of the one-dimensional matrix `[9]`

The two singleton blocks are kept throughout the extraction theorem. The
canonical reindexing lists them in the order used in the textbook matrix.
-/

namespace MathLibrary.LinearAlgebra

open Matrix Polynomial

local notation "M₁" => Matrix (Fin 1) (Fin 1) ℂ
local notation "B₂" => Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℂ
local notation "R₂" => Matrix.reindexAlgEquiv ℂ ℂ (finSumFinEquiv : Fin 1 ⊕ Fin 1 ≃ Fin 2)

private theorem reindex_singleton_off_diagonal (a b : ℂ) :
    R₂ (fromBlocks (0 : M₁) (diagonal fun _ => a) (diagonal fun _ => b) 0) =
      !![0, a; b, 0] := by
  have hFirst : (finSumFinEquiv : Fin 1 ⊕ Fin 1 ≃ Fin 2).symm 0 = Sum.inl 0 := rfl
  have hSecond : (finSumFinEquiv : Fin 1 ⊕ Fin 1 ≃ Fin 2).symm 1 = Sum.inr 0 := rfl
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.reindexAlgEquiv_apply, Matrix.reindex_apply, Matrix.submatrix_apply, hFirst, hSecond]

/-- The original scalar principal root, its actual inverse, and the spectral sign
and polynomial evaluation for the actual block matrix of Exercise 195.4.

Math Workspace anchor: h-fb2f8811e83b8d11
-/
theorem exercise_195_4_scalar_block_sign :
    let A : M₁ := diagonal fun _ => 9
    let S : M₁ := diagonal fun _ => 3
    let B : B₂ := fromBlocks 0 A 1 0
    let p : ℂ[X] := C (1 / 3 : ℂ) * X
    S ^ 2 = A ∧ (∀ z ∈ spectrum ℂ S, 0 < z.re) ∧
      (∀ U : M₁, (U ^ 2 = A ∧ ∀ z ∈ spectrum ℂ U, 0 < z.re) → U = S) ∧
      S⁻¹ = diagonal (fun _ => 1 / 3) ∧ R₂ B = !![0, 9; 1, 0] ∧ B ^ 2 = (9 : ℂ) • 1 ∧
      B.charpoly = (X - C 3) * (X - C (-3)) ∧ spectrum ℂ B = {3, -3} ∧ (3 : ℂ) ≠ -3 ∧
      p.eval 3 = 1 ∧ p.eval (-3) = -1 ∧
      ∃ hB : ∀ z, Module.End.HasEigenvalue B.mulVecLin z → z.re ≠ 0,
        let T := matrix_sign B hB
        T = fromBlocks 0 S S⁻¹ 0 ∧ T = (1 / 3 : ℂ) • B ∧ R₂ T = !![0, 3; 1 / 3, 0] ∧
          Polynomial.aeval B p = T ∧ T.toBlocks₁₂ = S ∧ T.toBlocks₂₁ = S⁻¹ ∧ T ^ 2 = 1 := by
  intro A S B p
  have hOne : (1 : M₁) = diagonal (fun _ => 1) := by simp
  have hSquare : S ^ 2 = A := by
    norm_num [S, A, pow_two, Matrix.diagonal_mul_diagonal]
  have hSSpectrum : spectrum ℂ S = {3} := by
    rw [show S = diagonal (fun _ => (3 : ℂ)) from rfl, spectrum_diagonal]
    ext z
    simp
  have hPositive (z : ℂ) (hz : z ∈ spectrum ℂ S) : 0 < z.re := by
    rw [hSSpectrum] at hz
    rw [Set.mem_singleton_iff.mp hz]
    norm_num
  have hASpectrum : spectrum ℂ A = {9} := by
    rw [show A = diagonal (fun _ => (9 : ℂ)) from rfl, spectrum_diagonal]
    ext z
    simp
  have hAAxis : Disjoint (spectrum ℂ A) {z : ℂ | z.im = 0 ∧ z.re ≤ 0} := by
    rw [hASpectrum, Set.disjoint_singleton_left]
    norm_num
  obtain ⟨U, _, hUnique⟩ := principal_square_root_exists_unique A hAAxis
  have hSUnique (V : M₁) (hV : V ^ 2 = A ∧ ∀ z ∈ spectrum ℂ V, 0 < z.re) : V = S :=
    (hUnique V hV).trans (hUnique S ⟨hSquare, hPositive⟩).symm
  have hInv : S⁻¹ = diagonal (fun _ => 1 / 3) := by
    apply Matrix.inv_eq_right_inv
    rw [show S = diagonal (fun _ => (3 : ℂ)) from rfl,
      Matrix.diagonal_mul_diagonal, hOne]
    norm_num
  have hBEntries : R₂ B = !![0, 9; 1, 0] := by
    change R₂ (fromBlocks (0 : M₁) A 1 0) = _
    rw [hOne]
    exact reindex_singleton_off_diagonal 9 1
  have hB2 : B ^ 2 = (9 : ℂ) • 1 := by
    apply (R₂).injective
    rw [map_pow, map_smul, map_one, hBEntries]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [pow_two, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_two]
  have hChar : B.charpoly = (X - C 3) * (X - C (-3)) := by
    rw [← Matrix.charpoly_reindex finSumFinEquiv B]
    change (R₂ B).charpoly = _
    rw [hBEntries, Matrix.charpoly_fin_two, Matrix.trace_fin_two, Matrix.det_fin_two]
    norm_num [Polynomial.C_ofNat]
    ring
  have hSpectrum : spectrum ℂ B = {3, -3} := by
    ext z
    rw [Matrix.mem_spectrum_iff_isRoot_charpoly, hChar]
    simp [Polynomial.IsRoot, mul_eq_zero, sub_eq_zero, ← eq_neg_iff_add_eq_zero]
  have hValues : p.eval 3 = 1 ∧ p.eval (-3) = -1 := by norm_num [p]
  obtain ⟨_, _, _, _, hB, hSign⟩ := principal_square_root_block_sign A S hSquare hPositive
  let T := matrix_sign B hB
  change T = fromBlocks 0 S S⁻¹ 0 at hSign
  have hTEntries : R₂ T = !![0, 3; 1 / 3, 0] := by
    rw [hSign, hInv]
    exact reindex_singleton_off_diagonal 3 (1 / 3)
  have hScale : T = (1 / 3 : ℂ) • B := by
    apply (R₂).injective
    rw [map_smul, hTEntries, hBEntries]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [smul_eq_mul]
  have hEval : Polynomial.aeval B p = T := by
    rw [hScale]
    simp only [p, map_mul, aeval_C, aeval_X, ← Algebra.smul_def]
  have hT2 : T ^ 2 = 1 := by
    rw [hScale, smul_pow, hB2, smul_smul]
    norm_num
  refine ⟨hSquare, hPositive, hSUnique, hInv, hBEntries, hB2, hChar, hSpectrum, by norm_num,
    hValues.1, hValues.2, hB, hSign, hScale, hTEntries, hEval, ?_, ?_, hT2⟩
  · change T.toBlocks₁₂ = S
    rw [hSign, Matrix.toBlocks_fromBlocks₁₂]
  · change T.toBlocks₂₁ = S⁻¹
    rw [hSign, Matrix.toBlocks_fromBlocks₂₁]

end MathLibrary.LinearAlgebra
