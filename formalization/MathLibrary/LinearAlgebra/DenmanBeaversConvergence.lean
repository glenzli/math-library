import MathLibrary.LinearAlgebra.OffDiagonalBlockInverse
import MathLibrary.LinearAlgebra.DenmanBeaversInvariants
import MathLibrary.LinearAlgebra.SplitSpectrumMatrixNewton
import MathLibrary.LinearAlgebra.PrincipalSquareRootBlockSign
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

namespace MathLibrary.LinearAlgebra

open Filter Matrix Polynomial
open scoped Topology Matrix.Norms.L2Operator

variable {n : Type*} [Fintype n] [DecidableEq n]

local notation "M" => Matrix n n ℂ
local notation "M₂" => Matrix (n ⊕ n) (n ⊕ n) ℂ

private theorem denman_beavers_block_trajectory (A : M)
    (hUnits : ∀ j, IsUnit (matrix_sign_newton_iterate (fromBlocks 0 A 1 0) j)) :
    ∀ j, let p := denmanBeaversPair A j
      matrix_sign_newton_iterate (fromBlocks 0 A 1 0) j = fromBlocks 0 p.1 p.2 0 := by
  intro j
  induction j with
  | zero => rfl
  | succ j ih =>
    have hj : IsUnit (fromBlocks 0 (denmanBeaversPair A j).1 (denmanBeaversPair A j).2 0) :=
      ih ▸ hUnits j
    obtain ⟨hY, hZ⟩ := (isUnit_off_diagonal_blocks_iff _ _).mp hj
    dsimp only [matrix_sign_newton_iterate, denmanBeaversPair]
    rw [ih]
    exact off_diagonal_block_newton_step _ _ hY hZ

omit [Fintype n] [DecidableEq n] in
private theorem block_coordinate_tendsto (g : ℕ → M₂) (L : M₂)
    (hg : Tendsto g atTop (𝓝 L)) (row col : n → n ⊕ n) :
    Tendsto (fun j => (g j).submatrix row col) atTop (𝓝 (L.submatrix row col)) := by
  have hContinuous : Continuous (fun (W : M₂) => W.submatrix row col) := by
    exact continuous_pi (fun i => continuous_pi (fun j => (continuous_apply (col j)).comp (continuous_apply (row i))))
  exact (hContinuous.tendsto L).comp hg

private theorem denman_beavers_block_limits (A : M) (L : M₂)
    (hUnits : ∀ j, IsUnit (matrix_sign_newton_iterate (fromBlocks 0 A 1 0) j))
    (hLim : Tendsto (matrix_sign_newton_iterate (fromBlocks 0 A 1 0)) atTop (𝓝 L)) :
    (∀ j, IsUnit (denmanBeaversPair A j).1 ∧ IsUnit (denmanBeaversPair A j).2) ∧
      L = fromBlocks 0 L.toBlocks₁₂ L.toBlocks₂₁ 0 ∧
      Tendsto (fun j => (denmanBeaversPair A j).1) atTop (𝓝 L.toBlocks₁₂) ∧
      Tendsto (fun j => (denmanBeaversPair A j).2) atTop (𝓝 L.toBlocks₂₁) := by
  have hTrack := denman_beavers_block_trajectory A hUnits
  have h11 : L.toBlocks₁₁ = 0 := by
    have hCoord : Tendsto (fun j => (matrix_sign_newton_iterate (fromBlocks 0 A 1 0) j).toBlocks₁₁)
        atTop (𝓝 L.toBlocks₁₁) := block_coordinate_tendsto _ _ hLim Sum.inl Sum.inl
    exact tendsto_nhds_unique (by simpa only [hTrack, Matrix.toBlocks_fromBlocks₁₁] using hCoord)
      tendsto_const_nhds
  have h22 : L.toBlocks₂₂ = 0 := by
    have hCoord : Tendsto (fun j => (matrix_sign_newton_iterate (fromBlocks 0 A 1 0) j).toBlocks₂₂)
        atTop (𝓝 L.toBlocks₂₂) := block_coordinate_tendsto _ _ hLim Sum.inr Sum.inr
    exact tendsto_nhds_unique (by simpa only [hTrack, Matrix.toBlocks_fromBlocks₂₂] using hCoord)
      tendsto_const_nhds
  have h12 : Tendsto (fun j => (matrix_sign_newton_iterate (fromBlocks 0 A 1 0) j).toBlocks₁₂)
      atTop (𝓝 L.toBlocks₁₂) := block_coordinate_tendsto _ _ hLim Sum.inl Sum.inr
  have h21 : Tendsto (fun j => (matrix_sign_newton_iterate (fromBlocks 0 A 1 0) j).toBlocks₂₁)
      atTop (𝓝 L.toBlocks₂₁) := block_coordinate_tendsto _ _ hLim Sum.inr Sum.inl
  refine ⟨fun j => (isUnit_off_diagonal_blocks_iff _ _).mp (hTrack j ▸ hUnits j), ?_, ?_, ?_⟩
  · simpa only [h11, h22] using (Matrix.fromBlocks_toBlocks L).symm
  · simpa only [hTrack, Matrix.toBlocks_fromBlocks₁₂] using h12
  · simpa only [hTrack, Matrix.toBlocks_fromBlocks₂₁] using h21

private theorem denman_start_no_axis (A : M)
    (hA : ∀ z ∈ spectrum ℂ A, z.im = 0 → 0 < z.re) :
    ∀ z ∈ spectrum ℂ (fromBlocks 0 A 1 0 : M₂), z.re ≠ 0 := by
  intro z hz hzre
  let B : M₂ := fromBlocks 0 A 1 0
  have hBsq : B ^ 2 = fromBlocks A 0 0 A := by simp [B, pow_two, Matrix.fromBlocks_multiply]
  have hPow : z ^ 2 ∈ spectrum ℂ (B ^ 2) := spectrum.pow_mem_pow B 2 hz
  rw [hBsq, Matrix.mem_spectrum_iff_isRoot_charpoly, Matrix.charpoly_fromBlocks_zero₁₂,
    Polynomial.IsRoot.def, Polynomial.eval_mul, mul_eq_zero] at hPow
  have hSpecA : z ^ 2 ∈ spectrum ℂ A := Matrix.mem_spectrum_iff_isRoot_charpoly.mpr (hPow.elim id id)
  have hPos := hA _ hSpecA (by simp [pow_two, Complex.mul_im, hzre])
  have hRe : (z ^ 2).re ≤ 0 := by simp [pow_two, Complex.mul_re, hzre, mul_self_nonneg]
  exact (not_lt_of_ge hRe) hPos

private theorem principal_block_from_limit (A Y Z : M)
    (hSquare : (fromBlocks 0 Y Z 0 : M₂) * fromBlocks 0 Y Z 0 = 1)
    (hComm : (fromBlocks 0 Y Z 0 : M₂) * fromBlocks 0 A 1 0 =
      fromBlocks 0 A 1 0 * fromBlocks 0 Y Z 0)
    (hProduct : spectrum ℂ ((fromBlocks 0 Y Z 0 : M₂) * fromBlocks 0 A 1 0) ⊆ {z | 0 < z.re}) :
    Y ^ 2 = A ∧ ∀ z ∈ spectrum ℂ Y, 0 < z.re := by
  have hZY : Z * Y = 1 := by
    rw [Matrix.fromBlocks_multiply] at hSquare
    simp only [zero_mul, mul_zero, zero_add, add_zero] at hSquare
    rw [← Matrix.fromBlocks_one, Matrix.fromBlocks_inj] at hSquare
    exact hSquare.2.2.2
  have hBalance : Y = A * Z := by
    simp only [Matrix.fromBlocks_multiply, zero_mul, mul_zero, zero_add, add_zero,
      mul_one, one_mul, Matrix.fromBlocks_inj] at hComm
    exact hComm.1
  refine ⟨?_, ?_⟩
  · calc
      Y ^ 2 = (A * Z) * Y := by rw [pow_two, ← hBalance]
      _ = A := by rw [mul_assoc, hZY, mul_one]
  · intro z hz
    apply hProduct
    rw [Matrix.fromBlocks_multiply]
    simp only [zero_mul, mul_zero, zero_add, add_zero, mul_one]
    rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Matrix.charpoly_fromBlocks_zero₁₂,
      Polynomial.IsRoot.def, Polynomial.eval_mul, mul_eq_zero]
    exact Or.inl (Matrix.mem_spectrum_iff_isRoot_charpoly.mp hz)

/-- The exact coupled Denman–Beavers iteration is defined at every step and
converges to the principal square root and its inverse. The input matrix only
needs to have spectrum disjoint from the nonpositive real axis.
Math Workspace anchor: h-6b9373c19928de4a -/
theorem denman_beavers_converges_principal_square_root (A : M)
    (hA : ∀ z ∈ spectrum ℂ A, z.im = 0 → 0 < z.re) :
    (∀ j, IsUnit (denmanBeaversPair A j).1 ∧ IsUnit (denmanBeaversPair A j).2) ∧
    ∃ S : M, S ^ 2 = A ∧ (∀ z ∈ spectrum ℂ S, 0 < z.re) ∧
      Tendsto (fun j => (denmanBeaversPair A j).1) atTop (𝓝 S) ∧
      Tendsto (fun j => (denmanBeaversPair A j).2) atTop (𝓝 S⁻¹) := by
  let B : M₂ := fromBlocks 0 A 1 0
  have hB (z : ℂ) (hz : Module.End.HasEigenvalue B.mulVecLin z) : z.re ≠ 0 := by
    apply denman_start_no_axis A hA z
    apply Matrix.mem_spectrum_iff_isRoot_charpoly.mpr
    have hr := (Module.End.hasEigenvalue_iff_isRoot_charpoly B.mulVecLin z).mp hz
    change (Matrix.toLin' B).charpoly.IsRoot z at hr
    simpa only [Matrix.charpoly_toLin'] using hr
  let L := matrix_sign B hB
  obtain ⟨hBlockUnit, hLimit⟩ := matrix_newton_split_spectrum B hB
  obtain ⟨hUnits, hShape, hY, hZ⟩ := denman_beavers_block_limits A L hBlockUnit hLimit
  have hSignSquare : L * L = 1 := matrix_sign_squares_to_one B hB
  have hSignCommute : L * B = B * L := (matrix_sign_commute B hB).eq
  have hProduct : spectrum ℂ (L * B) ⊆ {z | 0 < z.re} := matrix_sign_product_right_spectrum B hB
  rw [hShape] at hSignSquare hSignCommute hProduct
  obtain ⟨hSq, hPositive⟩ := principal_block_from_limit A L.toBlocks₁₂ L.toBlocks₂₁
    hSignSquare hSignCommute hProduct
  have hExact : L = fromBlocks 0 L.toBlocks₁₂ (L.toBlocks₁₂)⁻¹ 0 := by
    obtain ⟨_, _, _, _, _, hSign⟩ := principal_square_root_block_sign A L.toBlocks₁₂ hSq hPositive
    exact hSign
  have hInverse : L.toBlocks₂₁ = (L.toBlocks₁₂)⁻¹ := by
    simpa only [Matrix.toBlocks_fromBlocks₂₁] using congrArg Matrix.toBlocks₂₁ hExact
  exact ⟨hUnits, L.toBlocks₁₂, hSq, hPositive, hY, hInverse ▸ hZ⟩

end MathLibrary.LinearAlgebra
