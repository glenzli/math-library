import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

set_option autoImplicit false
set_option warningAsError true

namespace MathLibrary.LinearAlgebra

open Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

section Ring

variable {R : Type*} [CommRing R]

/-- Math Workspace anchor: h-98711bb9e8f21e6d
The proposed off-diagonal block inverse multiplies to the identity on both sides. -/
theorem off_diagonal_block_inverse_products (Y Z : Matrix n n R)
    (hY : IsUnit Y) (hZ : IsUnit Z) :
    fromBlocks 0 Y Z 0 * fromBlocks 0 Z⁻¹ Y⁻¹ 0 = 1 ∧
      fromBlocks 0 Z⁻¹ Y⁻¹ 0 * fromBlocks 0 Y Z 0 = 1 := by
  have hy := (isUnit_iff_isUnit_det Y).mp hY
  have hz := (isUnit_iff_isUnit_det Z).mp hZ
  constructor
  · simp only [fromBlocks_multiply, zero_mul, mul_zero, zero_add, add_zero,
      mul_nonsing_inv Y hy, mul_nonsing_inv Z hz, fromBlocks_one]
  · simp only [fromBlocks_multiply, zero_mul, mul_zero, zero_add, add_zero,
      nonsing_inv_mul Y hy, nonsing_inv_mul Z hz, fromBlocks_one]

/-- Math Workspace anchor: h-98711bb9e8f21e6d
An off-diagonal block matrix is a unit exactly when both square blocks are units. -/
theorem isUnit_off_diagonal_blocks_iff (Y Z : Matrix n n R) :
    IsUnit (fromBlocks 0 Y Z 0) ↔ IsUnit Y ∧ IsUnit Z := by
  let B := fromBlocks 0 Y Z 0
  constructor
  · intro h
    let C := B⁻¹
    have hMul : C * B = 1 := nonsing_inv_mul B ((isUnit_iff_isUnit_det B).mp h)
    change C * fromBlocks 0 Y Z 0 = 1 at hMul
    rw [← fromBlocks_toBlocks C, fromBlocks_multiply] at hMul
    simp only [mul_zero, zero_add, add_zero] at hMul
    rw [← fromBlocks_one, fromBlocks_inj] at hMul
    exact ⟨(isUnit_iff_isUnit_det Y).mpr (isUnit_det_of_left_inverse hMul.2.2.2),
      (isUnit_iff_isUnit_det Z).mpr (isUnit_det_of_left_inverse hMul.1)⟩
  · rintro ⟨hY, hZ⟩
    obtain ⟨hLeft, hRight⟩ := off_diagonal_block_inverse_products Y Z hY hZ
    exact ⟨⟨B, fromBlocks 0 Z⁻¹ Y⁻¹ 0, hLeft, hRight⟩, rfl⟩

/-- Math Workspace anchor: h-98711bb9e8f21e6d
The actual inverse swaps the block positions and inverts each block. -/
theorem off_diagonal_block_inv (Y Z : Matrix n n R) (hY : IsUnit Y) (hZ : IsUnit Z) :
    (fromBlocks 0 Y Z 0)⁻¹ = fromBlocks 0 Z⁻¹ Y⁻¹ 0 :=
  inv_eq_left_inv (off_diagonal_block_inverse_products Y Z hY hZ).2

end Ring

/-- Math Workspace anchor: h-98711bb9e8f21e6d
The actual Newton sign step on the block matrix gives the two Denman–Beavers updates. -/
theorem off_diagonal_block_newton_step {K : Type*} [Field K] (Y Z : Matrix n n K)
    (hY : IsUnit Y) (hZ : IsUnit Z) :
    let B := fromBlocks 0 Y Z 0
    (2 : K)⁻¹ • (B + B⁻¹) =
      fromBlocks 0 ((2 : K)⁻¹ • (Y + Z⁻¹)) ((2 : K)⁻¹ • (Z + Y⁻¹)) 0 := by
  dsimp only
  rw [off_diagonal_block_inv Y Z hY hZ, fromBlocks_add, fromBlocks_smul]
  simp

end MathLibrary.LinearAlgebra
