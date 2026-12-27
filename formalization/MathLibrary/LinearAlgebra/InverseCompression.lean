import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic.Module

namespace MathLibrary.LinearAlgebra

open Matrix
open scoped ComplexOrder MatrixOrder

private theorem posDef_congruence_eq_zero_iff {n k : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.PosDef) (E : Matrix (Fin n) (Fin k) ℂ) : Eᴴ * A * E = 0 ↔ E = 0 := by
  refine ⟨fun h => Matrix.mulVec_injective ?_, fun h => by simp [h]⟩
  funext x
  rw [Matrix.zero_mulVec]
  by_contra hx
  have hpos := hA.dotProduct_mulVec_pos hx
  have hform : star (E *ᵥ x) ⬝ᵥ (A *ᵥ (E *ᵥ x)) = star x ⬝ᵥ ((Eᴴ * A * E) *ᵥ x) := by
    simp only [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul]
  rw [hform, h, Matrix.zero_mulVec, dotProduct_zero] at hpos
  exact lt_irrefl _ hpos

private theorem compression_invariant_range_iff {n k : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) {V : Matrix (Fin n) (Fin k) ℂ} (hV : Vᴴ * V = 1) :
    A * V = V * (Vᴴ * A * V) ↔
      ∀ x ∈ LinearMap.range V.mulVecLin, A *ᵥ x ∈ LinearMap.range V.mulVecLin := by
  constructor
  · intro h x hx
    obtain ⟨y, rfl⟩ := LinearMap.mem_range.mp hx
    refine LinearMap.mem_range.mpr ⟨(Vᴴ * A * V) *ᵥ y, ?_⟩
    change V *ᵥ ((Vᴴ * A * V) *ᵥ y) = A *ᵥ (V *ᵥ y)
    rw [Matrix.mulVec_mulVec, ← h, ← Matrix.mulVec_mulVec]
  · intro h
    apply Matrix.mulVec_injective
    funext y
    obtain ⟨z, hz⟩ := LinearMap.mem_range.mp (h (V *ᵥ y) ⟨y, rfl⟩)
    change V *ᵥ z = A *ᵥ (V *ᵥ y) at hz
    have hB : (Vᴴ * A * V) *ᵥ y = z := by
      simp only [← Matrix.mulVec_mulVec]
      rw [← hz, Matrix.mulVec_mulVec, hV, Matrix.one_mulVec]
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hB, hz]

/-- The square has a positive semidefinite convexity gap at every real interpolation weight.
Math Workspace anchor: h-5c109e6d9b6e1db5 -/
theorem square_operator_convexity {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    t • A ^ 2 + (1 - t) • B ^ 2 - (t • A + (1 - t) • B) ^ 2 =
        (t * (1 - t)) • (A - B) ^ 2 ∧
      (t • A + (1 - t) • B) ^ 2 ≤ t • A ^ 2 + (1 - t) • B ^ 2 := by
  have hGap : t • A ^ 2 + (1 - t) • B ^ 2 - (t • A + (1 - t) • B) ^ 2 =
      (t * (1 - t)) • (A - B) ^ 2 := by
    simp only [pow_two, Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub,
      smul_mul_assoc, mul_smul_comm]
    module
  have hPositive : ((A - B) ^ 2).PosSemidef := by
    simpa only [pow_two, (hA.sub hB).eq] using Matrix.posSemidef_conjTranspose_mul_self (A - B)
  refine ⟨hGap, Matrix.le_iff.mpr ?_⟩
  rw [hGap]
  have hWeight : 0 ≤ algebraMap ℝ ℂ (t * (1 - t)) :=
    Complex.zero_le_real.mpr (mul_nonneg ht₀ (sub_nonneg.mpr ht₁))
  simpa only [algebraMap_smul] using hPositive.smul hWeight

/-- Squaring the isometric compression is bounded by compressing the square.
Equality holds exactly when the isometry's range is invariant under the Hermitian matrix.
Math Workspace anchor: h-198fadcd7b02f6b2 -/
theorem square_compression_le_and_eq_iff {n k : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsHermitian) {V : Matrix (Fin n) (Fin k) ℂ} (hV : Vᴴ * V = 1) :
    (Vᴴ * A * V) ^ 2 ≤ Vᴴ * A ^ 2 * V ∧
      ((Vᴴ * A * V) ^ 2 = Vᴴ * A ^ 2 * V ↔
        ∀ x ∈ LinearMap.range V.mulVecLin, A *ᵥ x ∈ LinearMap.range V.mulVecLin) := by
  let B := Vᴴ * A * V
  let T := A * V
  let S := V * B
  let E := T - S
  have hB : B.IsHermitian := Matrix.isHermitian_conjTranspose_mul_mul V hA
  have hT : Tᴴ = Vᴴ * A := by simp only [T, Matrix.conjTranspose_mul, hA.eq]
  have hS : Sᴴ = B * Vᴴ := by simp only [S, Matrix.conjTranspose_mul, hB.eq]
  have hTT : Tᴴ * T = Vᴴ * A ^ 2 * V := by rw [hT, pow_two]; simp only [T, Matrix.mul_assoc]
  have hTS : Tᴴ * S = B ^ 2 := by
    rw [hT, pow_two]
    simp only [S, B, Matrix.mul_assoc]
  have hST : Sᴴ * T = B ^ 2 := by
    rw [hS, pow_two]
    simp only [T, B, Matrix.mul_assoc]
  have hSS : Sᴴ * S = B ^ 2 := by
    rw [hS, pow_two]
    calc
      _ = B * (Vᴴ * V) * B := by simp only [S, Matrix.mul_assoc]
      _ = _ := by rw [hV, Matrix.mul_one]
  have hGap : Eᴴ * E = Vᴴ * A ^ 2 * V - B ^ 2 := by
    simp only [E, Matrix.conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub, hTT, hTS, hST, hSS]
    abel
  constructor
  · apply Matrix.le_iff.mpr
    change (Vᴴ * A ^ 2 * V - B ^ 2).PosSemidef
    rw [← hGap]
    exact Matrix.posSemidef_conjTranspose_mul_self E
  · change B ^ 2 = Vᴴ * A ^ 2 * V ↔ _
    rw [eq_comm, ← sub_eq_zero, ← hGap, Matrix.conjTranspose_mul_self_eq_zero]
    change T - S = 0 ↔ _
    rw [sub_eq_zero]
    exact compression_invariant_range_iff A hV

/-- Compressing the inverse of a positive definite complex matrix bounds the inverse of
its isometric compression. Equality holds exactly when the isometry's range is invariant.
Math Workspace anchor: h-1ce3a611efff04a5 -/
theorem inverse_compression_le_and_eq_iff {n k : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.PosDef) {V : Matrix (Fin n) (Fin k) ℂ} (hV : Vᴴ * V = 1) :
    (Vᴴ * A * V)⁻¹ ≤ Vᴴ * A⁻¹ * V ∧
      ((Vᴴ * A * V)⁻¹ = Vᴴ * A⁻¹ * V ↔
        ∀ x ∈ LinearMap.range V.mulVecLin, A *ᵥ x ∈ LinearMap.range V.mulVecLin) := by
  let B := Vᴴ * A * V
  let C := A * V * B⁻¹
  let E := V - C
  have hVi : Function.Injective V.mulVec := by
    intro x y hxy
    have h := congrArg (Vᴴ).mulVec hxy
    simpa only [Matrix.mulVec_mulVec, hV, Matrix.one_mulVec] using h
  have hB : B.PosDef := hA.conjTranspose_mul_mul_same hVi
  have hAinv : A⁻¹ * A = 1 :=
    Matrix.nonsing_inv_mul A ((Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit)
  have hBunit : IsUnit B.det := (Matrix.isUnit_iff_isUnit_det B).mp hB.isUnit
  have hBinv : B⁻¹ * B = 1 := Matrix.nonsing_inv_mul B hBunit
  have hBmul : B * B⁻¹ = 1 := Matrix.mul_nonsing_inv B hBunit
  have hLeft : A⁻¹ * C = V * B⁻¹ := by
    calc
      _ = (A⁻¹ * A) * V * B⁻¹ := by simp only [C, Matrix.mul_assoc]
      _ = _ := by rw [hAinv, Matrix.one_mul]
  have hRight : Cᴴ * A⁻¹ = B⁻¹ * Vᴴ := by
    simpa only [Matrix.conjTranspose_mul, hA.inv.isHermitian.eq, hB.inv.isHermitian.eq] using
      congrArg Matrix.conjTranspose hLeft
  have hVC : Vᴴ * A⁻¹ * C = B⁻¹ := by
    rw [Matrix.mul_assoc, hLeft, ← Matrix.mul_assoc, hV, Matrix.one_mul]
  have hCV : Cᴴ * A⁻¹ * V = B⁻¹ := by rw [hRight, Matrix.mul_assoc, hV, Matrix.mul_one]
  have hCC : Cᴴ * A⁻¹ * C = B⁻¹ := by
    rw [hRight]
    calc
      _ = B⁻¹ * (B * B⁻¹) := by simp only [C, B, Matrix.mul_assoc]
      _ = _ := by rw [hBmul, Matrix.mul_one]
  have hGap : Eᴴ * A⁻¹ * E = Vᴴ * A⁻¹ * V - B⁻¹ := by
    simp only [E, Matrix.conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub, hVC, hCV, hCC]
    abel
  have hVanishing : E = 0 ↔ A * V = V * B := by
    change V - C = 0 ↔ _
    rw [sub_eq_zero]
    change V = A * V * B⁻¹ ↔ _
    constructor
    · intro h
      calc
        A * V = (A * V * B⁻¹) * B := by rw [Matrix.mul_assoc, hBinv, Matrix.mul_one]
        _ = V * B := by rw [← h]
    · intro h
      rw [h, Matrix.mul_assoc, hBmul, Matrix.mul_one]
  constructor
  · apply Matrix.le_iff.mpr
    change (Vᴴ * A⁻¹ * V - B⁻¹).PosSemidef
    rw [← hGap]
    exact hA.inv.posSemidef.conjTranspose_mul_mul_same _
  · change B⁻¹ = Vᴴ * A⁻¹ * V ↔ _
    rw [eq_comm, ← sub_eq_zero, ← hGap, posDef_congruence_eq_zero_iff hA.inv E, hVanishing]
    exact compression_invariant_range_iff A hV

end MathLibrary.LinearAlgebra
