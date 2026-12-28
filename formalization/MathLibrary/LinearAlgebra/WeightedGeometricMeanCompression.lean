import MathLibrary.LinearAlgebra.WeightedGeometricMeanJointConcavity
import MathLibrary.LinearAlgebra.MatrixPerspectiveCongruence
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

namespace MathLibrary.LinearAlgebra

noncomputable section

open Matrix Set
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

local instance geometricCompressionRealNormedSpace (m n : Type*) [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] : NormedSpace ℝ (Matrix m n ℂ) :=
  NormedSpace.restrictScalars ℝ ℂ (Matrix m n ℂ)

local instance geometricCompressionCStarAlgebra (n : Type*) [Fintype n] [DecidableEq n] :
    CStarAlgebra (Matrix n n ℂ) where

private theorem fullColumnRank_mulVec_injective {n k : ℕ} {S : Matrix (Fin n) (Fin k) ℂ}
    (hS : S.rank = k) : Function.Injective S.mulVec := by
  have h := S.mulVecLin.finrank_range_add_finrank_ker
  have hDim : Module.finrank ℂ (Fin k → ℂ) = k := by simp
  change S.rank + Module.finrank ℂ (LinearMap.ker S.mulVecLin) = _ at h
  rw [hS, hDim] at h
  have hZero : Module.finrank ℂ (LinearMap.ker S.mulVecLin) = 0 := by omega
  exact LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp hZero)

private theorem geometric_mean_cancel_sandwich {n : Type*} [Fintype n] [DecidableEq n]
    {P : Matrix n n ℂ} (hP : IsUnit P) (X : Matrix n n ℂ) :
    P * (P⁻¹ * X * P⁻¹) * P = X := by
  have hDet := (Matrix.isUnit_iff_isUnit_det P).mp hP
  calc
    _ = (P * P⁻¹) * X * (P⁻¹ * P) := by simp only [Matrix.mul_assoc]
    _ = _ := by
      rw [Matrix.mul_nonsing_inv P hDet, Matrix.nonsing_inv_mul P hDet, Matrix.one_mul, Matrix.mul_one]

private theorem geometric_mean_compression_interior {n k : ℕ}
    {A B : Matrix (Fin n) (Fin n) ℂ} {S : Matrix (Fin n) (Fin k) ℂ}
    (hA : A.PosDef) (hB : B.PosDef) (hA' : (Sᴴ * A * S).PosDef)
    {t : ℝ} (ht : t ∈ Ioo 0 1) :
    Sᴴ * complexWeightedGeometricMean A B t * S ≤
      complexWeightedGeometricMean (Sᴴ * A * S) (Sᴴ * B * S) t := by
  let R := CFC.sqrt A
  let P := CFC.sqrt (Sᴴ * A * S)
  let C := matrixPerspectiveNormalized B A
  let V := R * S * P⁻¹
  have hR : R.PosDef := hA.isStrictlyPositive.sqrt.posDef
  have hP : P.PosDef := hA'.isStrictlyPositive.sqrt.posDef
  have hRH : Rᴴ = R := hR.isHermitian.eq
  have hPH : Pᴴ = P := hP.isHermitian.eq
  have hPInvH : (P⁻¹)ᴴ = P⁻¹ := hP.inv.isHermitian.eq
  have hRSq : R * R = A := CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg
  have hPSq : P * P = Sᴴ * A * S := CFC.sqrt_mul_sqrt_self _ hA'.posSemidef.nonneg
  have hCompress (X : Matrix (Fin n) (Fin n) ℂ) :
      Vᴴ * X * V = P⁻¹ * (Sᴴ * (R * X * R) * S) * P⁻¹ := by
    simp only [V, Matrix.conjTranspose_mul, hPInvH, hRH, Matrix.mul_assoc]
  have hV : Vᴴ * V = 1 := by
    have hDet := (Matrix.isUnit_iff_isUnit_det P).mp hP.isUnit
    calc
      _ = Vᴴ * (1 : Matrix (Fin n) (Fin n) ℂ) * V := by rw [Matrix.mul_one]
      _ = P⁻¹ * (Sᴴ * (R * 1 * R) * S) * P⁻¹ := hCompress 1
      _ = P⁻¹ * (Sᴴ * A * S) * P⁻¹ := by rw [Matrix.mul_one, hRSq]
      _ = (P⁻¹ * P) * (P * P⁻¹) := by rw [← hPSq]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [Matrix.nonsing_inv_mul P hDet, Matrix.mul_nonsing_inv P hDet, Matrix.mul_one]
  have hUndo : R * C * R = B := geometric_mean_cancel_sandwich hR.isUnit B
  have hNorm : Vᴴ * C * V = matrixPerspectiveNormalized (Sᴴ * B * S) (Sᴴ * A * S) := by
    rw [hCompress, hUndo]
    rfl
  have hC : C.PosSemidef := by
    change (R⁻¹ * B * R⁻¹).PosSemidef
    simpa only [hR.inv.isHermitian.eq] using hB.posSemidef.conjTranspose_mul_mul_same R⁻¹
  have hJensen := matrix_rpow_compression hC ht hV
  have hCongruence : P * (Vᴴ * C ^ t * V) * P ≤ P * (Vᴴ * C * V) ^ t * P := by
    apply Matrix.le_iff.mpr
    rw [← Matrix.sub_mul, ← Matrix.mul_sub]
    simpa only [hPH] using (Matrix.le_iff.mp hJensen).conjTranspose_mul_mul_same P
  change Sᴴ * (R * C ^ t * R) * S ≤
    P * (matrixPerspectiveNormalized (Sᴴ * B * S) (Sᴴ * A * S)) ^ t * P
  calc
    _ = P * (Vᴴ * C ^ t * V) * P := by
      rw [hCompress, geometric_mean_cancel_sandwich hP.isUnit]
    _ ≤ P * (Vᴴ * C * V) ^ t * P := hCongruence
    _ = _ := by rw [hNorm]

/-- Math Workspace anchor: h-259901475f70d2e8

Full-column-rank compression of positive definite complex matrices preserves positive
definiteness, satisfies the weighted geometric-mean inequality, and has equality at both
exponent endpoints. -/
theorem complex_weighted_geometric_mean_compression {n k : ℕ}
    {A B : Matrix (Fin n) (Fin n) ℂ} {S : Matrix (Fin n) (Fin k) ℂ}
    (hA : A.PosDef) (hB : B.PosDef) (hS : S.rank = k) :
    let A' := Sᴴ * A * S
    let B' := Sᴴ * B * S
    A'.PosDef ∧ B'.PosDef ∧
      (∀ t ∈ Icc 0 1, Sᴴ * complexWeightedGeometricMean A B t * S ≤
        complexWeightedGeometricMean A' B' t) ∧
      Sᴴ * complexWeightedGeometricMean A B 0 * S = complexWeightedGeometricMean A' B' 0 ∧
      Sᴴ * complexWeightedGeometricMean A B 1 * S = complexWeightedGeometricMean A' B' 1 := by
  intro A' B'
  have hInj := fullColumnRank_mulVec_injective hS
  have hA' : A'.PosDef := hA.conjTranspose_mul_mul_same hInj
  have hB' : B'.PosDef := hB.conjTranspose_mul_mul_same hInj
  obtain ⟨hZero, hOne⟩ := complex_weighted_geometric_mean_endpoints hA hB.posSemidef
  obtain ⟨hZero', hOne'⟩ := complex_weighted_geometric_mean_endpoints hA' hB'.posSemidef
  have hAtZero : Sᴴ * complexWeightedGeometricMean A B 0 * S = complexWeightedGeometricMean A' B' 0 := by
    rw [hZero, hZero']
  have hAtOne : Sᴴ * complexWeightedGeometricMean A B 1 * S = complexWeightedGeometricMean A' B' 1 := by
    rw [hOne, hOne']
  refine ⟨hA', hB', ?_, hAtZero, hAtOne⟩
  intro t ht
  rcases eq_or_lt_of_le ht.1 with h0 | h0
  · subst t
    exact hAtZero.le
  rcases eq_or_lt_of_le ht.2 with h1 | h1
  · subst t
    exact hAtOne.le
  exact geometric_mean_compression_interior hA hB hA' ⟨h0, h1⟩

/-- Math Workspace anchor: h-259901475f70d2e8

For the square invertible case, the complex weighted geometric mean is equivariant
under actual matrix congruence. -/
theorem complex_weighted_geometric_mean_compression_eq_of_isUnit
    {n : Type} [Fintype n] [DecidableEq n] {A B S : Matrix n n ℂ}
    (hA : A.PosDef) (hB : B.PosDef) (hS : IsUnit S) (t : ℝ) :
    complexWeightedGeometricMean (Sᴴ * A * S) (Sᴴ * B * S) t =
      Sᴴ * complexWeightedGeometricMean A B t * S := by
  have hA' : (Sᴴ * A * S).PosDef := hS.posDef_star_left_conjugate_iff.mpr hA
  have hB' : (Sᴴ * B * S).PosDef := hS.posDef_star_left_conjugate_iff.mpr hB
  rw [complex_weighted_geometric_mean_eq_perspective hA' hB'.posSemidef,
    complex_weighted_geometric_mean_eq_perspective hA hB.posSemidef]
  exact (matrix_perspective_invertible_congruence (fun x : ℝ => x ^ t) hB.isHermitian hA hS).2.2.2

end

end MathLibrary.LinearAlgebra
