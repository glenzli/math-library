import MathLibrary.LinearAlgebra.MatrixPerspectiveJointConvexity
import Mathlib.Analysis.Convex.Function
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

namespace MathLibrary.LinearAlgebra

noncomputable section

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

local instance perspectiveScaleRealNormedSpace (n : Type*) [Fintype n] [DecidableEq n] :
    NormedSpace ℝ (Matrix n n ℂ) := NormedSpace.restrictScalars ℝ ℂ (Matrix n n ℂ)

local instance perspectiveScaleCStarAlgebra (n : Type*) [Fintype n] [DecidableEq n] :
    CStarAlgebra (Matrix n n ℂ) where

private theorem perspective_scale_real_smul {n : Type*} (r : ℝ) (M : Matrix n n ℂ) :
    (r : ℂ) • M = r • M := IsScalarTower.algebraMap_smul ℂ r M

/-- The legal numerator and denominator pairs for the Hermitian matrix perspective on `I`. -/
def matrixPerspectiveDomain {n : Type*} [Fintype n] [DecidableEq n] (I : Set ℝ) :
    Set (Matrix n n ℂ × Matrix n n ℂ) :=
  {p | p.1.IsHermitian ∧ p.2.PosDef ∧ spectrum ℝ (matrixPerspectiveNormalized p.1 p.2) ⊆ I}

/-- Simultaneous positive scaling preserves the perspective domain and normalized matrix.
The actual two square-root factors scale the perspective by the original scalar.
Math Workspace anchor: h-afdd7d4c368a2d9c -/
theorem exercise_177_5_positive_homogeneity {n : Type*} [Fintype n] [DecidableEq n]
    {I : Set ℝ} (f : ℝ → ℝ) {A B : Matrix n n ℂ} (hDomain : (A, B) ∈ matrixPerspectiveDomain I)
    {c : ℝ} (hc : 0 < c) :
    (c • A, c • B) ∈ matrixPerspectiveDomain I ∧
      CFC.sqrt (c • B) = Real.sqrt c • CFC.sqrt B ∧
      (CFC.sqrt (c • B))⁻¹ = (Real.sqrt c)⁻¹ • (CFC.sqrt B)⁻¹ ∧
      matrixPerspectiveNormalized (c • A) (c • B) = matrixPerspectiveNormalized A B ∧
      matrixPerspectiveCfc f (c • A) (c • B) = c • matrixPerspectiveCfc f A B := by
  rcases hDomain with ⟨hA, hB, hSpectrum⟩
  change B.PosDef at hB
  have hScaledA : (c • A).IsHermitian := hA.smul (by simp [IsSelfAdjoint])
  have hScaledB : (c • B).PosDef := hB.smul hc
  let r := Real.sqrt c
  have hr : 0 < r := Real.sqrt_pos.2 hc
  have hSquare : r * r = c := Real.mul_self_sqrt hc.le
  have hSquareC : (r : ℂ) * (r : ℂ) = (c : ℂ) := by exact_mod_cast hSquare
  have hRoot : CFC.sqrt (c • B) = r • CFC.sqrt B := by
    rw [← perspective_scale_real_smul r]
    apply CFC.sqrt_unique _
      ((CFC.sqrt_nonneg B).posSemidef.smul (Complex.zero_le_real.mpr hr.le)).nonneg
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hSquareC,
      CFC.sqrt_mul_sqrt_self B hB.posSemidef.nonneg, perspective_scale_real_smul]
  have hRootInv : (CFC.sqrt (c • B))⁻¹ = r⁻¹ • (CFC.sqrt B)⁻¹ := by
    rw [hRoot, ← perspective_scale_real_smul r, ← perspective_scale_real_smul r⁻¹]
    apply Matrix.inv_eq_right_inv
    have hInverse : (r : ℂ) * ((r⁻¹ : ℝ) : ℂ) = 1 := by
      exact_mod_cast mul_inv_cancel₀ hr.ne'
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hInverse, one_smul]
    have hUnit : IsUnit (CFC.sqrt B) := hB.isStrictlyPositive.sqrt.posDef.isUnit
    exact Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hUnit)
  have hCancel : r⁻¹ * c * r⁻¹ = 1 := by
    rw [← hSquare]
    field_simp
  have hCancelC : ((r⁻¹ : ℝ) : ℂ) * (c : ℂ) * ((r⁻¹ : ℝ) : ℂ) = 1 := by exact_mod_cast hCancel
  have hNormalized :
      matrixPerspectiveNormalized (c • A) (c • B) = matrixPerspectiveNormalized A B := by
    unfold matrixPerspectiveNormalized
    rw [hRootInv]
    simp only [← perspective_scale_real_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      ← mul_assoc, hCancelC, one_smul]
  refine ⟨⟨hScaledA, hScaledB, ?_⟩, hRoot, hRootInv, hNormalized, ?_⟩
  · simpa only [hNormalized] using hSpectrum
  · unfold matrixPerspectiveCfc
    rw [hRoot, hNormalized]
    simp only [← perspective_scale_real_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hSquareC]

/-- Joint convexity on the actual spectral domain and positive homogeneity imply
subadditivity in Löwner order. The sum belongs to the same domain.
Math Workspace anchor: h-afdd7d4c368a2d9c -/
theorem exercise_177_5_subadditivity {n : Type*} [Fintype n] [DecidableEq n]
    {I : Set ℝ} (f : ℝ → ℝ)
    (hJoint : ConvexOn ℝ (matrixPerspectiveDomain (n := n) I)
      (fun p => matrixPerspectiveCfc f p.1 p.2))
    {A₁ B₁ A₂ B₂ : Matrix n n ℂ} (h₁ : (A₁, B₁) ∈ matrixPerspectiveDomain I)
    (h₂ : (A₂, B₂) ∈ matrixPerspectiveDomain I) :
    (A₁ + A₂, B₁ + B₂) ∈ matrixPerspectiveDomain I ∧
      matrixPerspectiveCfc f (A₁ + A₂) (B₁ + B₂) ≤
        matrixPerspectiveCfc f A₁ B₁ + matrixPerspectiveCfc f A₂ B₂ := by
  let t : ℝ := 1 / 2
  let A := t • A₁ + t • A₂
  let B := t • B₁ + t • B₂
  have ht : 0 ≤ t := by norm_num [t]
  have htt : t + t = 1 := by norm_num [t]
  have hFactor : ((2 : ℝ) : ℂ) * (t : ℂ) = 1 := by
    exact_mod_cast (show (2 : ℝ) * t = 1 by norm_num [t])
  have hMid : (A, B) ∈ matrixPerspectiveDomain I := hJoint.1 h₁ h₂ ht ht htt
  have hMidLe : matrixPerspectiveCfc f A B ≤
      t • matrixPerspectiveCfc f A₁ B₁ + t • matrixPerspectiveCfc f A₂ B₂ :=
    hJoint.2 h₁ h₂ ht ht htt
  have hScaleA : (2 : ℝ) • A = A₁ + A₂ := by
    simp only [A, ← perspective_scale_real_smul, smul_add, smul_smul, hFactor, one_smul]
  have hScaleB : (2 : ℝ) • B = B₁ + B₂ := by
    simp only [B, ← perspective_scale_real_smul, smul_add, smul_smul, hFactor, one_smul]
  have hScale := exercise_177_5_positive_homogeneity f hMid (show 0 < (2 : ℝ) by norm_num)
  refine ⟨by simpa only [hScaleA, hScaleB] using hScale.1, ?_⟩
  have hOrder : (2 : ℝ) • matrixPerspectiveCfc f A B ≤
      (2 : ℝ) • (t • matrixPerspectiveCfc f A₁ B₁ + t • matrixPerspectiveCfc f A₂ B₂) := by
    rw [Matrix.le_iff] at hMidLe ⊢
    simp only [← perspective_scale_real_smul (2 : ℝ), ← smul_sub]
    exact hMidLe.smul (Complex.zero_le_real.mpr (by norm_num))
  rw [← hScale.2.2.2.2, hScaleA, hScaleB] at hOrder
  simpa only [← perspective_scale_real_smul, smul_add, smul_smul, hFactor, one_smul] using hOrder

end
end MathLibrary.LinearAlgebra
