import MathLibrary.LinearAlgebra.MatrixPerspectiveHomogeneity
import MathLibrary.LinearAlgebra.WeightedGeometricMeanJointConcavity

/-!
# Scaling and superadditivity of the complex weighted geometric mean

The actual geometric mean is the fractional-power perspective of the ordered
pair with the second input in the numerator. The perspective scaling theorem
and the midpoint case of joint concavity give both conclusions of Exercise 178.3.
-/

namespace MathLibrary.LinearAlgebra

noncomputable section

open Matrix Set
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

local instance geometricMeanScaleRealNormedSpace (n : Type*) [Fintype n] [DecidableEq n] :
    NormedSpace ℝ (Matrix n n ℂ) :=
  NormedSpace.restrictScalars ℝ ℂ (Matrix n n ℂ)

local instance geometricMeanScaleCStarAlgebra (n : Type*) [Fintype n] [DecidableEq n] :
    CStarAlgebra (Matrix n n ℂ) where

private theorem geometricMean_scale_real_smul {n : Type*} (r : ℝ) (M : Matrix n n ℂ) :
    (r : ℂ) • M = r • M :=
  IsScalarTower.algebraMap_smul ℂ r M

variable {n : Type} [Fintype n] [DecidableEq n]

private theorem geometricMean_positive_homogeneity {A B : Matrix n n ℂ}
    (hA : A.PosDef) (hB : B.PosDef) {c : ℝ} (hc : 0 < c) (t : ℝ) :
    complexWeightedGeometricMean (c • A) (c • B) t = c • complexWeightedGeometricMean A B t := by
  have hInv : ((CFC.sqrt A)⁻¹).IsHermitian := hA.isStrictlyPositive.sqrt.posDef.inv.isHermitian
  have hNormalized : (matrixPerspectiveNormalized B A).PosSemidef := by
    simpa only [matrixPerspectiveNormalized, hInv.eq] using
      hB.posSemidef.conjTranspose_mul_mul_same ((CFC.sqrt A)⁻¹)
  have hDomain : (B, A) ∈ matrixPerspectiveDomain (Ici 0) :=
    ⟨hB.isHermitian, hA, fun _ hx => spectrum_nonneg_of_nonneg hNormalized.nonneg hx⟩
  have hScale := exercise_177_5_positive_homogeneity (fun x : ℝ => x ^ t) hDomain hc
  have hScaledA : (c • A).PosDef := hScale.1.2.1
  have hScaledB : (c • B).PosDef := hB.smul hc
  rw [complex_weighted_geometric_mean_eq_perspective hScaledA hScaledB.posSemidef,
    complex_weighted_geometric_mean_eq_perspective hA hB.posSemidef]
  exact hScale.2.2.2.2

/-- For the same actual weighted geometric mean on complex positive-definite
matrices, simultaneous positive scaling is homogeneous and joint superadditivity
holds for every weight in the closed unit interval.

Math Workspace anchor: h-6686a71a4295b929 -/
theorem exercise_178_3_geometric_mean_homogeneity_and_superadditivity
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (∀ {A B : Matrix n n ℂ}, A.PosDef → B.PosDef → ∀ {c : ℝ}, 0 < c →
      complexWeightedGeometricMean (c • A) (c • B) t = c • complexWeightedGeometricMean A B t) ∧
    (∀ {A₁ A₂ B₁ B₂ : Matrix n n ℂ}, A₁.PosDef → A₂.PosDef → B₁.PosDef → B₂.PosDef →
      complexWeightedGeometricMean A₁ B₁ t + complexWeightedGeometricMean A₂ B₂ t ≤
        complexWeightedGeometricMean (A₁ + A₂) (B₁ + B₂) t) := by
  refine ⟨?_, ?_⟩
  · intro A B hA hB c hc
    exact geometricMean_positive_homogeneity hA hB hc t
  intro A₁ A₂ B₁ B₂ hA₁ hA₂ hB₁ hB₂
  have hScale := geometricMean_positive_homogeneity (hA₁.add_posSemidef hA₂.posSemidef)
    (hB₁.add_posSemidef hB₂.posSemidef) (by norm_num : 0 < (1 / 2 : ℝ)) t
  have hMid :
      (1 / 2 : ℝ) • (complexWeightedGeometricMean A₁ B₁ t + complexWeightedGeometricMean A₂ B₂ t) ≤
        (1 / 2 : ℝ) • complexWeightedGeometricMean (A₁ + A₂) (B₁ + B₂) t := by
    rw [← hScale]
    have hθ : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
    have hCompl : 1 - (1 / 2 : ℝ) = 1 / 2 := by norm_num
    simpa only [hCompl, ← geometricMean_scale_real_smul, smul_add] using
      (complex_weighted_geometric_mean_joint_concavity hA₁ hA₂ hB₁ hB₂ hθ ht)
  rw [Matrix.le_iff] at hMid ⊢
  rw [← geometricMean_scale_real_smul, ← geometricMean_scale_real_smul, ← smul_sub] at hMid
  have hTwo : 0 ≤ ((2 : ℝ) : ℂ) := Complex.zero_le_real.mpr (by norm_num)
  have hCancel : ((2 : ℝ) : ℂ) * ((1 / 2 : ℝ) : ℂ) = 1 := by
    exact_mod_cast (show (2 : ℝ) * (1 / 2) = 1 by norm_num)
  simpa only [smul_smul, hCancel, one_smul] using hMid.smul hTwo

end

end MathLibrary.LinearAlgebra
