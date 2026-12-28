import MathLibrary.LinearAlgebra.FractionalPowerConcavity
import MathLibrary.LinearAlgebra.MatrixPerspectiveJointConvexity

namespace MathLibrary.LinearAlgebra

noncomputable section

open Matrix Set
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

local instance weightedMeanRealNormedSpace (m n : Type*) [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] : NormedSpace ℝ (Matrix m n ℂ) :=
  NormedSpace.restrictScalars ℝ ℂ (Matrix m n ℂ)

local instance weightedMeanCStarAlgebra (n : Type*) [Fintype n] [DecidableEq n] :
    CStarAlgebra (Matrix n n ℂ) where

private theorem cfc_submatrix_equiv {m n : Type} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (e : n ≃ m) (f : ℝ → ℝ)
    {X : Matrix m m ℂ} (hX : X.IsHermitian) :
    (cfc f X).submatrix e e = cfc f (X.submatrix e e) := by
  let φ : Matrix m m ℂ →⋆ₐ[ℝ] Matrix n n ℂ :=
    { (Matrix.reindexAlgEquiv ℝ ℂ e.symm).toAlgHom with
      map_star' := fun T => rfl }
  have hCont : Continuous φ := by
    apply continuous_pi fun i => continuous_pi fun j => ?_
    change Continuous (fun T : Matrix m m ℂ => T (e i) (e j))
    exact (continuous_apply _).comp (continuous_apply _)
  have hFinite : (spectrum ℝ X).Finite := by
    rw [hX.spectrum_real_eq_range_eigenvalues]
    exact Set.finite_range _
  change φ (cfc f X) = cfc f (φ X)
  exact φ.map_cfc f X (hFinite.continuousOn f) hCont hX.isSelfAdjoint (hX.isSelfAdjoint.map φ)

private theorem fractional_power_compression_concave {t : ℝ} (ht : t ∈ Ioo 0 1) :
    MatrixCompressionConcaveOn (fun x : ℝ => x ^ t) (Ici 0) := by
  intro m n _ _ _ _ X V hX hSpectrum hV
  have hXpos : X.PosSemidef :=
    hX.posSemidef_iff_eigenvalues_nonneg.mpr fun i =>
      hSpectrum (hX.eigenvalues_mem_spectrum_real i)
  let e := (Fintype.equivFin m).symm
  let d := (Fintype.equivFin n).symm
  let Y := X.submatrix e e
  let W := V.submatrix e d
  have hY : Y.PosSemidef := (Matrix.posSemidef_submatrix_equiv e).mpr hXpos
  have hW : Wᴴ * W = 1 := by
    simp only [W, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, hV, Matrix.submatrix_one_equiv]
  have hCompress (Z : Matrix m m ℂ) :
      Wᴴ * Z.submatrix e e * W = (Vᴴ * Z * V).submatrix d d := by
    simp only [W, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv]
  have hCompressed : (Wᴴ * Y * W).PosSemidef := hY.conjTranspose_mul_mul_same W
  have hCX := hXpos.conjTranspose_mul_mul_same V
  have h := matrix_rpow_compression hY ht hW
  rw [CFC.rpow_eq_cfc_real hY.nonneg, CFC.rpow_eq_cfc_real hCompressed.nonneg] at h
  change Wᴴ * cfc (fun x : ℝ => x ^ t) (X.submatrix e e) * W ≤
    cfc (fun x : ℝ => x ^ t) (Wᴴ * X.submatrix e e * W) at h
  rw [← cfc_submatrix_equiv e _ hX, hCompress, hCompress, ← cfc_submatrix_equiv d _ hCX.isHermitian] at h
  apply Matrix.le_iff.mpr
  apply (Matrix.posSemidef_submatrix_equiv d).mp
  rw [Matrix.submatrix_sub]
  exact Matrix.le_iff.mp h

variable {n : Type} [Fintype n] [DecidableEq n]

/-- Math Workspace anchor: h-3785159724c1c3a6

The actual weighted geometric mean of complex matrices, based at its first input. -/
def complexWeightedGeometricMean (A B : Matrix n n ℂ) (t : ℝ) : Matrix n n ℂ :=
  CFC.sqrt A * CFC.rpow (matrixPerspectiveNormalized B A) t * CFC.sqrt A

private theorem geometricMean_normalized_posSemidef {A B : Matrix n n ℂ}
    (hA : A.PosDef) (hB : B.PosSemidef) :
    (matrixPerspectiveNormalized B A).PosSemidef := by
  have hR : ((CFC.sqrt A)⁻¹).IsHermitian := hA.isStrictlyPositive.sqrt.posDef.inv.isHermitian
  simpa only [matrixPerspectiveNormalized, hR.eq] using
    hB.conjTranspose_mul_mul_same ((CFC.sqrt A)⁻¹)

/-- Math Workspace anchor: h-3785159724c1c3a6

The weighted geometric mean is the fractional-power perspective of the ordered pair (B,A). -/
theorem complex_weighted_geometric_mean_eq_perspective {A B : Matrix n n ℂ}
    (hA : A.PosDef) (hB : B.PosSemidef) (t : ℝ) :
    complexWeightedGeometricMean A B t = matrixPerspectiveCfc (fun x : ℝ => x ^ t) B A := by
  unfold complexWeightedGeometricMean matrixPerspectiveCfc
  rw [CFC.rpow_eq_pow, CFC.rpow_eq_cfc_real (geometricMean_normalized_posSemidef hA hB).nonneg]

/-- Math Workspace anchor: h-3785159724c1c3a6

At weight zero the mean is A; at weight one it is B. -/
theorem complex_weighted_geometric_mean_endpoints {A B : Matrix n n ℂ}
    (hA : A.PosDef) (hB : B.PosSemidef) :
    complexWeightedGeometricMean A B 0 = A ∧ complexWeightedGeometricMean A B 1 = B := by
  have hn := (geometricMean_normalized_posSemidef hA hB).nonneg
  have hDet := (Matrix.isUnit_iff_isUnit_det (CFC.sqrt A)).mp hA.isStrictlyPositive.sqrt.posDef.isUnit
  constructor
  · rw [complexWeightedGeometricMean, CFC.rpow_eq_pow, CFC.rpow_zero _ hn,
      Matrix.mul_one, CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg]
  · rw [complexWeightedGeometricMean, CFC.rpow_eq_pow, CFC.rpow_one _ hn, matrixPerspectiveNormalized]
    calc
      _ = (CFC.sqrt A * (CFC.sqrt A)⁻¹) * B * ((CFC.sqrt A)⁻¹ * CFC.sqrt A) := by
        simp only [Matrix.mul_assoc]
      _ = _ := by
        rw [Matrix.mul_nonsing_inv _ hDet, Matrix.nonsing_inv_mul _ hDet, Matrix.one_mul, Matrix.mul_one]

/-- Math Workspace anchor: h-3785159724c1c3a6

Positive definite complex matrices satisfy the joint Löwner concavity inequality for
all real exponents and mixture weights in the closed unit interval. -/
theorem complex_weighted_geometric_mean_joint_concavity
    {A₁ A₂ B₁ B₂ : Matrix n n ℂ} (hA₁ : A₁.PosDef) (hA₂ : A₂.PosDef)
    (hB₁ : B₁.PosDef) (hB₂ : B₂.PosDef) {θ t : ℝ} (hθ : θ ∈ Icc 0 1) (ht : t ∈ Icc 0 1) :
    θ • complexWeightedGeometricMean A₁ B₁ t + (1 - θ) • complexWeightedGeometricMean A₂ B₂ t ≤
      complexWeightedGeometricMean (θ • A₁ + (1 - θ) • A₂) (θ • B₁ + (1 - θ) • B₂) t := by
  let A := θ • A₁ + (1 - θ) • A₂
  let B := θ • B₁ + (1 - θ) • B₂
  have hI₁ : spectrum ℝ (matrixPerspectiveNormalized B₁ A₁) ⊆ Ici 0 :=
    fun x hx => spectrum_nonneg_of_nonneg (geometricMean_normalized_posSemidef hA₁ hB₁.posSemidef).nonneg hx
  have hI₂ : spectrum ℝ (matrixPerspectiveNormalized B₂ A₂) ⊆ Ici 0 :=
    fun x hx => spectrum_nonneg_of_nonneg (geometricMean_normalized_posSemidef hA₂ hB₂.posSemidef).nonneg hx
  have hP := matrix_perspective_joint_convexity (convex_Ici (𝕜 := ℝ) 0) (fun x : ℝ => x ^ t)
    hB₁.isHermitian hB₂.isHermitian hA₁ hA₂ hI₁ hI₂ hθ.1 hθ.2
  have hA : A.PosDef := hP.2.1
  have hB : B.PosSemidef := by
    have h₁ : 0 ≤ algebraMap ℝ ℂ θ := Complex.zero_le_real.mpr hθ.1
    have h₂ : 0 ≤ algebraMap ℝ ℂ (1 - θ) := Complex.zero_le_real.mpr (sub_nonneg.mpr hθ.2)
    simpa only [B, algebraMap_smul] using (hB₁.posSemidef.smul h₁).add (hB₂.posSemidef.smul h₂)
  change θ • complexWeightedGeometricMean A₁ B₁ t + (1 - θ) • complexWeightedGeometricMean A₂ B₂ t ≤
    complexWeightedGeometricMean A B t
  rcases eq_or_lt_of_le ht.1 with hZero | hPos
  · subst t
    rw [(complex_weighted_geometric_mean_endpoints hA₁ hB₁.posSemidef).1,
      (complex_weighted_geometric_mean_endpoints hA₂ hB₂.posSemidef).1,
      (complex_weighted_geometric_mean_endpoints hA hB).1]
  rcases eq_or_lt_of_le ht.2 with hOne | hLt
  · subst t
    rw [(complex_weighted_geometric_mean_endpoints hA₁ hB₁.posSemidef).2,
      (complex_weighted_geometric_mean_endpoints hA₂ hB₂.posSemidef).2,
      (complex_weighted_geometric_mean_endpoints hA hB).2]
  rw [complex_weighted_geometric_mean_eq_perspective hA₁ hB₁.posSemidef,
    complex_weighted_geometric_mean_eq_perspective hA₂ hB₂.posSemidef,
    complex_weighted_geometric_mean_eq_perspective hA hB]
  exact hP.2.2.2.2 (fractional_power_compression_concave ⟨hPos, hLt⟩)

end

end MathLibrary.LinearAlgebra
