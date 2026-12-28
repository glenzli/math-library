import MathLibrary.LinearAlgebra.OperatorConcaveJensen
import MathLibrary.LinearAlgebra.WeightedGeometricMeanJointConcavity

namespace MathLibrary.LinearAlgebra

noncomputable section

open Matrix Set
open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator

local instance familyCompressionRealNormedSpace (m n : ℕ) :
    NormedSpace ℝ (Matrix (Fin m) (Fin n) ℂ) :=
  NormedSpace.restrictScalars ℝ ℂ (Matrix (Fin m) (Fin n) ℂ)

local instance familyCompressionCStarAlgebra (n : ℕ) :
    CStarAlgebra (Matrix (Fin n) (Fin n) ℂ) where

variable {ι : Type*} [Fintype ι] {n k : ℕ}

/-- Math Workspace anchor: h-6cd18a9438100cb8

The complex linear map whose value is the actual finite sum of matrix compressions. -/
def finiteMatrixCompression (S : ι → Matrix (Fin n) (Fin k) ℂ) :
    Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin k) (Fin k) ℂ where
  toFun T := ∑ i, (S i)ᴴ * T * S i
  map_add' X Y := by
    simp only [Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]
  map_smul' a X := by
    simp only [Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum, RingHom.id_apply]

/-- Math Workspace anchor: h-6cd18a9438100cb8

Every finite sum of actual compressions preserves positive semidefiniteness. -/
theorem finite_matrix_compression_posSemidef (S : ι → Matrix (Fin n) (Fin k) ℂ)
    {T : Matrix (Fin n) (Fin n) ℂ} (hT : T.PosSemidef) :
    (finiteMatrixCompression S T).PosSemidef :=
  Matrix.posSemidef_sum Finset.univ fun i _ => hT.conjTranspose_mul_mul_same (S i)

private theorem finite_matrix_compression_quadratic (S : ι → Matrix (Fin n) (Fin k) ℂ)
    (T : Matrix (Fin n) (Fin n) ℂ) (z : Fin k → ℂ) :
    star z ⬝ᵥ (finiteMatrixCompression S T *ᵥ z) =
      ∑ i, star (S i *ᵥ z) ⬝ᵥ (T *ᵥ (S i *ᵥ z)) := by
  change star z ⬝ᵥ ((∑ i, (S i)ᴴ * T * S i) *ᵥ z) = _
  rw [Matrix.sum_mulVec, dotProduct_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [star_mulVec, dotProduct_mulVec, vecMul_vecMul, Matrix.mul_assoc]

/-- Math Workspace anchor: h-6cd18a9438100cb8

A strictly positive sum of the Gram matrices forces strict positivity of the
compression sum of every positive definite input. -/
theorem finite_matrix_compression_posDef (S : ι → Matrix (Fin n) (Fin k) ℂ)
    (hS : (∑ i, (S i)ᴴ * S i).PosDef)
    {T : Matrix (Fin n) (Fin n) ℂ} (hT : T.PosDef) :
    (finiteMatrixCompression S T).PosDef := by
  apply Matrix.PosDef.of_dotProduct_mulVec_pos
    (finite_matrix_compression_posSemidef S hT.posSemidef).isHermitian
  intro z hz
  have hSome : ∃ i, S i *ᵥ z ≠ 0 := by
    by_contra! hNone
    have hGram : (finiteMatrixCompression S (1 : Matrix (Fin n) (Fin n) ℂ)).PosDef := by
      change (∑ i, (S i)ᴴ * (1 : Matrix (Fin n) (Fin n) ℂ) * S i).PosDef
      simpa only [Matrix.mul_one] using hS
    have hPos := hGram.dotProduct_mulVec_pos hz
    rw [finite_matrix_compression_quadratic] at hPos
    simp [hNone] at hPos
  obtain ⟨i, hi⟩ := hSome
  rw [finite_matrix_compression_quadratic]
  exact Finset.sum_pos' (fun j _ => hT.posSemidef.dotProduct_mulVec_nonneg _)
    ⟨i, Finset.mem_univ i, hT.dotProduct_mulVec_pos hi⟩

private theorem finite_geometric_mean_compression_interior
    (S : ι → Matrix (Fin n) (Fin k) ℂ) {A B : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.PosDef) (hB : B.PosDef) (hA' : (finiteMatrixCompression S A).PosDef)
    {t : ℝ} (ht : t ∈ Ioo 0 1) :
    finiteMatrixCompression S (complexWeightedGeometricMean A B t) ≤
      complexWeightedGeometricMean (finiteMatrixCompression S A) (finiteMatrixCompression S B) t := by
  classical
  let Φ := finiteMatrixCompression S
  let R := CFC.sqrt A
  let P := CFC.sqrt (Φ A)
  let C := matrixPerspectiveNormalized B A
  let V (i : ι) := R * S i * P⁻¹
  have hR : R.PosDef := hA.isStrictlyPositive.sqrt.posDef
  have hP : P.PosDef := hA'.isStrictlyPositive.sqrt.posDef
  have hRH : Rᴴ = R := hR.isHermitian.eq
  have hPH : Pᴴ = P := hP.isHermitian.eq
  have hPInvH : (P⁻¹)ᴴ = P⁻¹ := hP.inv.isHermitian.eq
  have hRSq : R * R = A := CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg
  have hPSq : P * P = Φ A := CFC.sqrt_mul_sqrt_self _ hA'.posSemidef.nonneg
  have hCancel {m : ℕ} {Q : Matrix (Fin m) (Fin m) ℂ} (hQ : IsUnit Q)
      (X : Matrix (Fin m) (Fin m) ℂ) : Q * (Q⁻¹ * X * Q⁻¹) * Q = X := by
    have hDet := (Matrix.isUnit_iff_isUnit_det Q).mp hQ
    calc
      _ = (Q * Q⁻¹) * X * (Q⁻¹ * Q) := by simp only [Matrix.mul_assoc]
      _ = _ := by
        rw [Matrix.mul_nonsing_inv Q hDet, Matrix.nonsing_inv_mul Q hDet, Matrix.one_mul, Matrix.mul_one]
  have hCompress (X : Matrix (Fin n) (Fin n) ℂ) :
      (∑ i, (V i)ᴴ * X * V i) = P⁻¹ * Φ (R * X * R) * P⁻¹ := by
    change _ = P⁻¹ * (∑ i, (S i)ᴴ * (R * X * R) * S i) * P⁻¹
    rw [Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    simp only [V, Matrix.conjTranspose_mul, hPInvH, hRH, Matrix.mul_assoc]
  have hV : (∑ i, (V i)ᴴ * V i) = 1 := by
    have hDet := (Matrix.isUnit_iff_isUnit_det P).mp hP.isUnit
    calc
      _ = ∑ i, (V i)ᴴ * (1 : Matrix (Fin n) (Fin n) ℂ) * V i := by simp
      _ = P⁻¹ * Φ (R * 1 * R) * P⁻¹ := hCompress 1
      _ = P⁻¹ * Φ A * P⁻¹ := by rw [Matrix.mul_one, hRSq]
      _ = (P⁻¹ * P) * (P * P⁻¹) := by rw [← hPSq]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [Matrix.nonsing_inv_mul P hDet, Matrix.mul_nonsing_inv P hDet, Matrix.mul_one]
  have hNorm : (∑ i, (V i)ᴴ * C * V i) = matrixPerspectiveNormalized (Φ B) (Φ A) := by
    have hUndo : R * C * R = B := hCancel hR.isUnit B
    rw [hCompress, hUndo]
    rfl
  have hC : C.PosSemidef := by
    change (R⁻¹ * B * R⁻¹).PosSemidef
    simpa only [hR.inv.isHermitian.eq] using hB.posSemidef.conjTranspose_mul_mul_same R⁻¹
  have hJensen := fractional_power_heterogeneous_jensen
    (A := fun _ : ι => C) (fun _ => hC) ht (V := V) hV
  have hCongruence :
      P * (∑ i, (V i)ᴴ * C ^ t * V i) * P ≤ P * (∑ i, (V i)ᴴ * C * V i) ^ t * P := by
    apply Matrix.le_iff.mpr
    rw [← Matrix.sub_mul, ← Matrix.mul_sub]
    simpa only [hPH] using (Matrix.le_iff.mp hJensen).conjTranspose_mul_mul_same P
  change Φ (R * C ^ t * R) ≤ P * (matrixPerspectiveNormalized (Φ B) (Φ A)) ^ t * P
  calc
    _ = P * (∑ i, (V i)ᴴ * C ^ t * V i) * P := by
      rw [hCompress, hCancel hP.isUnit]
    _ ≤ P * (∑ i, (V i)ᴴ * C * V i) ^ t * P := hCongruence
    _ = _ := by rw [hNorm]

/-- Math Workspace anchor: h-6cd18a9438100cb8

For the actual finite sum of complex matrix compressions with positive definite
Gram sum, both compressed inputs are positive definite. The compressed weighted
geometric mean is below the mean of the compressions, with equality at both endpoints. -/
theorem complex_weighted_geometric_mean_finite_compression
    (S : ι → Matrix (Fin n) (Fin k) ℂ) (hS : (∑ i, (S i)ᴴ * S i).PosDef)
    {A B : Matrix (Fin n) (Fin n) ℂ} (hA : A.PosDef) (hB : B.PosDef) :
    let Φ := finiteMatrixCompression S
    let A' := Φ A
    let B' := Φ B
    A'.PosDef ∧ B'.PosDef ∧
      (∀ t ∈ Icc 0 1, Φ (complexWeightedGeometricMean A B t) ≤ complexWeightedGeometricMean A' B' t) ∧
      Φ (complexWeightedGeometricMean A B 0) = complexWeightedGeometricMean A' B' 0 ∧
      Φ (complexWeightedGeometricMean A B 1) = complexWeightedGeometricMean A' B' 1 := by
  intro Φ A' B'
  have hA' : A'.PosDef := finite_matrix_compression_posDef S hS hA
  have hB' : B'.PosDef := finite_matrix_compression_posDef S hS hB
  obtain ⟨hZero, hOne⟩ := complex_weighted_geometric_mean_endpoints hA hB.posSemidef
  obtain ⟨hZero', hOne'⟩ := complex_weighted_geometric_mean_endpoints hA' hB'.posSemidef
  have hAtZero : Φ (complexWeightedGeometricMean A B 0) = complexWeightedGeometricMean A' B' 0 := by
    rw [hZero, hZero']
  have hAtOne : Φ (complexWeightedGeometricMean A B 1) = complexWeightedGeometricMean A' B' 1 := by
    rw [hOne, hOne']
  refine ⟨hA', hB', ?_, hAtZero, hAtOne⟩
  intro t ht
  rcases eq_or_lt_of_le ht.1 with h0 | h0
  · subst t
    exact hAtZero.le
  rcases eq_or_lt_of_le ht.2 with h1 | h1
  · subst t
    exact hAtOne.le
  exact finite_geometric_mean_compression_interior S hA hB hA' ⟨h0, h1⟩

end

end MathLibrary.LinearAlgebra
