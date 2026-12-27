import MathLibrary.LinearAlgebra.FractionalPowerConcavity
import MathLibrary.LinearAlgebra.LogarithmOperatorConcavity
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Pi
import Mathlib.Data.Matrix.Block

/-!
# Jensen inequalities for finite heterogeneous matrix families

The block diagonal is a star algebra homomorphism, so the continuous
functional calculus acts blockwise. The stacked compression then expresses
the matrix Jensen inequalities as finite sums over the original blocks.
-/

set_option autoImplicit false

namespace MathLibrary.LinearAlgebra

noncomputable section

open Matrix Set
open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator

local instance jensenRealNormedSpace (m n : ℕ) :
    NormedSpace ℝ (Matrix (Fin m) (Fin n) ℂ) :=
  NormedSpace.restrictScalars ℝ ℂ (Matrix (Fin m) (Fin n) ℂ)

local instance jensenCStarAlgebra (n : ℕ) :
    CStarAlgebra (Matrix (Fin n) (Fin n) ℂ) where

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ι → ℕ} {k N : ℕ}

-- Compose the dependent block algebra homomorphism with a coordinate reindexing.
private def dependentBlockHom (e : Fin N ≃ Σ i, Fin (d i)) :
    (∀ i, Matrix (Fin (d i)) (Fin (d i)) ℂ) →⋆ₐ[ℝ] Matrix (Fin N) (Fin N) ℂ := by
  let diagonalHom : (∀ i, Matrix (Fin (d i)) (Fin (d i)) ℂ) →ₐ[ℝ]
      Matrix (Σ i, Fin (d i)) (Σ i, Fin (d i)) ℂ :=
    { Matrix.blockDiagonal'RingHom (fun i => Fin (d i)) ℂ with
      commutes' := fun r => by
        change Matrix.blockDiagonal' (algebraMap ℝ _ r) = algebraMap ℝ _ r
        calc
          _ = Matrix.blockDiagonal' (r • (1 : ∀ i, Matrix (Fin (d i)) (Fin (d i)) ℂ)) :=
            congrArg Matrix.blockDiagonal' (Algebra.algebraMap_eq_smul_one r)
          _ = r • Matrix.blockDiagonal' (1 : ∀ i, Matrix (Fin (d i)) (Fin (d i)) ℂ) :=
            Matrix.blockDiagonal'_smul r _
          _ = _ := by rw [Matrix.blockDiagonal'_one, Algebra.algebraMap_eq_smul_one] }
  exact
    { (Matrix.reindexAlgEquiv ℝ ℂ e.symm).toAlgHom.comp diagonalHom with
      map_star' := fun A => by
        change (Matrix.blockDiagonal' (fun i => star (A i))).submatrix e e =
          star ((Matrix.blockDiagonal' A).submatrix e e)
        rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_submatrix,
          Matrix.blockDiagonal'_conjTranspose]
        rfl }

private theorem dependentBlockHom_apply (e : Fin N ≃ Σ i, Fin (d i))
    (A : ∀ i, Matrix (Fin (d i)) (Fin (d i)) ℂ) :
    dependentBlockHom e A = (Matrix.blockDiagonal' A).submatrix e e := rfl

private theorem dependentBlockHom_cfc (e : Fin N ≃ Σ i, Fin (d i))
    (f : ℝ → ℝ) {A : ∀ i, Matrix (Fin (d i)) (Fin (d i)) ℂ}
    (hA : ∀ i, (A i).IsHermitian) :
    cfc f (dependentBlockHom e A) = dependentBlockHom e (fun i => cfc f (A i)) := by
  let φ := dependentBlockHom e
  letI : ContinuousFunctionalCalculus ℂ (∀ i, Matrix (Fin (d i)) (Fin (d i)) ℂ) IsStarNormal :=
    IsStarNormal.instContinuousFunctionalCalculus
  letI : ContinuousFunctionalCalculus ℝ (∀ i, Matrix (Fin (d i)) (Fin (d i)) ℂ) IsSelfAdjoint :=
    IsSelfAdjoint.instContinuousFunctionalCalculus
  have hHerm : IsSelfAdjoint A := funext fun i => (hA i).isSelfAdjoint.star_eq
  have hFinite (i : ι) : (spectrum ℝ (A i)).Finite := by
    rw [(hA i).spectrum_real_eq_range_eigenvalues]
    exact Set.finite_range _
  have hf : ContinuousOn f (⋃ i, spectrum ℝ (A i)) :=
    (Set.finite_iUnion hFinite).continuousOn f
  have hCont : Continuous φ := by
    apply continuous_pi fun r => continuous_pi fun c => ?_
    change Continuous (fun B : ∀ i, Matrix (Fin (d i)) (Fin (d i)) ℂ =>
      Matrix.blockDiagonal' B (e r) (e c))
    by_cases h : (e r).1 = (e c).1
    · simp only [Matrix.blockDiagonal'_apply, h, dif_pos]
      exact (continuous_apply _).comp ((continuous_apply _).comp (continuous_apply _))
    · simp only [Matrix.blockDiagonal'_apply, h]
      exact continuous_const
  have hMap := φ.map_cfc f A (by rwa [Pi.spectrum_eq]) hCont hHerm (hHerm.map φ)
  change cfc f (φ A) = φ (fun i => cfc f (A i))
  rw [← hMap, cfc_map_pi (S := ℝ) f A hf hHerm (fun i => (hA i).isSelfAdjoint)]

private theorem dependentBlockHom_posSemidef (e : Fin N ≃ Σ i, Fin (d i))
    {A : ∀ i, Matrix (Fin (d i)) (Fin (d i)) ℂ} (hA : ∀ i, (A i).PosSemidef) :
    (dependentBlockHom e A).PosSemidef := by
  classical
  choose B hB using fun i => CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (hA i).nonneg
  have hEq : A = star B * B := funext hB
  rw [hEq, map_mul, map_star, Matrix.star_eq_conjTranspose]
  exact Matrix.posSemidef_conjTranspose_mul_self _

omit [Fintype ι] [DecidableEq ι] in
private def compressionRows (V : ∀ i, Matrix (Fin (d i)) (Fin k) ℂ) :
    Matrix (Σ i, Fin (d i)) (Fin k) ℂ := fun a b => V a.1 a.2 b

private theorem rawBlock_mul_compressionRows (A : ∀ i, Matrix (Fin (d i)) (Fin (d i)) ℂ)
    (V : ∀ i, Matrix (Fin (d i)) (Fin k) ℂ) :
    Matrix.blockDiagonal' A * compressionRows V = compressionRows (fun i => A i * V i) := by
  ext ⟨i, r⟩ s
  change (∑ q : Σ i, Fin (d i), Matrix.blockDiagonal' A ⟨i, r⟩ q * V q.1 q.2 s) =
    (A i * V i) r s
  rw [Fintype.sum_sigma, Fintype.sum_eq_single i]
  · simp only [Matrix.blockDiagonal'_apply_eq, Matrix.mul_apply]
  · intro j hj
    exact Finset.sum_eq_zero fun u _ => by
      rw [Matrix.blockDiagonal'_apply_ne _ _ _ hj.symm, zero_mul]

omit [DecidableEq ι] in
private theorem compressionRows_cross (V W : ∀ i, Matrix (Fin (d i)) (Fin k) ℂ) :
    (compressionRows V)ᴴ * compressionRows W = ∑ i, (V i)ᴴ * W i := by
  ext r s
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_sigma,
    compressionRows]

private theorem dependentBlock_compression (e : Fin N ≃ Σ i, Fin (d i))
    (A : ∀ i, Matrix (Fin (d i)) (Fin (d i)) ℂ)
    (V : ∀ i, Matrix (Fin (d i)) (Fin k) ℂ) :
    ((compressionRows V).submatrix e id)ᴴ * dependentBlockHom e A *
      (compressionRows V).submatrix e id = ∑ i, (V i)ᴴ * A i * V i := by
  rw [dependentBlockHom_apply, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv,
    Matrix.submatrix_mul_equiv, Matrix.submatrix_id_id, Matrix.mul_assoc, rawBlock_mul_compressionRows,
    compressionRows_cross]
  simp only [Matrix.mul_assoc]

private theorem compressionRows_isometry (e : Fin N ≃ Σ i, Fin (d i))
    {V : ∀ i, Matrix (Fin (d i)) (Fin k) ℂ} (hV : (∑ i, (V i)ᴴ * V i) = 1) :
    ((compressionRows V).submatrix e id)ᴴ * (compressionRows V).submatrix e id = 1 := by
  simpa only [map_one, Matrix.mul_one, Pi.one_apply, hV] using
    dependentBlock_compression e (1 : ∀ i, Matrix (Fin (d i)) (Fin (d i)) ℂ) V

/-- Fractional powers satisfy Jensen’s inequality for a finite family of positive semidefinite blocks.
Math Workspace anchor: h-895e5bc7dbf6110f -/
theorem fractional_power_heterogeneous_jensen
    {A : ∀ i, Matrix (Fin (d i)) (Fin (d i)) ℂ} (hA : ∀ i, (A i).PosSemidef)
    {p : ℝ} (hp : p ∈ Ioo 0 1) {V : ∀ i, Matrix (Fin (d i)) (Fin k) ℂ}
    (hV : (∑ i, (V i)ᴴ * V i) = 1) :
    (∑ i, (V i)ᴴ * (A i) ^ p * V i) ≤ (∑ i, (V i)ᴴ * A i * V i) ^ p := by
  let e := (Fintype.equivFin (Σ i, Fin (d i))).symm
  let D := dependentBlockHom e A
  have hD : D.PosSemidef := dependentBlockHom_posSemidef e hA
  have hPow : D ^ p = dependentBlockHom e (fun i => (A i) ^ p) := by
    rw [CFC.rpow_eq_cfc_real hD.nonneg]
    change cfc (fun x : ℝ => x ^ p) (dependentBlockHom e A) = _
    rw [dependentBlockHom_cfc e _ (fun i => (hA i).isHermitian)]
    apply congrArg (dependentBlockHom e)
    funext i
    exact (CFC.rpow_eq_cfc_real (hA i).nonneg).symm
  have h := matrix_rpow_compression hD hp (compressionRows_isometry e hV)
  change ((compressionRows V).submatrix e id)ᴴ * D ^ p * (compressionRows V).submatrix e id ≤
    (((compressionRows V).submatrix e id)ᴴ * dependentBlockHom e A *
      (compressionRows V).submatrix e id) ^ p at h
  rw [hPow, dependentBlock_compression, dependentBlock_compression] at h
  exact h

/-- The weighted compression of positive definite blocks is positive definite and satisfies logarithmic Jensen.
Math Workspace anchor: h-04293fdcf396a13f -/
theorem logarithm_heterogeneous_jensen
    {A : ∀ i, Matrix (Fin (d i)) (Fin (d i)) ℂ} (hA : ∀ i, (A i).PosDef)
    {V : ∀ i, Matrix (Fin (d i)) (Fin k) ℂ} (hV : (∑ i, (V i)ᴴ * V i) = 1) :
    (∑ i, (V i)ᴴ * A i * V i).PosDef ∧
      (∑ i, (V i)ᴴ * CFC.log (A i) * V i) ≤ CFC.log (∑ i, (V i)ᴴ * A i * V i) := by
  let e := (Fintype.equivFin (Σ i, Fin (d i))).symm
  let D := dependentBlockHom e A
  let W := (compressionRows V).submatrix e id
  have hW : Wᴴ * W = 1 := compressionRows_isometry e hV
  have hD₀ : D.PosSemidef := dependentBlockHom_posSemidef e (fun i => (hA i).posSemidef)
  have hUnit : IsUnit A := Pi.isUnit_iff.mpr (fun i => (hA i).isUnit)
  have hD : D.PosDef := hD₀.posDef_iff_isUnit.mpr (hUnit.map (dependentBlockHom e).toMonoidHom)
  have hWinj : Function.Injective W.mulVec := by
    intro x y hxy
    have h := congrArg (Wᴴ).mulVec hxy
    simpa only [Matrix.mulVec_mulVec, hW, Matrix.one_mulVec] using h
  have hCompress : Wᴴ * D * W = ∑ i, (V i)ᴴ * A i * V i := dependentBlock_compression e A V
  have hPos : (∑ i, (V i)ᴴ * A i * V i).PosDef :=
    hCompress ▸ hD.conjTranspose_mul_mul_same hWinj
  have hLog : CFC.log D = dependentBlockHom e (fun i => CFC.log (A i)) :=
    dependentBlockHom_cfc e Real.log (fun i => (hA i).isHermitian)
  have h := matrix_log_compression hD hW
  rw [hLog, hCompress] at h
  change ((compressionRows V).submatrix e id)ᴴ * dependentBlockHom e (fun i => CFC.log (A i)) *
      (compressionRows V).submatrix e id ≤ _ at h
  rw [dependentBlock_compression] at h
  exact ⟨hPos, h⟩

end

end MathLibrary.LinearAlgebra
