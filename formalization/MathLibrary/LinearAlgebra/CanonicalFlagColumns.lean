import MathLibrary.LinearAlgebra.TriangularFlags
import Mathlib.LinearAlgebra.Matrix.Permutation

namespace MathLibrary.LinearAlgebra

open Module
open scoped Matrix

variable {K : Type*} [Field K] {n : ℕ}

/-- Math Workspace anchor: h-d1e008c958415a40
The normalized pivot conditions on a matrix in the column convention for the permutation. -/
structure CanonicalFlagColumns (σ : Equiv.Perm (Fin n)) (A : Matrix (Fin n) (Fin n) K) : Prop where
  pivot : ∀ b, A (σ b) b = 1
  below_pivot : ∀ a b, σ b < a → A a b = 0
  previous_pivot : ∀ a b, a < b → A (σ a) b = 0

/-- Math Workspace anchor: h-d1e008c958415a40
Two canonical column matrices for the same permutation and flag agree. -/
theorem canonical_flag_columns_unique (σ : Equiv.Perm (Fin n))
    (A A' : (Matrix (Fin n) (Fin n) K)ˣ)
    (hA : CanonicalFlagColumns σ A.val) (hA' : CanonicalFlagColumns σ A'.val)
    (hFlags : ∀ cut : Fin (n + 1),
      (coordinate_prefix K cut).map A'.val.mulVecLin =
        (coordinate_prefix K cut).map A.val.mulVecLin) :
    A' = A := by
  obtain ⟨R, hUpper, hFactor⟩ := (same_coordinate_flags_iff_mul_upper_triangular A A').mp hFlags
  -- Order the pivot rows by their columns.
  let C := A.val.submatrix σ id
  let C' := A'.val.submatrix σ id
  have hC : C.BlockTriangular OrderDual.toDual :=
    fun a b h => hA.previous_pivot a b (OrderDual.toDual_lt_toDual.mp h)
  have hC' : C'.BlockTriangular OrderDual.toDual :=
    fun a b h => hA'.previous_pivot a b (OrderDual.toDual_lt_toDual.mp h)
  have hDet : IsUnit C.det := by
    rw [Matrix.det_of_lowerTriangular C hC]
    simp [C, hA.pivot]
  letI : Invertible C := C.invertibleOfIsUnitDet hDet
  have hProduct : C' = C * R.val := by
    change A'.val.submatrix σ id = C * R.val
    rw [hFactor, Units.val_mul,
      Matrix.submatrix_mul _ _ σ id id Function.bijective_id, Matrix.submatrix_id_id]
  have hLower : R.val.BlockTriangular OrderDual.toDual := by
    rw [← C.nonsing_inv_mul_cancel_left R.val hDet, ← hProduct]
    exact (Matrix.blockTriangular_inv_of_blockTriangular hC).mul hC'
  have hDiag (a : Fin n) : R.val a a = 1 := by
    have h := congrArg (fun M : Matrix (Fin n) (Fin n) K => M a a) hProduct
    change C' a a = ∑ b, C a b * R.val b a at h
    rw [Finset.sum_eq_single a] at h
    · simpa [C, C', hA.pivot, hA'.pivot] using h.symm
    · intro b _ hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · rw [hLower (OrderDual.toDual_lt_toDual.mpr hlt), mul_zero]
      · rw [hC (OrderDual.toDual_lt_toDual.mpr hgt), zero_mul]
    · exact fun hn => (hn (Finset.mem_univ a)).elim
  have hR : R = 1 := by
    apply Units.ext
    change R.val = (1 : Matrix (Fin n) (Fin n) K)
    ext a b
    rcases lt_trichotomy a b with hlt | rfl | hgt
    · rw [hLower (OrderDual.toDual_lt_toDual.mpr hlt), Matrix.one_apply_ne hlt.ne]
    · rw [hDiag, Matrix.one_apply_eq]
    · rw [hUpper (show id b < id a from hgt), Matrix.one_apply_ne hgt.ne.symm]
  rw [hFactor, hR, mul_one]

/-- Math Workspace anchor: h-d1e008c958415a40
Insert the supplied coefficients at exactly the positions allowed by the pivot conditions. -/
def canonical_flag_matrix (σ : Equiv.Perm (Fin n)) (coefficients : Matrix (Fin n) (Fin n) K) :
    Matrix (Fin n) (Fin n) K :=
  Matrix.of fun a b =>
    if a = σ b then 1
    else if a < σ b ∧ (∀ c, c < b → a ≠ σ c) then coefficients a b
    else 0

/-- Math Workspace anchor: h-d1e008c958415a40
Arbitrary allowed coefficients give an invertible canonical column matrix. Its flag has
the same relative intersection dimensions as the column permutation matrix. -/
theorem canonical_flag_matrix_realizes (σ : Equiv.Perm (Fin n))
    (coefficients : Matrix (Fin n) (Fin n) K) :
    ∃ A : (Matrix (Fin n) (Fin n) K)ˣ,
      A.val = canonical_flag_matrix σ coefficients ∧
      CanonicalFlagColumns σ A.val ∧
      (∀ a b, a < σ b → (∀ c, c < b → a ≠ σ c) → A.val a b = coefficients a b) ∧
      ∀ i j : Fin (n + 1),
        finrank K ↥(coordinate_prefix K i ⊓ (coordinate_prefix K j).map A.val.mulVecLin) =
          finrank K ↥(coordinate_prefix K i ⊓ (coordinate_prefix K j).map
            (Equiv.Perm.permMatrix K σ.symm).mulVecLin) := by
  let M := canonical_flag_matrix σ coefficients
  have hM : CanonicalFlagColumns σ M := by
    refine ⟨?_, ?_, ?_⟩
    · intro b
      simp [M, canonical_flag_matrix]
    · intro a b h
      simp [M, canonical_flag_matrix, h.ne.symm, not_lt_of_ge h.le]
    · intro a b h
      have hne : σ a ≠ σ b := fun he => h.ne (σ.injective he)
      have hBlocked : ¬ (σ a < σ b ∧ ∀ c, c < b → σ a ≠ σ c) :=
        fun hAllowed => hAllowed.2 a h rfl
      simp only [M, canonical_flag_matrix, Matrix.of_apply, if_neg hne, if_neg hBlocked]
  let P : (Matrix (Fin n) (Fin n) K)ˣ := Units.map Matrix.permMatrixHom (toUnits σ)
  have hP : P.val = Equiv.Perm.permMatrix K σ.symm := rfl
  have hPInv : (P⁻¹).val = σ.permMatrix K := by
    change (Equiv.Perm.permMatrix K (σ⁻¹⁻¹)) = σ.permMatrix K
    rw [inv_inv]
  let U := M * (P⁻¹).val
  have hEntries (a b : Fin n) : U a b = M a (σ.symm b) := by
    change (M * (P⁻¹).val) a b = _
    rw [hPInv]
    change ((fun c : Fin n => M a c) ᵥ* σ.permMatrix K) b = _
    rw [Matrix.vecMul_permMatrix]
    rfl
  have hUpper : U.BlockTriangular id := by
    intro a b h
    rw [hEntries]
    apply hM.below_pivot
    simpa only [Equiv.apply_symm_apply] using h
  have hDiag (a : Fin n) : U a a = 1 := by
    rw [hEntries]
    simpa only [Equiv.apply_symm_apply] using hM.pivot (σ.symm a)
  have hDet : IsUnit U.det := by
    rw [Matrix.det_of_upperTriangular hUpper]
    simp [hDiag]
  let L := Matrix.nonsingInvUnit U hDet
  let A := L * P
  have hA : A.val = M := by
    change (M * (P⁻¹).val) * P.val = M
    rw [mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one]
  refine ⟨A, hA, ?_, ?_, ?_⟩
  · rw [hA]
    exact hM
  · intro a b hab hav
    rw [hA]
    have hAllowed : a < σ b ∧ ∀ c, c < b → a ≠ σ c := ⟨hab, hav⟩
    simp only [M, canonical_flag_matrix, Matrix.of_apply, if_neg hab.ne, if_pos hAllowed]
  · intro i j
    change finrank K ↥(coordinate_prefix K i ⊓ (coordinate_prefix K j).map (L * P).val.mulVecLin) = _
    rw [← hP]
    exact (coordinate_flag_intersections_mul_left L P hUpper i j).2


end MathLibrary.LinearAlgebra
