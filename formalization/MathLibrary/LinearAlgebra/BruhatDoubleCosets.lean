import MathLibrary.LinearAlgebra.CompleteFlagPosition
import MathLibrary.LinearAlgebra.CoordinateFlagRanks
import MathLibrary.LinearAlgebra.PermutationFlagProfile
import MathLibrary.LinearAlgebra.TriangularFlags
import Mathlib.LinearAlgebra.Basis.Flag
import Mathlib.LinearAlgebra.GeneralLinearGroup.Basic
import Mathlib.LinearAlgebra.Matrix.Permutation

set_option autoImplicit false

namespace MathLibrary.LinearAlgebra

open Module
open Matrix

variable {K : Type*} [Field K] {n : ℕ}

private theorem stdFlag_eq_prefix (cut : Fin (n + 1)) :
    (Pi.basisFun K (Fin n)).flag cut = coordinate_prefix K cut := by
  ext x
  rw [Basis.flag, Basis.mem_span_image, mem_coordinate_prefix_iff]
  change (∀ ⦃i : Fin n⦄, i ∈ ((Pi.basisFun K (Fin n)).repr x).support →
    i.val < cut.val) ↔ _
  simp only [Finsupp.mem_support_iff, Pi.basisFun_repr]
  exact ⟨fun h i hi => by
    by_contra hn
    exact Nat.not_lt_of_ge hi (h hn), fun h i hn =>
      Nat.lt_of_not_ge fun hi => hn (h i hi)⟩

private noncomputable def unitBasis (A : (Matrix (Fin n) (Fin n) K)ˣ) :
    Basis (Fin n) K (Fin n → K) :=
  (Pi.basisFun K (Fin n)).map
    (LinearMap.GeneralLinearGroup.toLinearEquiv
      (Units.map (Matrix.toLinAlgEquiv' (R := K) (n := Fin n)).toMonoidHom A))

private theorem unitBasis_flag (A : (Matrix (Fin n) (Fin n) K)ˣ) (cut : Fin (n + 1)) :
    (unitBasis A).flag cut = (coordinate_prefix K cut).map A.val.mulVecLin := by
  rw [← stdFlag_eq_prefix]
  simp only [Basis.flag, Submodule.map_span, Set.image_image, unitBasis, Basis.map_apply,
    LinearMap.GeneralLinearGroup.coe_toLinearEquiv]
  rfl

private def flagOrder (b : Basis (Fin n) K (Fin n → K)) :
    Fin (n + 1) →o Submodule K (Fin n → K) :=
  ⟨b.flag, b.flag_mono⟩

private theorem unitBasis_finrank_flag
    (A : (Matrix (Fin n) (Fin n) K)ˣ) (cut : Fin (n + 1)) :
    finrank K ((unitBasis A).flag cut) = cut.val := by
  rw [unitBasis_flag]
  have hA : Function.Injective A.val.mulVecLin := Matrix.mulVec_injective_of_isUnit A.isUnit
  rw [← (Submodule.equivMapOfInjective _ hA (coordinate_prefix K cut)).finrank_eq]
  exact finrank_coordinate_prefix cut

private def permUnit (σ : Equiv.Perm (Fin n)) : (Matrix (Fin n) (Fin n) K)ˣ :=
  Units.map (Matrix.permMatrixHom (R := K)) (toUnits σ)

private theorem permUnit_mulVec (σ : Equiv.Perm (Fin n)) (x : Fin n → K) :
    (permUnit (K := K) σ).val.mulVecLin x = x ∘ σ.symm := by
  exact Matrix.permMatrix_mulVec (R := K) σ.symm

private theorem permUnit_oneCoordinate (σ : Equiv.Perm (Fin n)) (j : Fin n) :
    (permUnit (K := K) σ).val.mulVecLin (Pi.single j (1 : K)) = Pi.single (σ j) 1 := by
  rw [permUnit_mulVec]
  ext i
  simp [Pi.single_apply, Equiv.symm_apply_eq]

private theorem permUnit_inv (σ : Equiv.Perm (Fin n)) :
    (permUnit (K := K) σ)⁻¹ = permUnit σ.symm := by
  change (Units.map _ (toUnits σ))⁻¹ = Units.map _ (toUnits σ⁻¹)
  rw [map_inv, map_inv]

private noncomputable def basisUnit (B : Basis (Fin n) K (Fin n → K)) :
    (Matrix (Fin n) (Fin n) K)ˣ :=
  Units.map LinearMap.toMatrixAlgEquiv'.toMonoidHom
    (LinearMap.GeneralLinearGroup.ofLinearEquiv B.equivFun.symm)

private theorem basisUnit_mulVec (B : Basis (Fin n) K (Fin n → K)) (x : Fin n → K) :
    (basisUnit B).val.mulVecLin x = B.equivFun.symm x := by
  change Matrix.toLinAlgEquiv' (LinearMap.toMatrixAlgEquiv' _) x = _
  rw [Matrix.toLinAlgEquiv'_toMatrixAlgEquiv']
  rfl

private theorem unitBasis_basisUnit (B : Basis (Fin n) K (Fin n → K)) :
    unitBasis (basisUnit B) = B := by
  ext j : 1
  simp only [unitBasis, Basis.map_apply, LinearMap.GeneralLinearGroup.coe_toLinearEquiv,
    Pi.basisFun_apply]
  change (basisUnit B).val.mulVecLin (Pi.single j 1) = B j
  rw [basisUnit_mulVec, Basis.equivFun_symm_single]

private theorem exists_adapted_matrix (A : (Matrix (Fin n) (Fin n) K)ˣ) :
    ∃ (π : Equiv.Perm (Fin n)) (X : (Matrix (Fin n) (Fin n) K)ˣ),
      (∀ j, (unitBasis X).flag j = (unitBasis A).flag j) ∧
      (∀ j, (unitBasis X) j ∈ coordinate_prefix K (π.symm j).succ) ∧
      (∀ i j, finrank K ↥((Pi.basisFun K (Fin n)).flag i ⊓ (unitBasis A).flag j) =
        Bifiltration.permutation_prefix_card π i j) := by
  classical
  let F := flagOrder (Pi.basisFun K (Fin n))
  let G := flagOrder (unitBasis A)
  have hF₀ : F 0 = ⊥ := Basis.flag_zero _
  have hG₀ : G 0 = ⊥ := Basis.flag_zero _
  have hF₁ : F (Fin.last n) = ⊤ := Basis.flag_last _
  have hG₁ : G (Fin.last n) = ⊤ := Basis.flag_last _
  have hDimF (i : Fin (n + 1)) : finrank K (F i) = i.val := by
    change finrank K ((Pi.basisFun K (Fin n)).flag i) = _
    rw [stdFlag_eq_prefix, finrank_coordinate_prefix]
  obtain ⟨π, ⟨hCounts, hCells⟩, _⟩ :=
    Bifiltration.exists_unique_complete_flag_position F G hF₀ hG₀ hF₁ hG₁ hDimF
      (unitBasis_finrank_flag A)
  obtain ⟨E, hE, _, _, hBases⟩ :=
    Bifiltration.exists_common_adapted_basis F G hF₀ hG₀ hF₁ hG₁
  obtain ⟨C, hC, _, hGSpan⟩ := hBases (fun p => Module.finBasis K (E p))
  have hCellDim (p : Fin n × Fin n) : finrank K (E p) = if π p.1 = p.2 then 1 else 0 := by
    have h := (hE p).2.2.2
    rw [hCells] at h
    by_cases hπ : π p.1 = p.2
    · rw [if_pos hπ] at h ⊢
      exact_mod_cast h
    · rw [if_neg hπ] at h ⊢
      exact_mod_cast h
  let I := (p : Fin n × Fin n) × Fin (finrank K (E p))
  let col (x : I) := x.1.2
  have hCellOf (x : I) : π x.1.1 = x.1.2 := by
    by_contra h
    have hlt := x.2.isLt
    have hzero : finrank K (E x.1) = 0 := (hCellDim x.1).trans (if_neg h)
    omega
  have hColBij : Function.Bijective col := by
    constructor
    · rintro ⟨p, i⟩ ⟨q, j⟩ h
      change p.2 = q.2 at h
      have hpq : p = q := Prod.ext
        (π.injective ((hCellOf ⟨p, i⟩).trans (h.trans (hCellOf ⟨q, j⟩).symm))) h
      subst q
      have hone : finrank K (E p) = 1 := by rw [hCellDim, if_pos (hCellOf ⟨p, i⟩)]
      have hi := i.isLt
      have hj := j.isLt
      have hij : i = j := Fin.ext (by omega)
      subst j
      rfl
    · intro j
      refine ⟨⟨(π.symm j, j), ⟨0, ?_⟩⟩, rfl⟩
      rw [hCellDim, if_pos (π.apply_symm_apply j)]
      exact Nat.zero_lt_one
  let e := Equiv.ofBijective col hColBij
  let B := C.reindex e
  refine ⟨π, basisUnit B, ?_, ?_, hCounts⟩
  · intro j
    rw [unitBasis_basisUnit]
    change B.flag j = G j
    rw [Basis.flag, ← hGSpan]
    congr 1
    ext x
    constructor
    · rintro ⟨i, hi, rfl⟩
      refine ⟨e.symm i, ?_, by simp [B]⟩
      change (e (e.symm i)).val < j.val
      simpa only [Equiv.apply_symm_apply] using hi
    · rintro ⟨i, hi, rfl⟩
      exact ⟨e i, hi, by simp [B]⟩
  · intro j
    rw [unitBasis_basisUnit, show B j = C (e.symm j) by simp [B]]
    let x := e.symm j
    change C x ∈ _
    have hcol : x.1.2 = j := e.apply_symm_apply j
    have hrow : x.1.1 = π.symm j := by
      apply π.injective
      exact (hCellOf x).trans (hcol.trans (π.apply_symm_apply j).symm)
    have hx : C x ∈ E x.1 := by
      rw [hC x.1 x.2]
      exact (Module.finBasis K (E x.1) x.2).property
    have hy := (le_inf_iff.mp (hE x.1).1).1 hx
    change C x ∈ (Pi.basisFun K (Fin n)).flag x.1.1.succ at hy
    rw [stdFlag_eq_prefix, hrow] at hy
    exact hy

private theorem unitBasis_apply (A : (Matrix (Fin n) (Fin n) K)ˣ) (j : Fin n) :
    A.val.mulVecLin (Pi.single j 1) = (unitBasis A) j := by
  simp only [unitBasis, Basis.map_apply, LinearMap.GeneralLinearGroup.coe_toLinearEquiv,
    Pi.basisFun_apply]
  rfl

private theorem exists_bruhat_factors (A : (Matrix (Fin n) (Fin n) K)ˣ) :
    ∃ (σ : Equiv.Perm (Fin n)) (L R : (Matrix (Fin n) (Fin n) K)ˣ),
      L.val.BlockTriangular id ∧ R.val.BlockTriangular id ∧ A = L * permUnit σ * R ∧
      ∀ i j, finrank K ↥(coordinate_prefix K i ⊓ (coordinate_prefix K j).map A.val.mulVecLin) =
        Bifiltration.permutation_prefix_card σ.symm i j := by
  obtain ⟨π, X, hFlag, hSmall, hCount⟩ := exists_adapted_matrix A
  obtain ⟨R, hR, hA⟩ := (same_coordinate_flags_iff_mul_upper_triangular X A).1
    (fun j => by simpa only [unitBasis_flag] using (hFlag j).symm)
  let L := X * (permUnit π.symm)⁻¹
  have hL : L.val.BlockTriangular id := by
    intro r c hlt
    have hv : L.val.mulVecLin (Pi.single c 1) = (unitBasis X) (π c) := by
      dsimp only [L]
      rw [Units.val_mul, Matrix.mulVecLin_mul, LinearMap.comp_apply,
        permUnit_inv, Equiv.symm_symm, permUnit_oneCoordinate, unitBasis_apply]
    have hmem : (unitBasis X) (π c) ∈ coordinate_prefix K c.succ := by
      simpa using hSmall (π c)
    rw [← hv] at hmem
    have hzero := (mem_coordinate_prefix_iff _ _).1 hmem r (Nat.succ_le_of_lt hlt)
    simpa [Matrix.mulVecLin_apply, Matrix.mulVec_single_one] using hzero
  refine ⟨π.symm, L, R, hL, hR, ?_, ?_⟩
  · simpa [L, mul_assoc] using hA
  · intro i j
    rw [← stdFlag_eq_prefix, ← unitBasis_flag, Equiv.symm_symm]
    exact hCount i j

private theorem bruhat_factor_preserves_intersection_table
    (A L R : (Matrix (Fin n) (Fin n) K)ˣ) (σ : Equiv.Perm (Fin n))
    (hL : L.val.BlockTriangular id) (hR : R.val.BlockTriangular id)
    (hA : A = L * permUnit σ * R) (i j : Fin (n + 1)) :
    finrank K ↥(coordinate_prefix K i ⊓ (coordinate_prefix K j).map A.val.mulVecLin) =
      finrank K ↥(coordinate_prefix K i ⊓
        (coordinate_prefix K j).map (permUnit (K := K) σ).val.mulVecLin) := by
  have hFlags := (same_coordinate_flags_iff_mul_upper_triangular (L * permUnit σ) A).2 ⟨R, hR, hA⟩
  rw [hFlags j]
  exact (coordinate_flag_intersections_mul_left L (permUnit σ) hL i j).2

/-- Math Workspace anchor: h-7e5c07cca9406e81
The permutation in a triangular double-coset factorization determines every
intersection dimension of the two complete flags. -/
theorem bruhat_permutation_intersection_dimensions
    (A L R : (Matrix (Fin n) (Fin n) K)ˣ) (σ : Equiv.Perm (Fin n))
    (hL : L.val.BlockTriangular id) (hR : R.val.BlockTriangular id)
    (hA : A.val = L.val * Equiv.Perm.permMatrix K σ.symm * R.val) (i j : Fin (n + 1)) :
    finrank K ↥(coordinate_prefix K i ⊓ (coordinate_prefix K j).map A.val.mulVecLin) =
      Bifiltration.permutation_prefix_card σ.symm i j := by
  have hFact : A = L * permUnit σ * R := Units.ext hA
  exact (bruhat_factor_preserves_intersection_table A L R σ hL hR hFact i j).trans
    (finrank_coordinate_prefix_inter_permMatrix σ i j)

/-- Math Workspace anchor: h-7e5c07cca9406e81
Every invertible matrix belongs to exactly one upper triangular double coset
indexed by a permutation matrix. -/
theorem bruhat_double_coset_decomposition (A : (Matrix (Fin n) (Fin n) K)ˣ) :
    ∃! σ : Equiv.Perm (Fin n),
      ∃ L R : (Matrix (Fin n) (Fin n) K)ˣ,
        L.val.BlockTriangular id ∧ R.val.BlockTriangular id ∧
          A.val = L.val * Equiv.Perm.permMatrix K σ.symm * R.val := by
  obtain ⟨σ, L, R, hL, hR, hA, hCounts⟩ := exists_bruhat_factors A
  refine ⟨σ, ⟨L, R, hL, hR, congrArg Units.val hA⟩, ?_⟩
  rintro τ ⟨L', R', hL', hR', hA'⟩
  have hTable (i j : Fin (n + 1)) :
      Bifiltration.permutation_prefix_card τ.symm i j =
        Bifiltration.permutation_prefix_card σ.symm i j :=
    (bruhat_permutation_intersection_dimensions A L' R' τ hL' hR' hA' i j).symm.trans (hCounts i j)
  simpa only [Equiv.symm_symm] using congrArg Equiv.symm (Bifiltration.perm_eq_of_prefix_cards hTable)

end MathLibrary.LinearAlgebra
