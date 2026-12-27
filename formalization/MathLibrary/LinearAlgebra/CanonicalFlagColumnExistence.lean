import MathLibrary.LinearAlgebra.BruhatDoubleCosets
import MathLibrary.LinearAlgebra.CanonicalFlagColumns
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

set_option autoImplicit false

namespace MathLibrary.LinearAlgebra

open Matrix Module

variable {K : Type*} [Field K] {n : ℕ}

private theorem triangular_unit_iff_diagonal_ne_zero (L : Matrix (Fin n) (Fin n) K)
    (hL : L.BlockTriangular id) : IsUnit L ↔ ∀ i, L i i ≠ 0 := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, Matrix.det_of_upperTriangular hL,
    Finset.prod_ne_zero_iff]
  simp

-- Extend the indicated principal system by the identity on the remaining coordinates.
private theorem solve_on_principal_rows (L : Matrix (Fin n) (Fin n) K)
    (hL : L.BlockTriangular id) (hDiag : ∀ i, L i i ≠ 0)
    (rows : Fin n → Prop) [DecidablePred rows] (b : Fin n → K) :
    ∃ x : Fin n → K, (∀ r, ¬ rows r → x r = 0) ∧
      (∀ r, rows r → (L *ᵥ x) r = b r) := by
  let C : Matrix (Fin n) (Fin n) K :=
    fun r s => if rows r ∧ rows s then L r s else (1 : Matrix (Fin n) (Fin n) K) r s
  have hTri : C.BlockTriangular id := by
    intro r s h
    have hne : r ≠ s := ne_of_gt (show s < r from h)
    simp [C, hL h, Matrix.one_apply, hne]
  have hC : IsUnit C := (triangular_unit_iff_diagonal_ne_zero C hTri).2 fun r => by
    by_cases h : rows r <;> simp [C, h, hDiag r]
  obtain ⟨x, hx⟩ := Matrix.mulVec_surjective_iff_isUnit.2 hC (fun r => if rows r then b r else 0)
  have hx0 (r : Fin n) (hr : ¬ rows r) : x r = 0 := by
    have he := congrFun hx r
    change (∑ s, C r s * x s) = _ at he
    simpa [C, hr, Matrix.one_apply] using he
  refine ⟨x, hx0, fun r hr => ?_⟩
  have he := congrFun hx r
  simp only [if_pos hr] at he
  change (∑ s, L r s * x s) = _
  calc
    _ = ∑ s, C r s * x s := by
      refine Finset.sum_congr rfl fun s _ => ?_
      by_cases hs : rows s
      · simp [C, hr, hs]
      · simp [hx0 s hs]
    _ = _ := he

private theorem normalize_bruhat_columns
    (σ : Equiv.Perm (Fin n)) (L : (Matrix (Fin n) (Fin n) K)ˣ)
    (hL : L.val.BlockTriangular id) :
    ∃ U : (Matrix (Fin n) (Fin n) K)ˣ, U.val.BlockTriangular id ∧
      CanonicalFlagColumns σ (L.val * Equiv.Perm.permMatrix K σ.symm * U.val) := by
  classical
  let rows (j r : Fin n) : Prop := r < σ j ∧ σ.symm r < j
  have hDiag := (triangular_unit_iff_diagonal_ne_zero L.val hL).1 L.isUnit
  choose x hx0 hxElim using fun j => solve_on_principal_rows L.val hL hDiag
    (rows j) (fun r => L.val r (σ j))
  let W : Matrix (Fin n) (Fin n) K :=
    fun r j => ((if r = σ j then 1 else 0) - x j r) / L.val (σ j) (σ j)
  let T : Matrix (Fin n) (Fin n) K := fun i j => W (σ i) j
  have hTri : T.BlockTriangular id := by
    intro i j h
    have hrow : ¬ rows j (σ i) := fun ht => (not_lt_of_ge h.le) (by simpa using ht.2)
    have hne : i ≠ j := ne_of_gt (show j < i from h)
    simp [T, W, hne, hx0 j (σ i) hrow]
  have hT : IsUnit T := (triangular_unit_iff_diagonal_ne_zero T hTri).2 fun j => by
    have hrow : ¬ rows j (σ j) := fun ht => lt_irrefl _ ht.1
    simp [T, W, hx0 j (σ j) hrow, hDiag]
  refine ⟨hT.unit, ?_, ?_⟩
  · simpa only [hT.unit_spec] using hTri
  simp only [hT.unit_spec]
  have hW : Equiv.Perm.permMatrix K σ.symm * T = W := by
    ext r j
    change ((Equiv.Perm.permMatrix K σ.symm) *ᵥ (fun i => T i j)) r = W r j
    rw [Matrix.permMatrix_mulVec, Function.comp_apply]
    simp [T]
  have hEntry (r j : Fin n) :
      (L.val * Equiv.Perm.permMatrix K σ.symm * T) r j =
        (L.val r (σ j) - (L.val *ᵥ x j) r) / L.val (σ j) (σ j) := by
    rw [mul_assoc, hW, Matrix.mul_apply]
    simp only [W, Matrix.mulVec, dotProduct, ← mul_div_assoc, mul_sub, ← Finset.sum_div,
      Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      if_true]
  have hVanishing (r j : Fin n) (hr : σ j ≤ r) : (L.val *ᵥ x j) r = 0 := by
    change (∑ s, L.val r s * x j s) = 0
    refine Finset.sum_eq_zero fun s _ => ?_
    by_cases hs : rows j s
    · rw [hL (show s < r from lt_of_lt_of_le hs.1 hr), zero_mul]
    · rw [hx0 j s hs, mul_zero]
  refine ⟨fun j => ?_, fun r j h => ?_, fun i j h => ?_⟩
  · rw [hEntry, hVanishing _ _ le_rfl, sub_zero, div_self (hDiag _)]
  · rw [hEntry, hVanishing _ _ h.le, hL (show σ j < r from h), sub_zero, zero_div]
  · rcases lt_trichotomy (σ i) (σ j) with hp | hp | hp
    · have hrows : rows j (σ i) := ⟨hp, by simpa using h⟩
      rw [hEntry, hxElim j _ hrows, sub_self, zero_div]
    · exact ((ne_of_lt h) (σ.injective hp)).elim
    · rw [hEntry, hVanishing _ _ hp.le, hL (show σ j < σ i from hp), sub_zero, zero_div]

/-- Math Workspace anchor: h-e15cab12f823c6a8
A complete flag in a given relative position has a unique normalized column matrix. -/
theorem canonical_flag_columns_exists_unique
    (σ : Equiv.Perm (Fin n)) (A : (Matrix (Fin n) (Fin n) K)ˣ)
    (hTable : ∀ i j : Fin (n + 1),
      finrank K ↥(coordinate_prefix K i ⊓ (coordinate_prefix K j).map A.val.mulVecLin) =
        Bifiltration.permutation_prefix_card σ.symm i j) :
    ∃! B : (Matrix (Fin n) (Fin n) K)ˣ, CanonicalFlagColumns σ B.val ∧
      ∀ cut : Fin (n + 1),
        (coordinate_prefix K cut).map B.val.mulVecLin =
          (coordinate_prefix K cut).map A.val.mulVecLin := by
  obtain ⟨τ, ⟨L, R, hL, hR, hA⟩, _⟩ := bruhat_double_coset_decomposition A
  have hCompare (i j : Fin (n + 1)) :
      Bifiltration.permutation_prefix_card τ.symm i j =
        Bifiltration.permutation_prefix_card σ.symm i j :=
    (bruhat_permutation_intersection_dimensions A L R τ hL hR hA i j).symm.trans (hTable i j)
  have hTS : τ = σ := by
    simpa only [Equiv.symm_symm] using
      congrArg Equiv.symm (Bifiltration.perm_eq_of_prefix_cards hCompare)
  subst τ
  obtain ⟨U, hU, hCol⟩ := normalize_bruhat_columns σ L hL
  let P : (Matrix (Fin n) (Fin n) K)ˣ :=
    Units.map (Matrix.permMatrixHom (R := K)) (toUnits σ)
  have hFact : A = L * P * R := Units.ext hA
  let B := L * P * U
  have hB := (same_coordinate_flags_iff_mul_upper_triangular (L * P) B).2 ⟨U, hU, rfl⟩
  have hAFlag := (same_coordinate_flags_iff_mul_upper_triangular (L * P) A).2 ⟨R, hR, hFact⟩
  have hFlag (cut : Fin (n + 1)) :
      (coordinate_prefix K cut).map B.val.mulVecLin =
        (coordinate_prefix K cut).map A.val.mulVecLin :=
    (hB cut).trans (hAFlag cut).symm
  refine ⟨B, ⟨hCol, hFlag⟩, fun C hC => ?_⟩
  exact canonical_flag_columns_unique σ B C hCol hC.1
    (fun cut => (hC.2 cut).trans (hFlag cut).symm)

end MathLibrary.LinearAlgebra
