import MathLibrary.LinearAlgebra.CoordinateFlags
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Matrix.Block

set_option autoImplicit false

namespace MathLibrary.LinearAlgebra

open Module
open scoped BigOperators

variable {K : Type*} [Field K] {n : ℕ}

private theorem upper_triangular_iff_preserves_coordinate_prefix
    (R : (Matrix (Fin n) (Fin n) K)ˣ) :
    R.val.BlockTriangular id ↔ ∀ cut : Fin (n + 1),
      (coordinate_prefix K cut).map R.val.mulVecLin = coordinate_prefix K cut := by
  constructor
  · intro h cut
    have hle : (coordinate_prefix K cut).map R.val.mulVecLin ≤ coordinate_prefix K cut := by
      rintro _ ⟨v, hv, rfl⟩
      apply (mem_coordinate_prefix_iff cut _).2
      intro row hrow
      change (∑ col, R.val row col * v col) = 0
      refine Finset.sum_eq_zero fun col _ => ?_
      by_cases hcol : cut.val ≤ col.val
      · rw [(mem_coordinate_prefix_iff cut v).1 hv col hcol, mul_zero]
      · have hlt : col.val < row.val := lt_of_lt_of_le (Nat.lt_of_not_ge hcol) hrow
        rw [h (show col < row from hlt), zero_mul]
    have hinj : Function.Injective R.val.mulVecLin :=
      Matrix.mulVec_injective_of_isUnit R.isUnit
    exact Submodule.eq_of_le_of_finrank_eq hle
      (Submodule.equivMapOfInjective _ hinj _).finrank_eq.symm
  · intro h row col hlt
    have he : Pi.single col (1 : K) ∈ coordinate_prefix K col.succ := by
      apply (mem_coordinate_prefix_iff _ _).2
      intro i hi
      have hne : i ≠ col := by
        intro hEq
        subst i
        exact Nat.not_succ_le_self _ hi
      simp only [Pi.single_eq_of_ne hne]
    have himage := Submodule.mem_map_of_mem (f := R.val.mulVecLin) he
    rw [h col.succ] at himage
    have hz := (mem_coordinate_prefix_iff _ _).1 himage row (Nat.succ_le_of_lt hlt)
    simpa [Matrix.mulVecLin_apply, Matrix.mulVec_single_one] using hz

/-- Math Workspace anchor: h-f578e8491128405a
Right multiplication by an invertible upper triangular matrix is exactly the ambiguity
in the matrix representation of a complete flag. -/
theorem same_coordinate_flags_iff_mul_upper_triangular
    (A A' : (Matrix (Fin n) (Fin n) K)ˣ) :
    (∀ cut : Fin (n + 1),
      (coordinate_prefix K cut).map A'.val.mulVecLin =
        (coordinate_prefix K cut).map A.val.mulVecLin) ↔
    ∃ R : (Matrix (Fin n) (Fin n) K)ˣ, R.val.BlockTriangular id ∧ A' = A * R := by
  constructor
  · intro h
    let R := A⁻¹ * A'
    have hmul : A * R = A' := by simp [R, ← mul_assoc]
    refine ⟨R, (upper_triangular_iff_preserves_coordinate_prefix R).2 ?_, hmul.symm⟩
    intro cut
    have hinj : Function.Injective A.val.mulVecLin :=
      Matrix.mulVec_injective_of_isUnit A.isUnit
    apply Submodule.map_injective_of_injective hinj
    rw [← Submodule.map_comp, ← Matrix.mulVecLin_mul, ← Units.val_mul, hmul]
    exact h cut
  · rintro ⟨R, hR, rfl⟩ cut
    simp only [Units.val_mul, Matrix.mulVecLin_mul, Submodule.map_comp]
    rw [(upper_triangular_iff_preserves_coordinate_prefix R).1 hR cut]

/-- Math Workspace anchor: h-f578e8491128405a
Left multiplication by an invertible upper triangular matrix sends each relative
intersection to its image and preserves its dimension. -/
theorem coordinate_flag_intersections_mul_left
    (L A : (Matrix (Fin n) (Fin n) K)ˣ) (hL : L.val.BlockTriangular id)
    (i j : Fin (n + 1)) :
    let before := coordinate_prefix K i ⊓ (coordinate_prefix K j).map A.val.mulVecLin
    let after := coordinate_prefix K i ⊓ (coordinate_prefix K j).map (L * A).val.mulVecLin
    after = before.map L.val.mulVecLin ∧ finrank K ↥after = finrank K ↥before := by
  dsimp only
  have hinj : Function.Injective L.val.mulVecLin :=
    Matrix.mulVec_injective_of_isUnit L.isUnit
  have hmap :
      (coordinate_prefix K i ⊓ (coordinate_prefix K j).map A.val.mulVecLin).map L.val.mulVecLin =
        coordinate_prefix K i ⊓ (coordinate_prefix K j).map (L * A).val.mulVecLin := by
    rw [Submodule.map_inf _ hinj,
      (upper_triangular_iff_preserves_coordinate_prefix L).1 hL i,
      ← Submodule.map_comp, ← Matrix.mulVecLin_mul, ← Units.val_mul]
  exact ⟨hmap.symm, hmap ▸ (Submodule.equivMapOfInjective _ hinj _).finrank_eq.symm⟩

end MathLibrary.LinearAlgebra
