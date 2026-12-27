import Mathlib.LinearAlgebra.Matrix.Rank

set_option autoImplicit false

namespace MathLibrary.LinearAlgebra

open Module

/-- Row indices strictly after the cut in one-based textbook notation. -/
abbrev TailRows {n : ℕ} (cut : Fin (n + 1)) :=
  {r : Fin n // cut.val ≤ r.val}

/-- The span of the first coordinates, expressed by vanishing of the remaining coordinates. -/
def coordinate_prefix (K : Type*) [Field K] {n : ℕ} (cut : Fin (n + 1)) :
    Submodule K (Fin n → K) :=
  (LinearMap.funLeft K K (Subtype.val : TailRows cut → Fin n)).ker

theorem mem_coordinate_prefix_iff {K : Type*} [Field K] {n : ℕ} (cut : Fin (n + 1))
    (x : Fin n → K) :
    x ∈ coordinate_prefix K cut ↔ ∀ j : Fin n, cut.val ≤ j.val → x j = 0 := by
  change (fun j : TailRows cut => x j.val) = 0 ↔ _
  constructor
  · intro h j hj
    exact congrFun h ⟨j, hj⟩
  · intro h
    ext j
    exact h j j.property

/-- Math Workspace anchor: h-498b04c3ca7e64c2
For a full column rank matrix, the intersection of its column space with the
coordinate prefix has dimension equal to the number of columns minus the rank
of the restriction to the remaining rows. -/
theorem finrank_inter_coordinate_prefix {K : Type*} [Field K] {n k : ℕ}
    (B : Matrix (Fin n) (Fin k) K) (hB : Function.Injective B.mulVecLin)
    (cut : Fin (n + 1)) :
    finrank K ↥(B.mulVecLin.range ⊓ coordinate_prefix K cut) =
      k - (B.submatrix (Subtype.val : TailRows cut → Fin n) id).rank := by
  classical
  let projection : (Fin n → K) →ₗ[K] (TailRows cut → K) :=
    LinearMap.funLeft K K Subtype.val
  have hmul : (B.submatrix (Subtype.val : TailRows cut → Fin n) id).mulVecLin =
      projection.comp B.mulVecLin := by
    simpa [projection] using
      (Matrix.mulVecLin_submatrix (M := B) (Subtype.val : TailRows cut → Fin n)
        (Equiv.refl (Fin k)))
  have hmap : ((projection.comp B.mulVecLin).ker).map B.mulVecLin =
      B.mulVecLin.range ⊓ coordinate_prefix K cut := by
    rw [LinearMap.ker_comp, Submodule.map_comap_eq]
    rfl
  have hker := (Submodule.equivMapOfInjective B.mulVecLin hB
    (projection.comp B.mulVecLin).ker).finrank_eq
  rw [hmap] at hker
  have hsum := LinearMap.finrank_range_add_finrank_ker (projection.comp B.mulVecLin)
  have hsize : finrank K (Fin k → K) = k := by
    simp [Module.finrank_fintype_fun_eq_card]
  rw [hker, hsize] at hsum
  have difference : finrank K ↥(B.mulVecLin.range ⊓ coordinate_prefix K cut) =
      k - finrank K ↥(projection.comp B.mulVecLin).range := by
    exact (Nat.add_sub_cancel_left _ _).symm.trans (congrArg (· - _) hsum)
  simpa only [Matrix.rank, hmul] using difference

end MathLibrary.LinearAlgebra
