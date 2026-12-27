import MathLibrary.LinearAlgebra.CoordinateFlags

set_option autoImplicit false

namespace MathLibrary.LinearAlgebra

open Module
open scoped BigOperators

variable {K : Type*} [Field K] {n : ℕ}

/-- The inclusion of the first `cut` column indices into all coordinate indices. -/
def prefixColumn (cut : Fin (n + 1)) : Fin cut.val → Fin n :=
  Fin.castLE (Nat.le_of_lt_succ cut.isLt)

private def prefixEmbeddingMatrix (cut : Fin (n + 1)) : Matrix (Fin n) (Fin cut.val) K :=
  (1 : Matrix (Fin n) (Fin n) K).submatrix id (prefixColumn cut)

private theorem prefix_embedding_apply (cut : Fin (n + 1)) (x : Fin cut.val → K)
    (i : Fin n) :
    (prefixEmbeddingMatrix cut).mulVecLin x i =
      if h : i.val < cut.val then x ⟨i.val, h⟩ else 0 := by
  change (∑ j : Fin cut.val, (1 : Matrix (Fin n) (Fin n) K) i (prefixColumn cut j) * x j) = _
  by_cases hi : i.val < cut.val
  · let j : Fin cut.val := ⟨i.val, hi⟩
    have hj : prefixColumn cut j = i := Fin.ext rfl
    rw [dif_pos hi]
    calc
      (∑ b, (1 : Matrix (Fin n) (Fin n) K) i (prefixColumn cut b) * x b) =
          (1 : Matrix (Fin n) (Fin n) K) i (prefixColumn cut j) * x j := by
        refine Finset.sum_eq_single_of_mem j (Finset.mem_univ j) ?_
        intro b _ hbj
        have hne : i ≠ prefixColumn cut b := by
          intro h
          exact hbj (Fin.ext (congrArg (fun r : Fin n => r.val) h.symm))
        simp [hne]
      _ = x ⟨i.val, hi⟩ := by rw [hj, Matrix.one_apply_eq, one_mul]
  · rw [dif_neg hi]
    refine Finset.sum_eq_zero fun b _ => ?_
    have hne : i ≠ prefixColumn cut b := fun h => hi (h ▸ b.isLt)
    simp [hne]

private theorem prefix_embedding_injective (cut : Fin (n + 1)) :
    Function.Injective (prefixEmbeddingMatrix (K := K) cut).mulVecLin := by
  intro x y hxy
  funext r
  have hr : (prefixColumn cut r).val < cut.val := r.isLt
  have h := congrFun hxy (prefixColumn cut r)
  rw [prefix_embedding_apply, prefix_embedding_apply, dif_pos hr, dif_pos hr] at h
  exact h

private theorem range_prefix_embedding (cut : Fin (n + 1)) :
    (prefixEmbeddingMatrix (K := K) cut).mulVecLin.range = coordinate_prefix K cut := by
  ext x
  rw [LinearMap.mem_range, mem_coordinate_prefix_iff]
  constructor
  · rintro ⟨v, rfl⟩ i hi
    rw [prefix_embedding_apply, dif_neg (Nat.not_lt_of_ge hi)]
  · intro hx
    refine ⟨fun j => x (prefixColumn cut j), ?_⟩
    funext i
    rw [prefix_embedding_apply]
    by_cases hi : i.val < cut.val
    · rw [dif_pos hi]
      exact congrArg x (Fin.ext rfl)
    · rw [dif_neg hi]
      exact (hx i (Nat.le_of_not_lt hi)).symm

/-- A coordinate prefix has as many dimensions as admitted coordinates. -/
theorem finrank_coordinate_prefix (cut : Fin (n + 1)) :
    finrank K (coordinate_prefix K cut) = cut.val := by
  rw [← range_prefix_embedding]
  have h := (LinearEquiv.ofInjective _ (prefix_embedding_injective (K := K) cut)).finrank_eq
  simpa [Module.finrank_fintype_fun_eq_card] using h.symm

/-- Math Workspace anchor: h-fea7ddb359a9af98
The relative flag intersection is computed by the rank of the matrix of the remaining
rows and the first columns. -/
theorem finrank_inter_matrix_flag_eq_tail_rank
    (A : (Matrix (Fin n) (Fin n) K)ˣ) (i j : Fin (n + 1)) :
    finrank K ↥(coordinate_prefix K i ⊓ (coordinate_prefix K j).map A.val.mulVecLin) =
      j.val - (A.val.submatrix (Subtype.val : TailRows i → Fin n) (prefixColumn j)).rank := by
  let B := A.val.submatrix id (prefixColumn j)
  have hB : B = A.val * prefixEmbeddingMatrix j := by
    simpa [B, prefixEmbeddingMatrix] using
      (Matrix.mul_submatrix_one (Equiv.refl (Fin n)) (prefixColumn j) A.val).symm
  have hcomp : B.mulVecLin = A.val.mulVecLin.comp (prefixEmbeddingMatrix j).mulVecLin := by
    rw [hB, Matrix.mulVecLin_mul]
  have hA : Function.Injective A.val.mulVecLin := Matrix.mulVec_injective_of_isUnit A.isUnit
  have hB_injective : Function.Injective B.mulVecLin := by
    rw [hcomp]
    exact hA.comp (prefix_embedding_injective j)
  have hRange : B.mulVecLin.range = (coordinate_prefix K j).map A.val.mulVecLin := by
    rw [hcomp, LinearMap.range_comp, range_prefix_embedding]
  rw [inf_comm, ← hRange]
  exact finrank_inter_coordinate_prefix B hB_injective i

end MathLibrary.LinearAlgebra
