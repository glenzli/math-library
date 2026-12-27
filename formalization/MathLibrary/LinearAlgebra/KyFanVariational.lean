import MathLibrary.LinearAlgebra.VonNeumannTraceInequality
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.Rank

set_option autoImplicit false

namespace MathLibrary.LinearAlgebra

open Matrix Module
open scoped Matrix InnerProductSpace

variable {𝕜 : Type*} [RCLike 𝕜]
variable {m n k : ℕ}

private theorem euclidean_matrix_mul {a b c : ℕ}
    (A : Matrix (Fin a) (Fin b) 𝕜) (B : Matrix (Fin b) (Fin c) 𝕜) :
    (A * B).toEuclideanLin = A.toEuclideanLin ∘ₗ B.toEuclideanLin := by
  simp only [Matrix.toEuclideanLin_eq_toLin_orthonormal]
  exact Matrix.toLin_mul _ _ _ A B

private theorem partial_isometry_singular_values
    (P : Matrix (Fin m) (Fin k) 𝕜) (Q : Matrix (Fin n) (Fin k) 𝕜)
    (hP : Pᴴ * P = 1) (hQ : Qᴴ * Q = 1) (i : ℕ) :
    (P * Qᴴ).toEuclideanLin.singularValues i = if i < k then 1 else 0 := by
  let B := P * Qᴴ
  let T := B.toEuclideanLin
  have hRecover : Pᴴ * B * Q = 1 := calc
    _ = (Pᴴ * P) * (Qᴴ * Q) := by simp only [B, Matrix.mul_assoc]
    _ = _ := by rw [hP, hQ, mul_one]
  have hRank : B.rank = k := by
    apply le_antisymm
    · exact (Matrix.rank_mul_le_left _ _).trans P.rank_le_width
    · have h := (Matrix.rank_mul_le_left (Pᴴ * B) Q).trans
        (Matrix.rank_mul_le_right Pᴴ B)
      rw [hRecover, Matrix.rank_one, Fintype.card_fin] at h
      exact h
  have hT : finrank 𝕜 T.range = k := by
    have h := B.rank_eq_finrank_range_toLin (EuclideanSpace.basisFun (Fin m) 𝕜).toBasis
      (EuclideanSpace.basisFun (Fin n) 𝕜).toBasis
    rw [← Matrix.toEuclideanLin_eq_toLin_orthonormal, hRank] at h
    exact h.symm
  change T.singularValues i = _
  by_cases hi : i < k
  · rw [if_pos hi]
    let D := T.adjoint ∘ₗ T
    have hG : Bᴴ * B = Q * Qᴴ := calc
      _ = Q * (Pᴴ * P) * Qᴴ := by simp [B, Matrix.mul_assoc]
      _ = _ := by rw [hP, Matrix.mul_one]
    have hD : D = (Q * Qᴴ).toEuclideanLin := by
      change B.toEuclideanLin.adjoint ∘ₗ B.toEuclideanLin = _
      rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, ← euclidean_matrix_mul, hG]
    have hIdem : D ∘ₗ D = D := by
      rw [hD, ← euclidean_matrix_mul]
      congr 1
      calc
        _ = Q * (Qᴴ * Q) * Qᴴ := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [hQ, Matrix.mul_one]
    have hDim : i < finrank 𝕜 (EuclideanSpace 𝕜 (Fin n)) := by
      have h := T.finrank_range_le
      rw [hT] at h
      exact hi.trans_le h
    have hPos : 0 < T.singularValues i := T.singularValues_pos_iff_lt_finrank_range.mpr (hT ▸ hi)
    let c : 𝕜 := ((T.singularValues i ^ 2 : ℝ) : 𝕜)
    have he : Module.End.HasEigenvalue D c := by
      simpa only [D, c, RCLike.ofReal_pow] using
        T.hasEigenvalue_adjoint_comp_self_sq_singularValues hDim
    obtain ⟨x, hx⟩ := he.exists_hasEigenvector
    have hxx : D (D x) = D x := DFunLike.congr_fun hIdem x
    have hc : c ≠ 0 := RCLike.ofReal_ne_zero.mpr (pow_ne_zero _ hPos.ne')
    have hSquare : c * c = c := smul_left_injective 𝕜 hx.2 <| calc
      (c * c) • x = D (D x) := by
        rw [hx.apply_eq_smul, map_smul, hx.apply_eq_smul, smul_smul]
      _ = D x := hxx
      _ = _ := hx.apply_eq_smul
    have hOne : c = 1 := mul_left_cancel₀ hc (by simpa only [mul_one] using hSquare)
    have hReal : T.singularValues i ^ 2 = (1 : ℝ) ^ 2 := by
      simpa only [c, RCLike.ofReal_re, RCLike.one_re, one_pow] using congrArg RCLike.re hOne
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hReal with h | h
    · exact h
    · linarith
  · rw [if_neg hi]
    exact T.singularValues_eq_zero_iff_le_finrank_range.mpr (hT ▸ le_of_not_gt hi)

private theorem ky_fan_trace_norm_bound (A : Matrix (Fin m) (Fin n) 𝕜)
    (P : Matrix (Fin m) (Fin k) 𝕜) (Q : Matrix (Fin n) (Fin k) 𝕜)
    (hk : k ≤ min m n) (hP : Pᴴ * P = 1) (hQ : Qᴴ * Q = 1) :
    ‖(Pᴴ * A * Q).trace‖ ≤ ∑ i : Fin k, A.toEuclideanLin.singularValues i := by
  have hTrace : (Pᴴ * A * Q).trace = ((P * Qᴴ)ᴴ * A).trace := by
    rw [Matrix.trace_mul_cycle, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  rw [hTrace]
  refine (von_neumann_trace_inequality (P * Qᴴ) A).trans_eq ?_
  let e := Fin.castLEEmb hk
  let f (i : Fin (min m n)) :=
    (P * Qᴴ).toEuclideanLin.singularValues i * A.toEuclideanLin.singularValues i
  change (∑ i, f i) = _
  rw [← Finset.sum_subset (f := f) (Finset.subset_univ (Finset.univ.map e)) ?_, Finset.sum_map]
  · refine Finset.sum_congr rfl fun i _ => ?_
    change (P * Qᴴ).toEuclideanLin.singularValues i.val *
      A.toEuclideanLin.singularValues i.val = _
    rw [partial_isometry_singular_values P Q hP hQ, if_pos i.isLt, one_mul]
  · intro i _ hNot
    have hi : ¬ i.val < k := fun h =>
      hNot (Finset.mem_map.mpr ⟨⟨i.val, h⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    simp only [f, partial_isometry_singular_values P Q hP hQ, if_neg hi, zero_mul]

private def frame_columns {a b : ℕ}
    (v : Fin b → EuclideanSpace 𝕜 (Fin a)) : Matrix (Fin a) (Fin b) 𝕜 :=
  Matrix.of fun i j => v j i

private theorem frame_product_entry (A : Matrix (Fin m) (Fin n) 𝕜)
    (u : Fin k → EuclideanSpace 𝕜 (Fin m)) (v : Fin k → EuclideanSpace 𝕜 (Fin n))
    (i j : Fin k) :
    ((frame_columns u)ᴴ * A * frame_columns v) i j =
      ⟪u i, A.toEuclideanLin (v j)⟫_𝕜 := by
  rw [Matrix.mul_assoc, Matrix.mul_apply, EuclideanSpace.inner_eq_star_dotProduct]
  apply Finset.sum_congr rfl
  intro l _
  change star (u i l) * (∑ s, A l s * v j s) =
    (∑ s, A l s * v j s) * star (u i l)
  exact mul_comm _ _

private theorem orthonormal_frame_gram {a b : ℕ} {v : Fin b → EuclideanSpace 𝕜 (Fin a)}
    (hv : Orthonormal 𝕜 v) : (frame_columns v)ᴴ * frame_columns v = 1 := by
  ext i j
  have hOne (x : EuclideanSpace 𝕜 (Fin a)) :
      (1 : Matrix (Fin a) (Fin a) 𝕜).toEuclideanLin x = x := by
    simp only [Matrix.toLpLin_apply, Matrix.one_mulVec, WithLp.toLp_ofLp]
  simpa only [Matrix.mul_one, hOne, Matrix.one_apply, orthonormal_iff_ite.mp hv i j] using
    frame_product_entry (1 : Matrix (Fin a) (Fin a) 𝕜) v v i j

private theorem thin_expansion_apply (A : Matrix (Fin m) (Fin n) 𝕜)
    (u : Fin (min m n) → EuclideanSpace 𝕜 (Fin m))
    (v : Fin (min m n) → EuclideanSpace 𝕜 (Fin n))
    (hv : Orthonormal 𝕜 v)
    (hA : A.toEuclideanLin = ∑ j : Fin (min m n), (A.toEuclideanLin.singularValues j : 𝕜) •
      (InnerProductSpace.rankOne 𝕜 (u j) (v j)).toLinearMap) (i : Fin (min m n)) :
    A.toEuclideanLin (v i) = (A.toEuclideanLin.singularValues i : 𝕜) • u i := by
  conv_lhs => rw [hA]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, ContinuousLinearMap.coe_coe,
    InnerProductSpace.rankOne_apply]
  rw [Finset.sum_eq_single i]
  · simp only [orthonormal_iff_ite.mp hv i i, if_true, one_smul]
  · intro j _ hj
    simp only [orthonormal_iff_ite.mp hv j i, if_neg hj, zero_smul, smul_zero]
  · simp

/-- Math Workspace anchor: h-8620bc204a6eb49c
Top singular vectors give a diagonal compression with the leading singular values. -/
theorem ky_fan_compression_attains (A : Matrix (Fin m) (Fin n) 𝕜) (hk : k ≤ min m n) :
    ∃ (P : Matrix (Fin m) (Fin k) 𝕜) (Q : Matrix (Fin n) (Fin k) 𝕜),
      Pᴴ * P = 1 ∧ Qᴴ * Q = 1 ∧
      Pᴴ * A * Q = Matrix.diagonal (fun i : Fin k => (A.toEuclideanLin.singularValues i : 𝕜)) := by
  have h := exists_thin_singular_expansion A.toEuclideanLin
  dsimp only at h
  rw [finrank_euclideanSpace_fin, finrank_euclideanSpace_fin] at h
  obtain ⟨u, v, hu, hv, hA⟩ := h
  let a := u ∘ Fin.castLE hk
  let b := v ∘ Fin.castLE hk
  have ha : Orthonormal 𝕜 a := hu.comp _ (Fin.castLE_injective hk)
  have hb : Orthonormal 𝕜 b := hv.comp _ (Fin.castLE_injective hk)
  refine ⟨frame_columns a, frame_columns b, orthonormal_frame_gram ha, orthonormal_frame_gram hb, ?_⟩
  ext i j
  rw [frame_product_entry, Matrix.diagonal_apply]
  change ⟪u (Fin.castLE hk i), A.toEuclideanLin (v (Fin.castLE hk j))⟫_𝕜 = _
  rw [thin_expansion_apply A u v hv hA, inner_smul_right]
  by_cases hij : i = j
  · subst j
    simp only [orthonormal_iff_ite.mp hu _ _, if_true, mul_one, Fin.val_castLE]
  · have hne := (Fin.castLE_injective hk).ne hij
    simp only [orthonormal_iff_ite.mp hu _ _, if_neg hne, if_neg hij, mul_zero]

/-- Math Workspace anchor: h-8620bc204a6eb49c
The real part and norm of the compressed trace attain the same Ky Fan sum. -/
theorem ky_fan_trace_variational (A : Matrix (Fin m) (Fin n) 𝕜) (hk : k ≤ min m n) :
    IsGreatest {x : ℝ | ∃ (P : Matrix (Fin m) (Fin k) 𝕜) (Q : Matrix (Fin n) (Fin k) 𝕜),
      Pᴴ * P = 1 ∧ Qᴴ * Q = 1 ∧ x = RCLike.re (Pᴴ * A * Q).trace}
      (∑ i : Fin k, A.toEuclideanLin.singularValues i) ∧
    IsGreatest {x : ℝ | ∃ (P : Matrix (Fin m) (Fin k) 𝕜) (Q : Matrix (Fin n) (Fin k) 𝕜),
      Pᴴ * P = 1 ∧ Qᴴ * Q = 1 ∧ x = ‖(Pᴴ * A * Q).trace‖}
      (∑ i : Fin k, A.toEuclideanLin.singularValues i) := by
  obtain ⟨P, Q, hP, hQ, hDiagonal⟩ := ky_fan_compression_attains A hk
  have hTrace : (Pᴴ * A * Q).trace = ((∑ i : Fin k, A.toEuclideanLin.singularValues i : ℝ) : 𝕜) := by
    rw [hDiagonal, Matrix.trace_diagonal, RCLike.ofReal_sum]
  have hNonneg : 0 ≤ ∑ i : Fin k, A.toEuclideanLin.singularValues i :=
    Finset.sum_nonneg fun i _ => A.toEuclideanLin.singularValues_nonneg i
  constructor
  · refine ⟨⟨P, Q, hP, hQ, by rw [hTrace, RCLike.ofReal_re]⟩, ?_⟩
    rintro _ ⟨P', Q', hP', hQ', rfl⟩
    exact (RCLike.re_le_norm _).trans (ky_fan_trace_norm_bound A P' Q' hk hP' hQ')
  · refine ⟨⟨P, Q, hP, hQ, by rw [hTrace, RCLike.norm_ofReal, abs_of_nonneg hNonneg]⟩, ?_⟩
    rintro _ ⟨P', Q', hP', hQ', rfl⟩
    exact ky_fan_trace_norm_bound A P' Q' hk hP' hQ'

end MathLibrary.LinearAlgebra
