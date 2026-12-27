import MathLibrary.LinearAlgebra.ExteriorPowers
import MathLibrary.LinearAlgebra.Majorization
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace MathLibrary.LinearAlgebra

open Module ExteriorPowers Majorization
open scoped BigOperators Matrix Matrix.Norms.L2Operator

variable {K : Type*} [RCLike K]

private theorem euclidean_matrix_mul {m n p : ℕ}
    (A : Matrix (Fin m) (Fin n) K) (B : Matrix (Fin n) (Fin p) K) :
    (A * B).toEuclideanLin = A.toEuclideanLin ∘ₗ B.toEuclideanLin := by
  exact Matrix.toLin_mul (EuclideanSpace.basisFun (Fin p) K).toBasis
    (EuclideanSpace.basisFun (Fin n) K).toBasis (EuclideanSpace.basisFun (Fin m) K).toBasis A B

private theorem rank_euclidean_matrix_mul_le {m n p : ℕ}
    (A : Matrix (Fin m) (Fin n) K) (B : Matrix (Fin n) (Fin p) K) :
    finrank K (A * B).toEuclideanLin.range ≤ min m (min n p) := by
  have hm : finrank K (A * B).toEuclideanLin.range ≤ m := by
    simpa only [finrank_euclideanSpace_fin] using (A * B).toEuclideanLin.range.finrank_le
  have hp : finrank K (A * B).toEuclideanLin.range ≤ p := by
    simpa only [finrank_euclideanSpace_fin] using (A * B).toEuclideanLin.finrank_range_le
  have hn : finrank K (A * B).toEuclideanLin.range ≤ n := by
    rw [euclidean_matrix_mul]
    exact (Submodule.finrank_mono (LinearMap.range_comp_le_range B.toEuclideanLin A.toEuclideanLin)).trans
      (by simpa only [finrank_euclideanSpace_fin] using A.toEuclideanLin.finrank_range_le)
  exact le_min hm (le_min hn hp)

/-- The zero-padded product vanishes once the prefix exceeds any of the three dimensions.
Math Workspace anchor: h-4cba0d461da37975 -/
theorem rectangular_singular_value_prefix_product_zero {m n p k : ℕ}
    (A : Matrix (Fin m) (Fin n) K) (B : Matrix (Fin n) (Fin p) K)
    (hk : min m (min n p) < k) :
    (∏ i : Fin k, (A * B).toEuclideanLin.singularValues i) = 0 := by
  let T := (A * B).toEuclideanLin
  let i : Fin k := ⟨finrank K T.range, (rank_euclidean_matrix_mul_le A B).trans_lt hk⟩
  exact Finset.prod_eq_zero (Finset.mem_univ i) T.singularValues_finrank_range_self

/-- Prefix singular-value products are submultiplicative for rectangular matrices with
the intrinsic zero padding. There is no upper restriction on the prefix length.
Math Workspace anchor: h-4cba0d461da37975 -/
theorem rectangular_singular_value_prefix_product_mul_le {m n p : ℕ}
    (A : Matrix (Fin m) (Fin n) K) (B : Matrix (Fin n) (Fin p) K) (k : ℕ) :
    (∏ i : Fin k, (A * B).toEuclideanLin.singularValues i) ≤
      (∏ i : Fin k, A.toEuclideanLin.singularValues i) *
        (∏ i : Fin k, B.toEuclideanLin.singularValues i) := by
  by_cases hk : k ≤ min m (min n p)
  · have hn : k ≤ Fintype.card (Fin n) :=
      (hk.trans ((min_le_right _ _).trans (min_le_left _ _))).trans_eq (Fintype.card_fin n).symm
    have hp : k ≤ Fintype.card (Fin p) :=
      (hk.trans ((min_le_right _ _).trans (min_le_right _ _))).trans_eq (Fintype.card_fin p).symm
    rw [← matrix_compound_opNorm_eq_prefix_product (A * B) hp,
      ← matrix_compound_opNorm_eq_prefix_product A hn,
      ← matrix_compound_opNorm_eq_prefix_product B hp, compoundMatrix_mul]
    exact Matrix.l2_opNorm_mul _ _
  · rw [rectangular_singular_value_prefix_product_zero A B (lt_of_not_ge hk)]
    exact mul_nonneg
      (Finset.prod_nonneg fun i _ => A.toEuclideanLin.singularValues_nonneg i)
      (Finset.prod_nonneg fun i _ => B.toEuclideanLin.singularValues_nonneg i)

/-- The product of the full singular spectrum equals the absolute value of the determinant.
Math Workspace anchor: h-858ab42547649196 -/
theorem full_singular_value_product_eq_norm_det {n : ℕ} (T : Matrix (Fin n) (Fin n) K) :
    (∏ i : Fin n, T.toEuclideanLin.singularValues i) = ‖T.det‖ := by
  rw [← matrix_compound_opNorm_eq_prefix_product T (by simp), matrix_compound_full_opNorm]

/-- The full product is also the square root of the real Gram determinant.
Math Workspace anchor: h-858ab42547649196 -/
theorem full_singular_value_product_eq_sqrt_gram_det {n : ℕ} (T : Matrix (Fin n) (Fin n) K) :
    (∏ i : Fin n, T.toEuclideanLin.singularValues i) = Real.sqrt (RCLike.re (Tᴴ * T).det) := by
  rw [full_singular_value_product_eq_norm_det, Matrix.det_mul, Matrix.det_conjTranspose,
    RCLike.star_def, RCLike.conj_mul, ← RCLike.ofReal_pow, RCLike.ofReal_re, Real.sqrt_sq_eq_abs,
    abs_of_nonneg (norm_nonneg _)]

/-- Invertibility makes every entry of the unpadded square singular spectrum positive.
Math Workspace anchor: h-858ab42547649196 -/
theorem singular_value_pos_of_det_ne_zero {n : ℕ} {T : Matrix (Fin n) (Fin n) K}
    (hT : T.det ≠ 0) (i : Fin n) : 0 < T.toEuclideanLin.singularValues i := by
  have h : (∏ j : Fin n, T.toEuclideanLin.singularValues j) ≠ 0 := by
    rw [full_singular_value_product_eq_norm_det]
    exact norm_ne_zero_iff.mpr hT
  exact (T.toEuclideanLin.singularValues_pos_iff_ne_zero i).mpr
    ((Finset.prod_ne_zero_iff.mp h) i (Finset.mem_univ _))

private theorem log_prefix_product {n k : ℕ} {T : Matrix (Fin n) (Fin n) K}
    (hT : T.det ≠ 0) (hk : k ≤ n) :
    Real.log (∏ i : Fin k, T.toEuclideanLin.singularValues i) =
      ∑ i : Fin k, Real.log (T.toEuclideanLin.singularValues i) :=
  Real.log_prod (fun i _ => (singular_value_pos_of_det_ne_zero hT (Fin.castLE hk i)).ne')

private theorem positive_prefix_product {n k : ℕ} {T : Matrix (Fin n) (Fin n) K}
    (hT : T.det ≠ 0) (hk : k ≤ n) :
    0 < ∏ i : Fin k, T.toEuclideanLin.singularValues i :=
  Finset.prod_pos (fun i _ => singular_value_pos_of_det_ne_zero hT (Fin.castLE hk i))

/-- Partial log sums for an invertible matrix product are bounded by the sums of the two
corresponding partial log sums. Math Workspace anchor: h-858ab42547649196 -/
theorem log_singular_value_prefix_sum_mul_le {n k : ℕ} {A B : Matrix (Fin n) (Fin n) K}
    (hA : A.det ≠ 0) (hB : B.det ≠ 0) (hk : k ≤ n) :
    (∑ i : Fin k, Real.log ((A * B).toEuclideanLin.singularValues i)) ≤
      ∑ i : Fin k, (Real.log (A.toEuclideanLin.singularValues i) +
        Real.log (B.toEuclideanLin.singularValues i)) := by
  have hAB : (A * B).det ≠ 0 := by rw [Matrix.det_mul]; exact mul_ne_zero hA hB
  have h := Real.log_le_log (positive_prefix_product hAB hk)
    (singular_value_prefix_product_mul_le A B (hk.trans_eq (Fintype.card_fin n).symm))
  rw [Real.log_mul (positive_prefix_product hA hk).ne' (positive_prefix_product hB hk).ne',
    log_prefix_product hAB hk, log_prefix_product hA hk, log_prefix_product hB hk,
    ← Finset.sum_add_distrib] at h
  exact h

/-- The logarithmic inequality becomes equality at the full dimension.
Math Workspace anchor: h-858ab42547649196 -/
theorem log_singular_value_total_sum_mul_eq {n : ℕ} {A B : Matrix (Fin n) (Fin n) K}
    (hA : A.det ≠ 0) (hB : B.det ≠ 0) :
    (∑ i : Fin n, Real.log ((A * B).toEuclideanLin.singularValues i)) =
      ∑ i : Fin n, (Real.log (A.toEuclideanLin.singularValues i) +
        Real.log (B.toEuclideanLin.singularValues i)) := by
  have hAB : (A * B).det ≠ 0 := by rw [Matrix.det_mul]; exact mul_ne_zero hA hB
  have h : (∏ i : Fin n, (A * B).toEuclideanLin.singularValues i) =
      (∏ i : Fin n, A.toEuclideanLin.singularValues i) *
        (∏ i : Fin n, B.toEuclideanLin.singularValues i) := by
    simp only [full_singular_value_product_eq_norm_det, Matrix.det_mul, norm_mul]
  have hLog := congrArg Real.log h
  rw [Real.log_mul (positive_prefix_product hA le_rfl).ne' (positive_prefix_product hB le_rfl).ne',
    log_prefix_product hAB le_rfl, log_prefix_product hA le_rfl, log_prefix_product hB le_rfl,
    ← Finset.sum_add_distrib] at hLog
  exact hLog

private theorem log_singular_values_antitone {n : ℕ} {A : Matrix (Fin n) (Fin n) K}
    (hA : A.det ≠ 0) :
    Antitone (fun i : Fin n => Real.log (A.toEuclideanLin.singularValues i)) :=
  fun _ j hij =>
    Real.log_le_log (singular_value_pos_of_det_ne_zero hA j)
      (A.toEuclideanLin.singularValues_antitone hij)

private theorem prefix_sum_eq_fin {n k : ℕ} (x : Fin n → ℝ) (hk : k ≤ n) :
    prefix_sum x k = ∑ i : Fin k, x (Fin.castLE hk i) := by
  classical
  have hfilter : Finset.univ.filter (fun i : Fin n => i.val < k) =
      (Finset.univ : Finset (Fin k)).map (Fin.castLEEmb hk) := by
    ext i
    constructor
    · intro hi
      exact Finset.mem_map.mpr
        ⟨⟨i.val, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, Fin.ext rfl⟩
    · intro hi
      obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩
  rw [prefix_sum, hfilter, Finset.sum_map]
  rfl

/-- The ordered logarithms of the singular values of an invertible product are majorized
by the pointwise sum of the two ordered log spectra. Math Workspace anchor: h-858ab42547649196 -/
theorem singular_value_log_majorized_mul {n : ℕ} {A B : Matrix (Fin n) (Fin n) K}
    (hA : A.det ≠ 0) (hB : B.det ≠ 0) :
    Majorized (fun i : Fin n => Real.log ((A * B).toEuclideanLin.singularValues i))
      (fun i : Fin n => Real.log (A.toEuclideanLin.singularValues i) +
        Real.log (B.toEuclideanLin.singularValues i)) := by
  have hAB : (A * B).det ≠ 0 := by rw [Matrix.det_mul]; exact mul_ne_zero hA hB
  apply (majorized_iff_of_antitone (log_singular_values_antitone hAB)
    ((log_singular_values_antitone hA).add (log_singular_values_antitone hB))).mpr
  refine ⟨?_, log_singular_value_total_sum_mul_eq hA hB⟩
  intro k hk
  rw [prefix_sum_eq_fin _ hk, prefix_sum_eq_fin _ hk]
  exact log_singular_value_prefix_sum_mul_le hA hB hk

end MathLibrary.LinearAlgebra
