import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.InnerProductSpace.SingularValues
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Singular value decompositions

Full ordered bases, the Euclidean operator norm, spectral truncation, and concrete examples.
-/

namespace MathLibrary.LinearAlgebra.SingularValues

open Module
open scoped Matrix

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- A finite-dimensional map has full left and right orthonormal bases in which its action
is the rectangular diagonal of Mathlib's ordered singular values. The right basis is
also an ordered eigenbasis of the Gram operator. -/
theorem exists_full_singular_bases (T : E →ₗ[ℝ] F) {m n : ℕ}
    (hm : finrank ℝ F = m) (hn : finrank ℝ E = n) :
    ∃ (right : OrthonormalBasis (Fin n) ℝ E) (left : OrthonormalBasis (Fin m) ℝ F),
      (∀ j : Fin n, (T.adjoint ∘ₗ T) (right j) = (T.singularValues j ^ 2) • right j) ∧
      ∀ j : Fin n, T (right j) =
        if hj : j.val < m then T.singularValues j • left ⟨j.val, hj⟩ else 0 := by
  let right := T.isSymmetric_adjoint_comp_self.eigenvectorBasis hn
  have eigen (j : Fin n) : (T.adjoint ∘ₗ T) (right j) = (T.singularValues j ^ 2) • right j := by
    rw [T.sq_singularValues_fin hn j]
    simp [right]
  have images_inner (i j : Fin n) :
      inner ℝ (T (right i)) (T (right j)) = T.singularValues j ^ 2 * (if i = j then 1 else 0) := by
    rw [← T.adjoint_inner_right (right i) (T (right j)), ← LinearMap.comp_apply, eigen,
      real_inner_smul_right, orthonormal_iff_ite.mp right.orthonormal]
  let r := finrank ℝ T.range
  have r_le_n : r ≤ n := by
    have h := T.finrank_range_add_finrank_ker
    dsimp [r]
    omega
  have r_le_m : r ≤ m := hm ▸ T.range.finrank_le
  let s : Set (Fin m) := {i | i.val < r}
  let candidate (i : Fin m) : F :=
    if hi : i.val < r then (T.singularValues i)⁻¹ • T (right ⟨i.val, hi.trans_le r_le_n⟩) else 0
  have candidate_orthonormal : Orthonormal ℝ (s.restrict candidate) := by
    apply orthonormal_iff_ite.mpr
    intro i j
    have hi : (i : Fin m).val < r := i.prop
    have hj : (j : Fin m).val < r := j.prop
    change inner ℝ (candidate i) (candidate j) = _
    simp only [candidate, dif_pos hi, dif_pos hj, real_inner_smul_left, real_inner_smul_right,
      images_inner]
    by_cases h : i = j
    · subst j
      have hpositive : 0 < T.singularValues (i : Fin m) :=
        T.singularValues_pos_iff_lt_finrank_range.mpr hi
      field_simp
    · have hd : (⟨(i : Fin m).val, hi.trans_le r_le_n⟩ : Fin n) ≠
          ⟨(j : Fin m).val, hj.trans_le r_le_n⟩ :=
        fun e ↦ h (Subtype.ext (Fin.ext (congrArg (fun k : Fin n ↦ k.val) e)))
      simp [h, hd]
  obtain ⟨left, left_eq⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq
    (hm.trans (Fintype.card_fin m).symm) candidate_orthonormal
  refine ⟨right, left, eigen, ?_⟩
  intro j
  by_cases hj : j.val < r
  · have hjm : j.val < m := hj.trans_le r_le_m
    have hpositive : 0 < T.singularValues j := T.singularValues_pos_iff_lt_finrank_range.mpr hj
    rw [dif_pos hjm, left_eq ⟨j.val, hjm⟩ hj]
    change T (right j) = T.singularValues j • candidate ⟨j.val, hjm⟩
    rw [show candidate ⟨j.val, hjm⟩ = (T.singularValues j)⁻¹ • T (right j) by
      exact dif_pos hj]
    rw [smul_smul, mul_inv_cancel₀ hpositive.ne', one_smul]
  · have hzero := T.singularValues_eq_zero_iff_le_finrank_range.mpr (Nat.le_of_not_gt hj)
    have hself : inner ℝ (T (right j)) (T (right j)) = 0 := by
      rw [images_inner, hzero]
      simp
    have hTv : T (right j) = 0 := inner_self_eq_zero.mp hself
    split_ifs <;> simp [hzero, hTv]


/-- A rectangular matrix with a specified diagonal and zero off-diagonal entries. -/
noncomputable def rectangular_singular_diagonal (m n : ℕ) (s : ℕ → ℝ) :
    Matrix (Fin m) (Fin n) ℝ :=
  fun i j ↦ if i.val = j.val then s j else 0

/-- 实矩阵的奇异值分解. The two square factors are orthogonal, and the rectangular
diagonal uses precisely the ordered singular values of the Euclidean linear map. -/
theorem exists_full_matrix_svd {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    let s := A.toEuclideanLin.singularValues
    ∃ (U : Matrix (Fin m) (Fin m) ℝ) (V : Matrix (Fin n) (Fin n) ℝ),
      Uᵀ * U = 1 ∧ Vᵀ * V = 1 ∧ A = U * rectangular_singular_diagonal m n s * Vᵀ := by
  intro s
  let T := A.toEuclideanLin
  obtain ⟨right, left, _, columns⟩ := exists_full_singular_bases T
    (finrank_euclideanSpace_fin : finrank ℝ (EuclideanSpace ℝ (Fin m)) = m)
    (finrank_euclideanSpace_fin : finrank ℝ (EuclideanSpace ℝ (Fin n)) = n)
  let standardLeft := EuclideanSpace.basisFun (Fin m) ℝ
  let standardRight := EuclideanSpace.basisFun (Fin n) ℝ
  let U := standardLeft.toBasis.toMatrix left.toBasis
  let V := standardRight.toBasis.toMatrix right.toBasis
  let D := rectangular_singular_diagonal m n s
  have orthogonalU : Uᵀ * U = 1 := by
    simpa only [U, Matrix.conjTranspose_eq_transpose_of_trivial] using
      standardLeft.toMatrix_orthonormalBasis_conjTranspose_mul_self left
  have orthogonalV : Vᵀ * V = 1 := by
    simpa only [V, Matrix.conjTranspose_eq_transpose_of_trivial] using
      standardRight.toMatrix_orthonormalBasis_conjTranspose_mul_self right
  have inverseV : V * Vᵀ = 1 := by
    simpa only [V, Matrix.conjTranspose_eq_transpose_of_trivial] using
      standardRight.toMatrix_orthonormalBasis_self_mul_conjTranspose right
  have left_entry (i j : Fin m) : U i j = left j i := by
    rw [show U = standardLeft.toBasis.toMatrix left.toBasis from rfl, Basis.toMatrix_apply]
    exact EuclideanSpace.basisFun_repr (Fin m) ℝ (left j) i
  have right_entry (i j : Fin n) : V i j = right j i := by
    rw [show V = standardRight.toBasis.toMatrix right.toBasis from rfl, Basis.toMatrix_apply]
    exact EuclideanSpace.basisFun_repr (Fin n) ℝ (right j) i
  have diagonal_entry (i : Fin m) (j : Fin n) :
      (U * D) i j = if hj : j.val < m then U i ⟨j.val, hj⟩ * s j else 0 := by
    rw [Matrix.mul_apply]
    by_cases hj : j.val < m
    · rw [dif_pos hj, Finset.sum_eq_single ⟨j.val, hj⟩]
      · simp [D, rectangular_singular_diagonal]
      · intro k _ hk
        have hn : k.val ≠ j.val := fun he ↦ hk (Fin.ext he)
        simp [D, rectangular_singular_diagonal, hn]
      · simp
    · rw [dif_neg hj]
      apply Finset.sum_eq_zero
      intro k _
      have hn : k.val ≠ j.val := fun he ↦ hj (he ▸ k.isLt)
      simp [D, rectangular_singular_diagonal, hn]
  have product_eq : A * V = U * D := by
    ext i j
    have h : (A * V) i j = (T (right j)) i := by
      simp [Matrix.mul_apply, T, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, right_entry]
    rw [h, diagonal_entry, columns j]
    by_cases hj : j.val < m <;> simp [hj, left_entry, s, T, mul_comm]
  refine ⟨U, V, orthogonalU, orthogonalV, ?_⟩
  change A = U * D * Vᵀ
  calc
    A = A * (V * Vᵀ) := by rw [inverseV, Matrix.mul_one]
    _ = A * V * Vᵀ := (Matrix.mul_assoc _ _ _).symm
    _ = U * D * Vᵀ := by rw [product_eq]

/-- Restrict the full singular bases to the positive singular values. The resulting
orthonormal families give the pointwise singular expansion, also when the rank is zero. -/
theorem exists_positive_singular_expansion (T : E →ₗ[ℝ] F) :
    let r := finrank ℝ T.range
    ∃ (right : Fin r → E) (left : Fin r → F),
      Orthonormal ℝ right ∧ Orthonormal ℝ left ∧
      (∀ i : Fin r, 0 < T.singularValues i) ∧
      ∀ x : E, T x = ∑ i : Fin r,
        (T.singularValues i * inner ℝ (right i) x) • left i := by
  intro r
  let n := finrank ℝ E
  let m := finrank ℝ F
  have r_le_n : r ≤ n := by
    have h := T.finrank_range_add_finrank_ker
    dsimp [r, n]
    omega
  have r_le_m : r ≤ m := T.range.finrank_le
  obtain ⟨right, left, _, columns⟩ :=
    exists_full_singular_bases T (rfl : finrank ℝ F = m) (rfl : finrank ℝ E = n)
  let rightIndex := Fin.castLEEmb r_le_n
  let leftIndex := Fin.castLEEmb r_le_m
  refine ⟨right ∘ rightIndex, left ∘ leftIndex, right.orthonormal.comp _ rightIndex.injective,
    left.orthonormal.comp _ leftIndex.injective,
    fun i ↦ T.singularValues_pos_iff_lt_finrank_range.mpr i.isLt, ?_⟩
  intro x
  let term (j : Fin n) := inner ℝ (right j) x • T (right j)
  have discard : ∑ j ∈ Finset.univ.map rightIndex, term j = ∑ j, term j := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro j _ hj
    have hr : ¬ j.val < r := by
      intro hp
      exact hj (Finset.mem_map.mpr ⟨⟨j.val, hp⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    have hσ := T.singularValues_eq_zero_iff_le_finrank_range.mpr (Nat.le_of_not_gt hr)
    dsimp [term]
    rw [columns j]
    split_ifs <;> simp [hσ]
  conv_lhs => rw [← right.sum_repr' x]
  rw [map_sum]
  simp only [map_smul]
  change (∑ j, term j) = _
  rw [← discard, Finset.sum_map]
  apply Finset.sum_congr rfl
  intro i _
  change inner ℝ (right (rightIndex i)) x • T (right (rightIndex i)) =
    (T.singularValues i * inner ℝ (right (rightIndex i)) x) • left (leftIndex i)
  have hi : (rightIndex i).val < finrank ℝ F := i.isLt.trans_le r_le_m
  rw [columns (rightIndex i), dif_pos hi, smul_smul]
  congr 1
  exact mul_comm _ _

omit [FiniteDimensional ℝ E] in
private theorem norm_sq_eq_sum_basis_coordinates {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ E) (x : E) :
    ‖x‖ ^ 2 = ∑ i, (b.repr x i) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ← b.repr.inner_map_map x x, PiLp.inner_apply]
  simp [pow_two]

private theorem canonical_singular_basis_eigen (T : E →ₗ[ℝ] F)
    (i : Fin (finrank ℝ E)) :
    let b := T.isSymmetric_adjoint_comp_self.eigenvectorBasis (rfl : finrank ℝ E = _)
    (T.adjoint ∘ₗ T) (b i) = (T.singularValues i ^ 2) • b i := by
  intro b
  rw [T.sq_singularValues_fin rfl i]
  simp [b]

/-- In any ordered eigenbasis of the Gram operator, the output squared norm is the sum
of squared coordinates weighted by the squared singular values. -/
theorem norm_image_sq_in_singular_coordinates (T : E →ₗ[ℝ] F) {n : ℕ}
    (b : OrthonormalBasis (Fin n) ℝ E)
    (eigen : ∀ i, (T.adjoint ∘ₗ T) (b i) = (T.singularValues i ^ 2) • b i)
    (x : E) : ‖T x‖ ^ 2 = ∑ i : Fin n, (T.singularValues i) ^ 2 * (b.repr x i) ^ 2 := by
  calc
    ‖T x‖ ^ 2 = inner ℝ x ((T.adjoint ∘ₗ T) x) := by
      rw [← real_inner_self_eq_norm_sq, LinearMap.comp_apply, T.adjoint_inner_right]
    _ = inner ℝ x (∑ i : Fin n, (b.repr x i) • ((T.adjoint ∘ₗ T) (b i))) := by
      congr 1
      calc
        (T.adjoint ∘ₗ T) x = (T.adjoint ∘ₗ T) (∑ i, (b.repr x i) • b i) :=
          congrArg (T.adjoint ∘ₗ T) (b.sum_repr x).symm
        _ = _ := by simp only [map_sum, map_smul]
    _ = _ := by
      rw [inner_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [eigen, real_inner_smul_right, real_inner_smul_right,
        ← real_inner_comm x (b i), ← b.repr_apply_apply]
      ring

/-- The Euclidean operator norm is the first singular value. For a positive-dimensional
domain it is achieved on the first unit right singular vector. -/
theorem op_norm_eq_first_singular_value (T : E →ₗ[ℝ] F) (hn : 0 < finrank ℝ E) :
    ‖T.toContinuousLinearMap‖ = T.singularValues 0 ∧
      IsGreatest {a : ℝ | ∃ x : E, ‖x‖ = 1 ∧ ‖T x‖ = a} (T.singularValues 0) := by
  let e := T.isSymmetric_adjoint_comp_self.eigenvectorBasis (rfl : finrank ℝ E = _)
  have hσ : 0 ≤ T.singularValues 0 := T.singularValues_nonneg 0
  have bound (x : E) : ‖T x‖ ≤ T.singularValues 0 * ‖x‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hσ (norm_nonneg _))).mp
    rw [norm_image_sq_in_singular_coordinates T e (canonical_singular_basis_eigen T), mul_pow, norm_sq_eq_sum_basis_coordinates e,
      Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    have hs : (T.singularValues i) ^ 2 ≤ (T.singularValues 0) ^ 2 :=
      (sq_le_sq₀ (T.singularValues_nonneg i) hσ).mpr (T.singularValues_antitone (Nat.zero_le i))
    exact mul_le_mul_of_nonneg_right hs (sq_nonneg _)
  let first : Fin (finrank ℝ E) := ⟨0, hn⟩
  have hunit : ‖e first‖ = 1 := e.orthonormal.1 first
  have hfirst : ‖T (e first)‖ = T.singularValues 0 := by
    apply (sq_eq_sq₀ (norm_nonneg _) hσ).mp
    rw [← real_inner_self_eq_norm_sq, ← T.adjoint_inner_right, ← LinearMap.comp_apply]
    have hG : (T.adjoint ∘ₗ T) (e first) = (T.singularValues 0) ^ 2 • e first := by
      change _ = (T.singularValues first) ^ 2 • e first
      rw [T.sq_singularValues_fin rfl first]
      simp [e]
    rw [hG, real_inner_smul_right, real_inner_self_eq_norm_sq, hunit]
    ring
  refine ⟨le_antisymm (T.toContinuousLinearMap.opNorm_le_bound hσ bound) ?_, ?_⟩
  · have h := T.toContinuousLinearMap.le_opNorm (e first)
    change ‖T (e first)‖ ≤ ‖T.toContinuousLinearMap‖ * ‖e first‖ at h
    simpa [hfirst, hunit] using h
  · refine ⟨⟨e first, hunit, hfirst⟩, ?_⟩
    rintro a ⟨x, hx, rfl⟩
    simpa [hx] using bound x


/-- A competitor of rank at most `k` has error at least the `(k+1)`st singular value.
The witness is a unit vector from the first `k+1` right singular directions in its kernel. -/
theorem singular_value_le_low_rank_error (T B : E →ₗ[ℝ] F) (k : ℕ)
    (hk : k < finrank ℝ E) (hB : finrank ℝ B.range ≤ k) :
    T.singularValues k ≤ ‖(T - B).toContinuousLinearMap‖ := by
  let right := T.isSymmetric_adjoint_comp_self.eigenvectorBasis (rfl : finrank ℝ E = _)
  let prefixIndex : Fin (k + 1) → Fin (finrank ℝ E) := Fin.castLE hk
  let P := Submodule.span ℝ (Set.range (right ∘ prefixIndex))
  have independent : LinearIndependent ℝ (right ∘ prefixIndex) :=
    right.orthonormal.linearIndependent.comp _ (Fin.castLE_injective hk)
  have dimP : finrank ℝ P = k + 1 := by
    change finrank ℝ (Submodule.span ℝ (Set.range (right ∘ prefixIndex))) = k + 1
    rw [finrank_span_eq_card independent, Fintype.card_fin]
  let restricted := B.comp P.subtype
  have range_le : restricted.range ≤ B.range := by
    intro y hy
    obtain ⟨z, hz⟩ := LinearMap.mem_range.mp hy
    exact LinearMap.mem_range.mpr ⟨(z : E), hz⟩
  have dim_range_le : finrank ℝ restricted.range ≤ k :=
    (Submodule.finrank_mono range_le).trans hB
  have dim_ker : 0 < finrank ℝ restricted.ker := by
    have h := restricted.finrank_range_add_finrank_ker
    omega
  obtain ⟨z, hz⟩ := Module.finrank_pos_iff_exists_ne_zero.mp dim_ker
  let u : E := (z : P)
  have hu : u ≠ 0 := fun hz' ↦ hz (Subtype.ext (Subtype.ext hz'))
  have hBu : B u = 0 := LinearMap.mem_ker.mp z.prop
  let x := ‖u‖⁻¹ • u
  have unit : ‖x‖ = 1 := by
    change ‖‖u‖⁻¹ • u‖ = 1
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_nonneg (norm_nonneg u),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu)]
  have x_mem : x ∈ P := P.smul_mem _ (z : P).prop
  have hBx : B x = 0 := by
    change B (‖u‖⁻¹ • u) = 0
    rw [map_smul, hBu, smul_zero]
  have outside (i : Fin (finrank ℝ E)) (hi : k < i.val) : right.repr x i = 0 := by
    obtain ⟨c, hx⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp x_mem
    rw [← hx, right.repr_apply_apply, inner_sum]
    apply Finset.sum_eq_zero
    intro j _
    simp only [Function.comp_apply, real_inner_smul_right, orthonormal_iff_ite.mp right.orthonormal]
    have index_ne : i ≠ prefixIndex j := fun h ↦ by
      have := congrArg (fun a : Fin (finrank ℝ E) ↦ a.val) h
      have hlt := j.isLt
      change i.val = j.val at this
      omega
    rw [if_neg index_ne, mul_zero]
  have below_on_unit : T.singularValues k ≤ ‖T x‖ := by
    apply (sq_le_sq₀ (T.singularValues_nonneg k) (norm_nonneg _)).mp
    have hnorm := norm_sq_eq_sum_basis_coordinates right x
    rw [unit, one_pow] at hnorm
    conv_lhs => rw [← mul_one ((T.singularValues k) ^ 2), hnorm, Finset.mul_sum]
    rw [norm_image_sq_in_singular_coordinates T right (canonical_singular_basis_eigen T)]
    apply Finset.sum_le_sum
    intro i _
    by_cases hi : k < i.val
    · simp [outside i hi]
    · have hs : (T.singularValues k) ^ 2 ≤ (T.singularValues i) ^ 2 :=
        (sq_le_sq₀ (T.singularValues_nonneg k) (T.singularValues_nonneg i)).mpr
          (T.singularValues_antitone (Nat.le_of_not_gt hi))
      exact mul_le_mul_of_nonneg_right hs (sq_nonneg _)
  have hnorm := (T - B).toContinuousLinearMap.le_opNorm x
  have hbound : ‖T x‖ ≤ ‖(T - B).toContinuousLinearMap‖ := by
    change ‖(T - B) x‖ ≤ ‖(T - B).toContinuousLinearMap‖ * ‖x‖ at hnorm
    simpa [unit, LinearMap.sub_apply, hBx] using hnorm
  exact below_on_unit.trans hbound


omit [FiniteDimensional ℝ E] in
private noncomputable def singular_prefix_projection {n : ℕ}
    (b : OrthonormalBasis (Fin n) ℝ E) (k : ℕ) : E →ₗ[ℝ] E :=
  let cutoff : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    { toFun := fun x ↦ WithLp.toLp 2 (fun i ↦ if i.val < k then x i else 0)
      map_add' := by
        intro x y
        ext i
        change (if i.val < k then x i + y i else 0) =
          (if i.val < k then x i else 0) + (if i.val < k then y i else 0)
        split_ifs <;> simp
      map_smul' := by
        intro c x
        ext i
        change (if i.val < k then c * x i else 0) = c * (if i.val < k then x i else 0)
        split_ifs <;> simp }
  b.repr.symm.toLinearEquiv.toLinearMap.comp (cutoff.comp b.repr.toLinearEquiv.toLinearMap)

omit [FiniteDimensional ℝ E] in
private theorem singular_prefix_projection_repr {n : ℕ} (b : OrthonormalBasis (Fin n) ℝ E)
    (k : ℕ) (x : E) (i : Fin n) :
    b.repr (singular_prefix_projection b k x) i = if i.val < k then b.repr x i else 0 := by
  change (b.repr (b.repr.symm (WithLp.toLp 2 (fun j ↦ if j.val < k then b.repr x j else 0)))) i = _
  rw [LinearIsometryEquiv.apply_symm_apply]

omit [FiniteDimensional ℝ E] in
private theorem singular_prefix_projection_basis {n : ℕ} (b : OrthonormalBasis (Fin n) ℝ E)
    (k : ℕ) (i : Fin n) :
    singular_prefix_projection b k (b i) = if i.val < k then b i else 0 := by
  apply b.repr.injective
  ext j
  rw [singular_prefix_projection_repr]
  by_cases h : i = j
  · subst j
    by_cases hi : i.val < k <;> simp [hi]
  · by_cases hi : i.val < k <;> simp [hi, b.repr_self, h]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
/-- The rank-constrained truncation retains only the first `k` right basis
coordinates before applying the original map. -/
noncomputable def truncate_singular_map (T : E →ₗ[ℝ] F) {n : ℕ}
    (b : OrthonormalBasis (Fin n) ℝ E) (k : ℕ) : E →ₗ[ℝ] F :=
  T.comp (singular_prefix_projection b k)

private theorem singular_basis_image_inner (T : E →ₗ[ℝ] F) {n : ℕ}
    (b : OrthonormalBasis (Fin n) ℝ E)
    (eigen : ∀ i, (T.adjoint ∘ₗ T) (b i) = (T.singularValues i ^ 2) • b i)
    (i j : Fin n) :
    inner ℝ (T (b i)) (T (b j)) = T.singularValues j ^ 2 * (if i = j then 1 else 0) := by
  rw [← T.adjoint_inner_right (b i) (T (b j)), ← LinearMap.comp_apply, eigen,
    real_inner_smul_right, orthonormal_iff_ite.mp b.orthonormal]

private theorem singular_basis_image_norm (T : E →ₗ[ℝ] F) {n : ℕ}
    (b : OrthonormalBasis (Fin n) ℝ E)
    (eigen : ∀ i, (T.adjoint ∘ₗ T) (b i) = (T.singularValues i ^ 2) • b i)
    (i : Fin n) : ‖T (b i)‖ = T.singularValues i := by
  apply (sq_eq_sq₀ (norm_nonneg _) (T.singularValues_nonneg i)).mp
  rw [← real_inner_self_eq_norm_sq, singular_basis_image_inner T b eigen i i]
  simp

/-- The error of truncating an ordered singular expansion has Euclidean operator norm
equal to the first omitted singular value, with zero returned past the positive spectrum. -/
theorem op_norm_truncate_singular_map_error (T : E →ₗ[ℝ] F) {n : ℕ}
    (b : OrthonormalBasis (Fin n) ℝ E)
    (eigen : ∀ i, (T.adjoint ∘ₗ T) (b i) = (T.singularValues i ^ 2) • b i)
    (k : ℕ) :
    ‖(T - truncate_singular_map T b k).toContinuousLinearMap‖ = T.singularValues k := by
  have hσ : 0 ≤ T.singularValues k := T.singularValues_nonneg k
  have lower : T.singularValues k ≤ ‖(T - truncate_singular_map T b k).toContinuousLinearMap‖ := by
    by_cases hzero : T.singularValues k = 0
    · rw [hzero]
      exact norm_nonneg _
    · have hpos : k < finrank ℝ T.range := T.singularValues_pos_iff_lt_finrank_range.mp
        ((T.singularValues_pos_iff_ne_zero k).mpr hzero)
      have hn : finrank ℝ E = n := by rw [finrank_eq_card_basis b.toBasis, Fintype.card_fin]
      have hdim := T.finrank_range_add_finrank_ker
      let i : Fin n := ⟨k, by omega⟩
      have hunit : ‖b i‖ = 1 := b.orthonormal.1 i
      have h := (T - truncate_singular_map T b k).toContinuousLinearMap.le_opNorm (b i)
      change ‖T (b i) - T (singular_prefix_projection b k (b i))‖ ≤
        ‖(T - truncate_singular_map T b k).toContinuousLinearMap‖ * ‖b i‖ at h
      rw [singular_prefix_projection_basis, if_neg (Nat.lt_irrefl k), map_zero, sub_zero,
        singular_basis_image_norm T b eigen, hunit, mul_one] at h
      exact h
  refine le_antisymm
    ((T - truncate_singular_map T b k).toContinuousLinearMap.opNorm_le_bound hσ ?_) lower
  intro x
  change ‖T x - T (singular_prefix_projection b k x)‖ ≤ T.singularValues k * ‖x‖
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hσ (norm_nonneg _))).mp
  rw [← map_sub, norm_image_sq_in_singular_coordinates T b eigen, mul_pow,
    norm_sq_eq_sum_basis_coordinates b, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have coordinate :
      b.repr (x - singular_prefix_projection b k x) i =
        if i.val < k then 0 else b.repr x i := by
    rw [map_sub]
    change b.repr x i - b.repr (singular_prefix_projection b k x) i = _
    rw [singular_prefix_projection_repr]
    split_ifs <;> simp
  rw [coordinate]
  by_cases hi : i.val < k
  · rw [if_pos hi, zero_pow (by decide : 2 ≠ 0), mul_zero]
    positivity
  · rw [if_neg hi]
    have hs : T.singularValues i ^ 2 ≤ T.singularValues k ^ 2 :=
      (sq_le_sq₀ (T.singularValues_nonneg i) hσ).mpr
        (T.singularValues_antitone (Nat.le_of_not_gt hi))
    exact mul_le_mul_of_nonneg_right hs (sq_nonneg _)

/-- The rank of an ordered singular expansion truncated after `k` entries
is the smaller of `k` and the rank of the original map. -/
theorem rank_truncate_singular_map (T : E →ₗ[ℝ] F) {n : ℕ}
    (b : OrthonormalBasis (Fin n) ℝ E)
    (eigen : ∀ i, (T.adjoint ∘ₗ T) (b i) = (T.singularValues i ^ 2) • b i)
    (k : ℕ) :
    finrank ℝ (truncate_singular_map T b k).range = min k (finrank ℝ T.range) := by
  let r := finrank ℝ T.range
  have hn : finrank ℝ E = n := by rw [finrank_eq_card_basis b.toBasis, Fintype.card_fin]
  have r_le_n : r ≤ n := by
    have h := T.finrank_range_add_finrank_ker
    dsimp [r]
    omega
  let index : Fin (min k r) → Fin n := Fin.castLE ((min_le_right k r).trans r_le_n)
  let imageBasis (i : Fin (min k r)) : F := T (b (index i))
  have indexK (i : Fin (min k r)) : (index i).val < k := i.isLt.trans_le (min_le_left _ _)
  have indexR (i : Fin (min k r)) : (index i).val < r := i.isLt.trans_le (min_le_right _ _)
  have independent : LinearIndependent ℝ imageBasis := by
    apply linearIndependent_of_ne_zero_of_inner_eq_zero
    · intro i hz
      have hp : 0 < T.singularValues (index i) :=
        T.singularValues_pos_iff_lt_finrank_range.mpr (indexR i)
      have he := singular_basis_image_norm T b eigen (index i)
      change T (b (index i)) = 0 at hz
      rw [hz, norm_zero] at he
      exact hp.ne' he.symm
    · intro i j h
      have hij : index i ≠ index j := fun e ↦ h (Fin.ext (congrArg (fun j : Fin n ↦ j.val) e))
      simp [imageBasis, singular_basis_image_inner T b eigen, hij]
  have span_eq : (truncate_singular_map T b k).range = Submodule.span ℝ (Set.range imageBasis) := by
    apply le_antisymm
    · intro y hy
      obtain ⟨x, rfl⟩ := LinearMap.mem_range.mp hy
      change T (singular_prefix_projection b k x) ∈ _
      rw [← b.sum_repr (singular_prefix_projection b k x), map_sum]
      refine Submodule.sum_mem _ fun i _ ↦ ?_
      rw [map_smul, singular_prefix_projection_repr]
      by_cases hkeep : i.val < k
      · rw [if_pos hkeep]
        by_cases hr : i.val < r
        · let j : Fin (min k r) := ⟨i.val, lt_min hkeep hr⟩
          exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
        · have hσ := T.singularValues_eq_zero_iff_le_finrank_range.mpr (Nat.le_of_not_gt hr)
          have hz := norm_eq_zero.mp ((singular_basis_image_norm T b eigen i).trans hσ)
          rw [hz, smul_zero]
          exact Submodule.zero_mem _
      · rw [if_neg hkeep, zero_smul]
        exact Submodule.zero_mem _
    · rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      refine LinearMap.mem_range.mpr ⟨b (index j), ?_⟩
      change T (singular_prefix_projection b k (b (index j))) = T (b (index j))
      rw [singular_prefix_projection_basis, if_pos (indexK j)]
  rw [span_eq, finrank_span_eq_card independent, Fintype.card_fin]


/-- Count the singular values strictly above a given threshold. For nonnegative thresholds
every counted index is in the finite positive support. -/
noncomputable def numerical_rank (T : E →ₗ[ℝ] F) (τ : ℝ) : ℕ :=
  (T.singularValues.support.filter (fun i ↦ τ < T.singularValues i)).card

private theorem singular_values_filter_eq_range (T : E →ₗ[ℝ] F) {τ : ℝ} (hτ : 0 ≤ τ) :
    T.singularValues.support.filter (fun i ↦ τ < T.singularValues i) =
      Finset.range (numerical_rank T τ) := by
  let indices := T.singularValues.support.filter (fun i ↦ τ < T.singularValues i)
  have lower : IsLowerSet (indices : Set ℕ) := by
    intro i j hij hj
    have hs := (Finset.mem_filter.mp hj).2.trans_le (T.singularValues_antitone hij)
    exact Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr (hτ.trans_lt hs).ne', hs⟩
  obtain ⟨q, hq⟩ := lower.eq_univ_or_Iio.resolve_left
    (fun h ↦ Set.infinite_univ.not_finite (h ▸ Finset.finite_toSet _))
  rw [← Finset.coe_Iio, Finset.coe_inj, Nat.Iio_eq_range] at hq
  change indices = Finset.range indices.card
  rw [hq, Finset.card_range]

/-- Ordering means that the threshold selects exactly an initial segment. -/
theorem lt_singular_value_iff_index_lt_numerical_rank (T : E →ₗ[ℝ] F) {τ : ℝ}
    (hτ : 0 ≤ τ) (i : ℕ) : τ < T.singularValues i ↔ i < numerical_rank T τ := by
  rw [← Finset.mem_range, ← singular_values_filter_eq_range T hτ,
    Finset.mem_filter, Finsupp.mem_support_iff]
  exact ⟨fun h ↦ ⟨(hτ.trans_lt h).ne', h⟩, And.right⟩

/-- If `p` bounds the rank, counting only among the first `p` singular values
gives exactly the same numerical rank at any nonnegative threshold. -/
theorem numerical_rank_eq_count_in_length (T : E →ₗ[ℝ] F) {p : ℕ}
    (hp : finrank ℝ T.range ≤ p) {τ : ℝ} (hτ : 0 ≤ τ) :
    numerical_rank T τ = ((Finset.range p).filter (fun i ↦ τ < T.singularValues i)).card := by
  apply congrArg Finset.card
  ext i
  simp only [Finset.mem_filter, Finsupp.mem_support_iff, Finset.mem_range]
  exact ⟨fun h ↦ ⟨((T.singularValues_pos_iff_lt_finrank_range).mp (hτ.trans_lt h.2)).trans_le hp, h.2⟩,
    fun h ↦ ⟨(hτ.trans_lt h.2).ne', h.2⟩⟩

/-- At threshold zero, the numerical rank is the rank. -/
theorem numerical_rank_zero (T : E →ₗ[ℝ] F) : numerical_rank T 0 = finrank ℝ T.range := by
  rw [numerical_rank, Finset.filter_eq_self.mpr, T.card_support_singularValues]
  intro i hi
  exact (T.singularValues_pos_iff_ne_zero i).mpr (Finsupp.mem_support_iff.mp hi)

/-- The numerical rank is the least rank achievable at the given operator-norm
error tolerance. An ordered singular truncation attains it. -/
theorem is_least_rank_within_error (T : E →ₗ[ℝ] F) {τ : ℝ} (hτ : 0 ≤ τ) :
    IsLeast {r : ℕ | ∃ B : E →ₗ[ℝ] F,
      ‖(T - B).toContinuousLinearMap‖ ≤ τ ∧ finrank ℝ B.range = r} (numerical_rank T τ) := by
  let r := numerical_rank T τ
  have r_le_rank : r ≤ finrank ℝ T.range := by
    exact (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq T.card_support_singularValues
  let b := T.isSymmetric_adjoint_comp_self.eigenvectorBasis (rfl : finrank ℝ E = _)
  have hs : T.singularValues r ≤ τ := not_lt.mp
    (fun h ↦ (Nat.lt_irrefl r) ((lt_singular_value_iff_index_lt_numerical_rank T hτ r).mp h))
  refine ⟨⟨truncate_singular_map T b r, ?_, ?_⟩, ?_⟩
  · rw [op_norm_truncate_singular_map_error T b (canonical_singular_basis_eigen T)]
    exact hs
  · rw [rank_truncate_singular_map T b (canonical_singular_basis_eigen T), min_eq_left r_le_rank]
  · intro k hk
    obtain ⟨B, hError, hRank⟩ := hk
    by_contra! hkr
    have hdim := T.finrank_range_add_finrank_ker
    have hklt : k < finrank ℝ E := by omega
    have hbound := singular_value_le_low_rank_error T B k hklt hRank.le
    have hlarge := (lt_singular_value_iff_index_lt_numerical_rank T hτ k).mpr hkr
    exact (not_lt_of_ge (hbound.trans hError)) hlarge


/-- The ordered right basis of any full singular expansion is a Gram eigenbasis. -/
theorem gram_eigenbasis_of_singular_action (T : E →ₗ[ℝ] F) {m n : ℕ}
    (hm : finrank ℝ F = m) (right : OrthonormalBasis (Fin n) ℝ E)
    (left : OrthonormalBasis (Fin m) ℝ F)
    (columns : ∀ j : Fin n, T (right j) =
      if hj : j.val < m then T.singularValues j • left ⟨j.val, hj⟩ else 0)
    (j : Fin n) : (T.adjoint ∘ₗ T) (right j) = (T.singularValues j ^ 2) • right j := by
  have rank_le_m : finrank ℝ T.range ≤ m := hm ▸ T.range.finrank_le
  apply InnerProductSpace.ext_inner_left_basis right.toBasis
  intro i
  change inner ℝ (right i) ((T.adjoint ∘ₗ T) (right j)) =
    inner ℝ (right i) ((T.singularValues j ^ 2) • right j)
  rw [LinearMap.comp_apply, T.adjoint_inner_right, real_inner_smul_right]
  by_cases hj : j.val < m
  · by_cases h : i = j
    · subst i
      rw [columns j, dif_pos hj, real_inner_smul_left, real_inner_smul_right,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, left.orthonormal.1,
        right.orthonormal.1]
      ring
    · have hright := right.orthonormal.2 h
      rw [hright, mul_zero]
      by_cases hi : i.val < m
      · have hleft : (⟨i.val, hi⟩ : Fin m) ≠ ⟨j.val, hj⟩ :=
          fun e ↦ h (Fin.ext (congrArg (fun k : Fin m ↦ k.val) e))
        rw [columns i, columns j, dif_pos hi, dif_pos hj, real_inner_smul_left,
          real_inner_smul_right, left.orthonormal.2 hleft]
        simp
      · rw [columns i, dif_neg hi, inner_zero_left]
  · have hzero : T.singularValues j = 0 :=
      T.singularValues_eq_zero_iff_le_finrank_range.mpr (rank_le_m.trans (Nat.le_of_not_gt hj))
    rw [columns j, dif_neg hj, inner_zero_right, hzero]
    simp

/-- The kernel is exactly the span of the ordered right singular directions
at indices where the singular value vanishes, including the rectangular tail. -/
theorem kernel_eq_span_zero_singular_directions (T : E →ₗ[ℝ] F) {n : ℕ}
    (b : OrthonormalBasis (Fin n) ℝ E)
    (eigen : ∀ i, (T.adjoint ∘ₗ T) (b i) = (T.singularValues i ^ 2) • b i) :
    T.ker = Submodule.span ℝ (b '' {i : Fin n | finrank ℝ T.range ≤ i.val}) := by
  apply le_antisymm
  · intro x hx
    have hxzero := LinearMap.mem_ker.mp hx
    have energy : ∑ i : Fin n, T.singularValues i ^ 2 * (b.repr x i) ^ 2 = 0 := by
      rw [← norm_image_sq_in_singular_coordinates T b eigen, hxzero, norm_zero]
      simp
    have term_zero := (Finset.sum_eq_zero_iff_of_nonneg
      (fun (i : Fin n) (_ : i ∈ Finset.univ) ↦
        mul_nonneg (sq_nonneg (T.singularValues i)) (sq_nonneg (b.repr x i)))).mp energy
    rw [← b.sum_repr x]
    refine Submodule.sum_mem _ (fun i _ ↦ ?_)
    by_cases hi : i.val < finrank ℝ T.range
    · have hpos := T.singularValues_pos_iff_lt_finrank_range.mpr hi
      have hz : b.repr x i = 0 := eq_zero_of_pow_eq_zero
        ((mul_eq_zero.mp (term_zero i (Finset.mem_univ i))).resolve_left (pow_ne_zero _ hpos.ne'))
      rw [hz, zero_smul]
      exact Submodule.zero_mem _
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, Nat.le_of_not_gt hi, rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨i, hi, rfl⟩
    apply LinearMap.mem_ker.mpr
    apply norm_eq_zero.mp
    rw [singular_basis_image_norm T b eigen,
      T.singularValues_eq_zero_iff_le_finrank_range.mpr hi]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
/-- Truncation is the sum of the retained right coordinates times their images.
For a full singular expansion the image of the `i`th right basis vector is
`σᵢ uᵢ` when the output index exists, so this is the retained outer product sum. -/
theorem truncate_singular_map_apply (T : E →ₗ[ℝ] F) {n : ℕ}
    (b : OrthonormalBasis (Fin n) ℝ E) (k : ℕ) (x : E) :
    truncate_singular_map T b k x = ∑ i : Fin n,
      if i.val < k then (b.repr x i) • T (b i) else 0 := by
  change T (singular_prefix_projection b k x) = _
  rw [← b.sum_repr (singular_prefix_projection b k x), map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul, singular_prefix_projection_repr]
  split_ifs <;> simp


/-- If either defining vector vanishes, the rank-one construction is the zero map,
with zero singular sequence, zero range, and full kernel. -/
theorem rank_one_singular_data_of_eq_zero (a : F) (b : E) (h : a = 0 ∨ b = 0) :
    let T := (InnerProductSpace.rankOne ℝ a b).toLinearMap
    T.singularValues = 0 ∧ T.range = ⊥ ∧ T.ker = ⊤ := by
  intro T
  have hzero : T = 0 := by
    ext x
    change inner ℝ b x • a = 0
    rcases h with ha | hb
    · simp [ha]
    · simp [hb]
  simp [hzero]

/-- A nonzero real outer product has the stated range and kernel, one positive
singular value, and the prescribed normalized pair of singular vectors. -/
theorem rank_one_singular_data_of_ne_zero (a : F) (b : E) (ha : a ≠ 0) (hb : b ≠ 0) :
    let T := (InnerProductSpace.rankOne ℝ a b).toLinearMap
    let u := ‖a‖⁻¹ • a
    let v := ‖b‖⁻¹ • b
    T.range = Submodule.span ℝ {a} ∧ T.ker = (Submodule.span ℝ {b})ᗮ ∧
      (∀ i, T.singularValues i = if i = 0 then ‖a‖ * ‖b‖ else 0) ∧
      0 < T.singularValues 0 ∧ ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ T v = T.singularValues 0 • u := by
  intro T u v
  have range_eq : T.range = Submodule.span ℝ {a} := by
    ext y
    rw [LinearMap.mem_range, Submodule.mem_span_singleton]
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨inner ℝ b x, rfl⟩
    · rintro ⟨c, rfl⟩
      refine ⟨(c / inner ℝ b b) • b, ?_⟩
      change inner ℝ b ((c / inner ℝ b b) • b) • a = c • a
      rw [real_inner_smul_right]
      congr 1
      exact div_mul_cancel₀ _ (inner_self_ne_zero.mpr hb)
  have ker_eq : T.ker = (Submodule.span ℝ {b})ᗮ := by
    ext x
    rw [LinearMap.mem_ker, Submodule.mem_orthogonal]
    change inner ℝ b x • a = 0 ↔ ∀ y ∈ Submodule.span ℝ {b}, inner ℝ y x = 0
    constructor
    · intro hx y hy
      have h := (smul_eq_zero.mp hx).resolve_right ha
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy
      simp [real_inner_smul_left, h]
    · intro h
      simp [h b (Submodule.subset_span (by simp))]
  have dim_range : finrank ℝ T.range = 1 := by rw [range_eq, finrank_span_singleton ha]
  have dim_domain : 0 < finrank ℝ E := Module.finrank_pos_iff_exists_ne_zero.mpr ⟨b, hb⟩
  have norm_eq : T.singularValues 0 = ‖a‖ * ‖b‖ := by
    have hcont : T.toContinuousLinearMap = InnerProductSpace.rankOne ℝ a b := by ext x; rfl
    rw [← (op_norm_eq_first_singular_value T dim_domain).1, hcont,
      InnerProductSpace.norm_rankOne]
  have han : ‖a‖ ≠ 0 := norm_ne_zero_iff.mpr ha
  have hbn : ‖b‖ ≠ 0 := norm_ne_zero_iff.mpr hb
  refine ⟨range_eq, ker_eq, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    by_cases hi : i = 0
    · simpa [hi] using norm_eq
    · rw [if_neg hi, T.singularValues_eq_zero_iff_le_finrank_range.mpr]
      simpa [dim_range] using Nat.one_le_iff_ne_zero.mpr hi
  · rw [norm_eq]
    positivity
  · change ‖‖a‖⁻¹ • a‖ = 1
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_nonneg (norm_nonneg a), inv_mul_cancel₀ han]
  · change ‖‖b‖⁻¹ • b‖ = 1
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_nonneg (norm_nonneg b), inv_mul_cancel₀ hbn]
  · change inner ℝ b (‖b‖⁻¹ • b) • a = T.singularValues 0 • (‖a‖⁻¹ • a)
    rw [norm_eq, smul_smul, real_inner_smul_right, real_inner_self_eq_norm_sq]
    congr 1
    field_simp


/-- The unit norm maximizers lie exactly in the span of the right directions with
maximal singular value. This includes every unit vector when the map is zero. -/
theorem unit_norm_attains_operator_norm_iff (T : E →ₗ[ℝ] F) (hdim : 0 < finrank ℝ E)
    {n : ℕ} (b : OrthonormalBasis (Fin n) ℝ E)
    (eigen : ∀ i, (T.adjoint ∘ₗ T) (b i) = (T.singularValues i ^ 2) • b i)
    (x : E) (hx : ‖x‖ = 1) :
    ‖T x‖ = ‖T.toContinuousLinearMap‖ ↔
      x ∈ Submodule.span ℝ (b '' {i : Fin n | T.singularValues i = T.singularValues 0}) := by
  rw [(op_norm_eq_first_singular_value T hdim).1]
  let s₀ := T.singularValues 0
  let W := Submodule.span ℝ (b '' {i : Fin n | T.singularValues i = s₀})
  have h₀ : 0 ≤ s₀ := T.singularValues_nonneg 0
  have coefficients : ∑ i : Fin n, (b.repr x i) ^ 2 = 1 := by
    rw [← norm_sq_eq_sum_basis_coordinates b, hx, one_pow]
  have difference :
      ∑ i : Fin n, (s₀ ^ 2 - T.singularValues i ^ 2) * (b.repr x i) ^ 2 =
        s₀ ^ 2 - ‖T x‖ ^ 2 := by
    simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum,
      coefficients, mul_one, ← norm_image_sq_in_singular_coordinates T b eigen]
  have nonnegative (i : Fin n) :
      0 ≤ (s₀ ^ 2 - T.singularValues i ^ 2) * (b.repr x i) ^ 2 :=
    mul_nonneg (sub_nonneg.mpr ((sq_le_sq₀ (T.singularValues_nonneg i) h₀).mpr
      (T.singularValues_antitone (Nat.zero_le i)))) (sq_nonneg _)
  have coefficient_zero (i : Fin n) (hi : T.singularValues i < s₀)
      (h : ‖T x‖ = s₀) : b.repr x i = 0 := by
    have hsum : ∑ j : Fin n,
        (s₀ ^ 2 - T.singularValues j ^ 2) * (b.repr x j) ^ 2 = 0 := by
      rw [difference, h, sub_self]
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ nonnegative j)).mp hsum i
      (Finset.mem_univ i)
    have hdelta : 0 < s₀ ^ 2 - T.singularValues i ^ 2 :=
      sub_pos.mpr ((sq_lt_sq₀ (T.singularValues_nonneg i) h₀).mpr hi)
    exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hterm).resolve_left hdelta.ne')
  change ‖T x‖ = s₀ ↔ x ∈ W
  constructor
  · intro h
    rw [← b.sum_repr x]
    refine Submodule.sum_mem _ (fun i _ ↦ ?_)
    by_cases hi : T.singularValues i = s₀
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hi, rfl⟩)
    · have hi' := lt_of_le_of_ne (T.singularValues_antitone (Nat.zero_le i)) hi
      rw [coefficient_zero i hi' h, zero_smul]
      exact Submodule.zero_mem _
  · intro hW
    apply (sq_eq_sq₀ (norm_nonneg _) h₀).mp
    have sum_zero : ∑ i : Fin n, (s₀ ^ 2 - T.singularValues i ^ 2) * (b.repr x i) ^ 2 = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      by_cases hi : T.singularValues i = s₀
      · rw [hi, sub_self, zero_mul]
      · let L : E →ₗ[ℝ] ℝ := (innerSL ℝ (b i)).toLinearMap
        have span_le : W ≤ L.ker := Submodule.span_le.mpr (by
          rintro _ ⟨j, hj, rfl⟩
          have hij : i ≠ j := fun e ↦ hi (e ▸ hj)
          exact LinearMap.mem_ker.mpr (b.orthonormal.2 hij))
        have hz : inner ℝ (b i) x = 0 := LinearMap.mem_ker.mp (span_le hW)
        rw [b.repr_apply_apply, hz, zero_pow (by decide : 2 ≠ 0), mul_zero]
    rw [difference] at sum_zero
    exact (sub_eq_zero.mp sum_zero).symm

private theorem euclidean_norm_sq_three (x : EuclideanSpace ℝ (Fin 3)) :
    ‖x‖ ^ 2 = (x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2 := by
  simpa [Fin.sum_univ_three, EuclideanSpace.basisFun_repr] using
    norm_sq_eq_sum_basis_coordinates (EuclideanSpace.basisFun (Fin 3) ℝ) x

/-- The unit norm maximizers of the concrete singular matrix in the worked example
are exactly the unit vectors whose first two coordinates coincide. -/
theorem compressed_example_norm_maximizers :
    let B : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![1, 1, 0], ![0, 0, 2], ![1, 1, 0]]
    let T := B.toEuclideanLin
    ‖T.toContinuousLinearMap‖ = 2 ∧
      ∀ x : EuclideanSpace ℝ (Fin 3), ‖x‖ = 1 →
        (‖T x‖ = ‖T.toContinuousLinearMap‖ ↔ x 0 = x 1) := by
  intro B T
  have norm_formula (x : EuclideanSpace ℝ (Fin 3)) :
      ‖T x‖ ^ 2 = 2 * (x 0 + x 1) ^ 2 + 4 * (x 2) ^ 2 := by
    rw [euclidean_norm_sq_three]
    simp [T, B, Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_three,
      Matrix.cons_val_two]
    ring
  have deficit (x : EuclideanSpace ℝ (Fin 3)) :
      4 * ‖x‖ ^ 2 - ‖T x‖ ^ 2 = 2 * (x 0 - x 1) ^ 2 := by
    rw [euclidean_norm_sq_three, norm_formula]
    ring
  have upper (x : EuclideanSpace ℝ (Fin 3)) : ‖T x‖ ≤ 2 * ‖x‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    nlinarith [deficit x, sq_nonneg (x 0 - x 1)]
  let e₃ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 0, 1]
  have unit : ‖e₃‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [euclidean_norm_sq_three]
    norm_num [e₃, Matrix.cons_val_two]
  have image_norm : ‖T e₃‖ = 2 := by
    apply (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp
    rw [norm_formula]
    norm_num [e₃, Matrix.cons_val_two]
  have norm_eq : ‖T.toContinuousLinearMap‖ = 2 := by
    refine le_antisymm (T.toContinuousLinearMap.opNorm_le_bound (by norm_num) upper) ?_
    have h := T.toContinuousLinearMap.le_opNorm e₃
    change ‖T e₃‖ ≤ ‖T.toContinuousLinearMap‖ * ‖e₃‖ at h
    simpa [unit, image_norm] using h
  refine ⟨norm_eq, fun x hx ↦ ?_⟩
  rw [norm_eq]
  have hd := deficit x
  rw [hx] at hd
  constructor
  · intro hn
    rw [hn] at hd
    have hsq : (x 0 - x 1) ^ 2 = 0 := by linarith
    exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero hsq)
  · intro he
    apply (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp
    rw [he, sub_self] at hd
    linarith


/-- 边界反例：没有零奇异值，仍可能有核. The first two coordinates are preserved
isometrically, the finite singular-value list contains two ones, and the third axis
is the kernel. -/
theorem coordinate_projection_singular_data :
    let P : Matrix (Fin 2) (Fin 3) ℝ := Matrix.of ![![1, 0, 0], ![0, 1, 0]]
    let T := P.toEuclideanLin
    (∀ i : Fin 2, T.singularValues i = 1) ∧
      T.ker = Submodule.span ℝ {WithLp.toLp 2 ![0, 0, 1]} ∧ ¬ Function.Injective T := by
  intro P T
  have projection_apply (x : EuclideanSpace ℝ (Fin 3)) :
      T x = WithLp.toLp 2 ![x 0, x 1] := by
    ext i
    fin_cases i <;> simp [T, P, Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_three]
  have onto : Function.Surjective T := by
    intro y
    refine ⟨WithLp.toLp 2 ![y 0, y 1, 0], ?_⟩
    rw [projection_apply]
    ext i
    fin_cases i <;> rfl
  have rank_eq : finrank ℝ T.range = 2 := by
    rw [LinearMap.range_eq_top.mpr onto, finrank_top, finrank_euclideanSpace_fin]
  let G := T.adjoint ∘ₗ T
  have gram_apply (x : EuclideanSpace ℝ (Fin 3)) :
      G x = WithLp.toLp 2 ![x 0, x 1, 0] := by
    have transposed : T.adjoint = P.transpose.toEuclideanLin := by
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
      rfl
    change T.adjoint (T x) = _
    have htranspose : P.transpose = Matrix.of ![![1, 0], ![0, 1], ![0, 0]] := by
      ext i j
      fin_cases i <;> fin_cases j <;> rfl
    rw [transposed, htranspose, projection_apply]
    ext i
    fin_cases i <;> simp [Matrix.toLpLin_apply, Matrix.cons_val_two]
  have gram_idempotent (x : EuclideanSpace ℝ (Fin 3)) : G (G x) = G x := by
    rw [gram_apply (G x), gram_apply x]
    rfl
  have singular_values (i : Fin 2) : T.singularValues i = 1 := by
    have positive : 0 < T.singularValues i := T.singularValues_pos_iff_lt_finrank_range.mpr
      (rank_eq.symm ▸ i.isLt)
    let j : Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3))) :=
      ⟨i.val, i.isLt.trans_le (by rw [finrank_euclideanSpace_fin]; decide)⟩
    let e := T.isSymmetric_adjoint_comp_self.eigenvectorBasis (rfl : finrank ℝ _ = _)
    let v := e j
    have v_nonzero : v ≠ 0 := e.orthonormal.ne_zero j
    have eigen : G v = (T.singularValues i ^ 2) • v := canonical_singular_basis_eigen T j
    have h : (T.singularValues i ^ 2 * T.singularValues i ^ 2) • v =
        (T.singularValues i ^ 2) • v := by
      rw [← smul_smul, ← eigen, ← map_smul, ← eigen, gram_idempotent, eigen]
    have hscalar := smul_left_injective ℝ v_nonzero h
    have hprod : T.singularValues i ^ 2 * (T.singularValues i ^ 2 - 1) = 0 := by
      nlinarith
    have hsq : T.singularValues i ^ 2 = 1 := sub_eq_zero.mp
      ((mul_eq_zero.mp hprod).resolve_left (pow_ne_zero _ positive.ne'))
    exact (sq_eq_sq₀ positive.le zero_le_one).mp (by simpa using hsq)
  have kernel_eq : T.ker = Submodule.span ℝ {WithLp.toLp 2 ![0, 0, 1]} := by
    ext x
    rw [LinearMap.mem_ker, projection_apply, Submodule.mem_span_singleton]
    constructor
    · intro hx
      have h₀ : x 0 = 0 := congrArg (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0) hx
      have h₁ : x 1 = 0 := congrArg (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1) hx
      refine ⟨x 2, ?_⟩
      ext i
      fin_cases i <;> simp [h₀, h₁, Matrix.cons_val_two]
    · rintro ⟨c, rfl⟩
      ext i
      fin_cases i <;> simp
  refine ⟨singular_values, kernel_eq, ?_⟩
  intro hinj
  let tail : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 0, 1]
  have ht_mem : tail ∈ T.ker := by
    rw [kernel_eq]
    exact Submodule.subset_span (by simp [tail])
  have ht : T tail = 0 := LinearMap.mem_ker.mp ht_mem
  have hz : tail = 0 := hinj (ht.trans (map_zero T).symm)
  exact one_ne_zero (congrArg (fun y : EuclideanSpace ℝ (Fin 3) ↦ y 2) hz)


private theorem roots_charpoly_of_eigenbasis {n : ℕ} (G : E →ₗ[ℝ] E)
    (b : OrthonormalBasis (Fin n) ℝ E) (values : Fin n → ℝ)
    (eigen : ∀ i, G (b i) = values i • b i) :
    G.charpoly.roots = (List.ofFn values : Multiset ℝ) := by
  have hdiag : LinearMap.toMatrix b.toBasis b.toBasis G = Matrix.diagonal values := by
    ext i j
    rw [LinearMap.toMatrix_apply]
    change b.toBasis.repr (G (b j)) i = _
    have hself : b.toBasis.repr (b j) = Finsupp.single j 1 := b.toBasis.repr_self j
    rw [eigen, map_smul, Finsupp.smul_apply, hself]
    simp [Matrix.diagonal_apply, Finsupp.single_apply, eq_comm]
    split_ifs with e
    · subst i
      rfl
    · rfl
  rw [← LinearMap.charpoly_toMatrix G b.toBasis, hdiag, Matrix.charpoly_diagonal,
    Polynomial.roots_prod]
  · simp [Fin.univ_val_map]
  · simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]

/-- An explicitly supplied ordered Gram eigenbasis determines the library's
singular-value sequence on the full domain index set. -/
theorem singular_values_of_ordered_gram_eigenbasis (T : E →ₗ[ℝ] F)
    {n : ℕ} (b : OrthonormalBasis (Fin n) ℝ E) (values : Fin n → ℝ)
    (ordered : Antitone values)
    (eigen : ∀ i, (T.adjoint ∘ₗ T) (b i) = values i • b i) (i : Fin n) :
    T.singularValues i = √(values i) := by
  have hn : finrank ℝ E = n := by rw [finrank_eq_card_basis b.toBasis, Fintype.card_fin]
  let G := T.adjoint ∘ₗ T
  let symm := T.isSymmetric_adjoint_comp_self
  let canonical := symm.eigenvalues hn
  have canonical_eigen (j : Fin n) : G (symm.eigenvectorBasis hn j) =
      canonical j • symm.eigenvectorBasis hn j := by simp [G, canonical]
  have hRoots := (roots_charpoly_of_eigenbasis G (symm.eigenvectorBasis hn)
    canonical canonical_eigen).symm.trans (roots_charpoly_of_eigenbasis G b values eigen)
  have hPerm : List.Perm (List.ofFn canonical) (List.ofFn values) := Quotient.exact hRoots
  have hList := hPerm.eq_of_pairwise' (symm.eigenvalues_antitone hn).sortedGE_ofFn.pairwise
    ordered.sortedGE_ofFn.pairwise
  have hValues : canonical = values := List.ofFn_injective hList
  rw [T.singularValues_fin hn i]
  exact congrArg (fun f : Fin n → ℝ ↦ √(f i)) hValues



open scoped Matrix Matrix.Norms.L2Operator in
/-- 相近的矩阵可以有不同的精确秩. The two displayed diagonal matrices have different
ranks, agree at the specified strict threshold, and have distance exactly `ε`. -/
theorem close_diagonal_matrix_ranks (ε : ℝ) (hε : 0 < ε) (hε₁ : ε < 1) :
    let D (a : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, a]
    let T (a : ℝ) := (D a).toEuclideanLin
    (∀ i : Fin 2, (T ε).singularValues i = (![1, ε] : Fin 2 → ℝ) i ∧
      (T 0).singularValues i = (![1, 0] : Fin 2 → ℝ) i) ∧
    finrank ℝ (T ε).range = 2 ∧ finrank ℝ (T 0).range = 1 ∧
    numerical_rank (T ε) ε = 1 ∧ numerical_rank (T 0) ε = 1 ∧
    numerical_rank (T ε) (ε / 2) = 2 ∧ ‖D ε - D 0‖ = ε := by
  intro D T
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  let d (a : ℝ) : Fin 2 → ℝ := ![1, a]
  have hd (a : ℝ) (h₀ : 0 ≤ a) (h₁ : a ≤ 1) (i : Fin 2) :
      (T a).singularValues i = d a i := by
    have adjoint_eq : (T a).adjoint = T a := by
      calc
        (T a).adjoint = (D a).conjTranspose.toEuclideanLin :=
          (Matrix.toEuclideanLin_conjTranspose_eq_adjoint (D a)).symm
        _ = T a := by
          change (D a).conjTranspose.toEuclideanLin = (D a).toEuclideanLin
          rw [Matrix.conjTranspose_eq_transpose_of_trivial]
          simp [D]
    have coordinates (j : Fin 2) : T a (b j) = (d a j) • b j := by
      change (Matrix.diagonal (d a)).toEuclideanLin (b j) = _
      rw [Matrix.toLpLin_apply]
      change WithLp.toLp 2 ((Matrix.diagonal (d a)) *ᵥ (b j).ofLp) = _
      ext i
      change ((Matrix.diagonal (d a)) *ᵥ (b j).ofLp) i = _
      rw [Matrix.mulVec_diagonal]
      by_cases hij : i = j
      · subst i
        rfl
      · simp [b, EuclideanSpace.basisFun_apply, hij]
    have eigen (j : Fin 2) : ((T a).adjoint ∘ₗ T a) (b j) = (d a j ^ 2) • b j := by
      rw [LinearMap.comp_apply, adjoint_eq, coordinates, map_smul, coordinates, smul_smul, pow_two]
    have ordered : Antitone (fun j : Fin 2 ↦ (d a j) ^ 2) := by
      intro j k h
      fin_cases j <;> fin_cases k
      · exact le_rfl
      · exact (sq_le_sq₀ h₀ zero_le_one).mpr h₁
      · norm_num at h
      · exact le_rfl
    have nonnegative : 0 ≤ d a i := by fin_cases i <;> simp [d, h₀]
    rw [singular_values_of_ordered_gram_eigenbasis (T a) b _ ordered eigen, Real.sqrt_sq nonnegative]
  have hε₀ : (T ε).singularValues 0 = 1 := hd ε hε.le hε₁.le 0
  have hε₂ : (T ε).singularValues 1 = ε := hd ε hε.le hε₁.le 1
  have h₀₀ : (T 0).singularValues 0 = 1 := hd 0 le_rfl zero_le_one 0
  have h₀₂ : (T 0).singularValues 1 = 0 := hd 0 le_rfl zero_le_one 1
  have rε : finrank ℝ (T ε).range = 2 := by
    have hpos : 0 < (T ε).singularValues 1 := hε₂.symm ▸ hε
    have hl := (T ε).singularValues_pos_iff_lt_finrank_range.mp hpos
    have hu := (T ε).range.finrank_le
    rw [finrank_euclideanSpace_fin] at hu
    omega
  have r₀ : finrank ℝ (T 0).range = 1 := by
    have hpos : 0 < (T 0).singularValues 0 := h₀₀.symm ▸ zero_lt_one
    have hl := (T 0).singularValues_pos_iff_lt_finrank_range.mp hpos
    have hu := (T 0).singularValues_eq_zero_iff_le_finrank_range.mp h₀₂
    omega
  have qε : numerical_rank (T ε) ε = 1 := by
    have hl := (lt_singular_value_iff_index_lt_numerical_rank (T ε) hε.le 0).mp
      (by rwa [hε₀])
    have hu := not_congr (lt_singular_value_iff_index_lt_numerical_rank (T ε) hε.le 1) |>.mp
      (by rw [hε₂]; exact lt_irrefl _)
    omega
  have q₀ : numerical_rank (T 0) ε = 1 := by
    have hl := (lt_singular_value_iff_index_lt_numerical_rank (T 0) hε.le 0).mp
      (by rwa [h₀₀])
    have hu := not_congr (lt_singular_value_iff_index_lt_numerical_rank (T 0) hε.le 1) |>.mp
      (by rw [h₀₂]; exact not_lt.mpr hε.le)
    omega
  have qsmall : numerical_rank (T ε) (ε / 2) = 2 := by
    have hl := (lt_singular_value_iff_index_lt_numerical_rank (T ε)
      (by positivity : 0 ≤ ε / 2) 1).mp (by rw [hε₂]; linarith)
    have hu : numerical_rank (T ε) (ε / 2) ≤ 2 :=
      (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq
        ((T ε).card_support_singularValues.trans rε)
    omega
  refine ⟨fun i ↦ ⟨hd ε hε.le hε₁.le i, hd 0 le_rfl zero_le_one i⟩,
    rε, r₀, qε, q₀, qsmall, ?_⟩
  have diag_sub : D ε - D 0 = Matrix.diagonal (![0, ε] : Fin 2 → ℝ) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [D]
  rw [diag_sub, Matrix.l2_opNorm_diagonal]
  apply le_antisymm
  · apply (pi_norm_le_iff_of_nonneg hε.le).mpr
    intro i
    fin_cases i <;> simp [Real.norm_eq_abs, abs_of_nonneg hε.le, hε.le]
  · simpa [Real.norm_eq_abs, abs_of_nonneg hε.le] using
      (norm_le_pi_norm (![0, ε] : Fin 2 → ℝ) (1 : Fin 2))

end MathLibrary.LinearAlgebra.SingularValues
