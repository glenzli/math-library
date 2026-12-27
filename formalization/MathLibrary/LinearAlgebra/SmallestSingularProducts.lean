import MathLibrary.LinearAlgebra.SingularValueLogMajorization
import MathLibrary.LinearAlgebra.SingularValuePerturbation
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

namespace MathLibrary.LinearAlgebra

open Module Matrix InnerProductSpace SingularValuePerturbation
open scoped BigOperators InnerProductSpace Matrix

private theorem real_roots_of_orthonormal_eigenbasis {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    {n : ℕ} (G : E →ₗ[ℂ] E) (b : OrthonormalBasis (Fin n) ℂ E) (d : Fin n → ℝ)
    (heigen : ∀ i, G (b i) = (d i : ℂ) • b i) :
    G.charpoly.roots.map Complex.re = (List.ofFn d : Multiset ℝ) := by
  have hdiag : LinearMap.toMatrix b.toBasis b.toBasis G =
      Matrix.diagonal (fun i => (d i : ℂ)) := by
    ext i j
    rw [LinearMap.toMatrix_apply]
    change b.toBasis.repr (G (b j)) i = _
    have hSelf : b.toBasis.repr (b j) = Finsupp.single j 1 := b.toBasis.repr_self j
    rw [heigen, map_smul, Finsupp.smul_apply, hSelf]
    by_cases h : i = j
    · subst j
      simp
    · simp [h]
  rw [← LinearMap.charpoly_toMatrix G b.toBasis, hdiag, Matrix.charpoly_diagonal, Polynomial.roots_prod]
  · simp [Fin.univ_val_map, Function.comp_def]
  · simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]

private theorem singular_value_of_ordered_complex_gram_basis {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (T : E →ₗ[ℂ] E) {n : ℕ} (b : OrthonormalBasis (Fin n) ℂ E) (d : Fin n → ℝ)
    (horder : Antitone d)
    (heigen : ∀ i, (T.adjoint ∘ₗ T) (b i) = (d i : ℂ) • b i) (i : Fin n) :
    T.singularValues i = Real.sqrt (d i) := by
  have hn : finrank ℂ E = n := by rw [finrank_eq_card_basis b.toBasis, Fintype.card_fin]
  let G := T.adjoint ∘ₗ T
  let symm := T.isSymmetric_adjoint_comp_self
  let values := symm.eigenvalues hn
  have hCanonical (j : Fin n) :
      G (symm.eigenvectorBasis hn j) = (values j : ℂ) • symm.eigenvectorBasis hn j :=
    symm.apply_eigenvectorBasis hn j
  have hRoots := (real_roots_of_orthonormal_eigenbasis G (symm.eigenvectorBasis hn) values hCanonical).symm.trans
    (real_roots_of_orthonormal_eigenbasis G b d heigen)
  have hPerm : List.Perm (List.ofFn values) (List.ofFn d) := Quotient.exact hRoots
  have hSorted := hPerm.eq_of_pairwise' (symm.eigenvalues_antitone hn).sortedGE_ofFn.pairwise
    horder.sortedGE_ofFn.pairwise
  rw [T.singularValues_fin hn i]
  exact congrArg (fun f : Fin n → ℝ => Real.sqrt (f i)) (List.ofFn_injective hSorted)

private theorem euclidean_mul {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) :
    (A * B).toEuclideanLin = A.toEuclideanLin ∘ₗ B.toEuclideanLin :=
  Matrix.toLin_mul (EuclideanSpace.basisFun (Fin n) ℂ).toBasis
    (EuclideanSpace.basisFun (Fin n) ℂ).toBasis (EuclideanSpace.basisFun (Fin n) ℂ).toBasis A B

private theorem euclidean_one (n : ℕ) :
    (1 : Matrix (Fin n) (Fin n) ℂ).toEuclideanLin = LinearMap.id :=
  Matrix.toLin_one (EuclideanSpace.basisFun (Fin n) ℂ).toBasis

/-- On the full index set for an invertible complex square matrix, the ordered singular
values of its actual inverse are the reciprocal values in reverse order.
Math Workspace anchor: h-98e8d522502125d8 -/
theorem singular_value_matrix_inv_eq_inv_rev {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (hA : A.det ≠ 0) (i : Fin n) :
    A⁻¹.toEuclideanLin.singularValues i = (A.toEuclideanLin.singularValues i.rev)⁻¹ := by
  let T := A.toEuclideanLin
  let S := A⁻¹.toEuclideanLin
  have hUnit : IsUnit A.det := isUnit_iff_ne_zero.mpr hA
  have hST : S ∘ₗ T = LinearMap.id := by
    change A⁻¹.toEuclideanLin ∘ₗ A.toEuclideanLin = _
    rw [← euclidean_mul, Matrix.nonsing_inv_mul _ hUnit, euclidean_one]
  have hTS : T ∘ₗ S = LinearMap.id := by
    change A.toEuclideanLin ∘ₗ A⁻¹.toEuclideanLin = _
    rw [← euclidean_mul, Matrix.mul_nonsing_inv _ hUnit, euclidean_one]
  have hAdj : S.adjoint ∘ₗ T.adjoint = LinearMap.id := by
    rw [← LinearMap.adjoint_comp, hTS, LinearMap.adjoint_id]
  have hRange : T.range = ⊤ := LinearMap.range_eq_top.mpr fun y =>
    ⟨S y, LinearMap.congr_fun hTS y⟩
  have hFull : n ≤ finrank ℂ T.range := by
    rw [hRange, finrank_top, finrank_euclideanSpace_fin]
  let frame := canonical_leading_singular_frame T n hFull
  let s (j : Fin n) := T.singularValues j
  have hPos (j : Fin n) : 0 < s j := singular_value_pos_of_det_ne_zero hA j
  have hScalar (j : Fin n) : (s j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hPos j).ne'
  -- The actual inverse reverses the two equations for each positive singular pair.
  have hSLeft (j : Fin n) : S (frame.left j) = (s j : ℂ)⁻¹ • frame.right j := by
    apply (eq_inv_smul_iff₀ (hScalar j)).mpr
    have h := LinearMap.congr_fun hST (frame.right j)
    rwa [LinearMap.comp_apply, LinearMap.id_apply, frame.apply_right, map_smul] at h
  have hSAdjointRight (j : Fin n) : S.adjoint (frame.right j) = (s j : ℂ)⁻¹ • frame.left j := by
    apply (eq_inv_smul_iff₀ (hScalar j)).mpr
    have h := LinearMap.congr_fun hAdj (frame.left j)
    rwa [LinearMap.comp_apply, LinearMap.id_apply, frame.adjoint_apply_left, map_smul] at h
  let u (j : Fin n) := frame.left j.rev
  have hOrtho : Orthonormal ℂ u := frame.left_orthonormal.comp Fin.rev Fin.rev_injective
  have hSpan : Submodule.span ℂ (Set.range u) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_span_eq_card hOrtho.linearIndependent, finrank_euclideanSpace_fin, Fintype.card_fin]
  let basis := OrthonormalBasis.mk hOrtho hSpan.ge
  have hBasis (j : Fin n) : basis j = frame.left j.rev :=
    congrFun (OrthonormalBasis.coe_mk hOrtho hSpan.ge) j
  let d (j : Fin n) := ((s j.rev)⁻¹) ^ 2
  have hOrder : Antitone d := by
    intro j l hjl
    apply pow_le_pow_left₀ (inv_nonneg.mpr (hPos l.rev).le) _ 2
    exact inv_anti₀ (hPos j.rev) (T.singularValues_antitone (Fin.rev_le_rev.mpr hjl))
  have hEigen (j : Fin n) :
      (S.adjoint ∘ₗ S) (basis j) = (d j : ℂ) • basis j := by
    rw [hBasis, LinearMap.comp_apply, hSLeft, map_smul, hSAdjointRight, smul_smul]
    change _ = (((s j.rev)⁻¹ ^ 2 : ℝ) : ℂ) • frame.left j.rev
    rw [Complex.ofReal_pow, Complex.ofReal_inv, pow_two]
  change S.singularValues i = (s i.rev)⁻¹
  rw [singular_value_of_ordered_complex_gram_basis S basis d hOrder hEigen, Real.sqrt_sq_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (hPos i.rev).le)]

/-- The product of the last k entries of a square matrix's ordered singular spectrum. -/
noncomputable def smallest_singular_product {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (k : ℕ) : ℝ :=
  ∏ i ∈ Finset.Ico (n - k) n, A.toEuclideanLin.singularValues i

private theorem prod_fin_rev_eq_prod_Ico {n k : ℕ} (f : ℕ → ℝ) (hk : k ≤ n) :
    (∏ i : Fin k, f (Fin.castLE hk i).rev) = ∏ i ∈ Finset.Ico (n - k) n, f i := by
  by_cases hn : n = 0
  · subst n
    obtain rfl : k = 0 := Nat.eq_zero_of_le_zero hk
    simp
  · have hpred : n - 1 + 1 = n := by omega
    calc
      _ = ∏ i ∈ Finset.range k, f (n - 1 - i) := by
        rw [← Fin.prod_univ_eq_prod_range]
        refine Finset.prod_congr rfl fun i _ => ?_
        congr 1
        change n - (i.val + 1) = n - 1 - i.val
        omega
      _ = _ := by
        have h := Finset.prod_Ico_reflect f 0 (m := k) (n := n - 1) (by omega)
        simpa only [Nat.Ico_zero_eq_range, hpred, tsub_zero] using h

private theorem inv_prefix_product {n k : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.det ≠ 0) (hk : k ≤ n) :
    (∏ i : Fin k, A⁻¹.toEuclideanLin.singularValues i) = (smallest_singular_product A k)⁻¹ := by
  rw [smallest_singular_product, ← prod_fin_rev_eq_prod_Ico _ hk, ← Finset.prod_inv_distrib]
  exact Finset.prod_congr rfl fun i _ => singular_value_matrix_inv_eq_inv_rev A hA (Fin.castLE hk i)

private theorem smallest_singular_product_pos {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.det ≠ 0) (k : ℕ) : 0 < smallest_singular_product A k := by
  apply Finset.prod_pos
  intro i hi
  exact singular_value_pos_of_det_ne_zero hA ⟨i, (Finset.mem_Ico.mp hi).2⟩

/-- The product of the k smallest singular values of an invertible product is
at least the product of the two corresponding products.
Math Workspace anchor: h-98e8d522502125d8 -/
theorem smallest_singular_product_mul_ge {n k : ℕ} {A B : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.det ≠ 0) (hB : B.det ≠ 0) (hk : k ≤ n) :
    smallest_singular_product A k * smallest_singular_product B k ≤
      smallest_singular_product (A * B) k := by
  have hAB : (A * B).det ≠ 0 := by rw [Matrix.det_mul]; exact mul_ne_zero hA hB
  have hPrefix := ExteriorPowers.singular_value_prefix_product_mul_le B⁻¹ A⁻¹
    (hk.trans_eq (Fintype.card_fin n).symm)
  have hInv : (smallest_singular_product (A * B) k)⁻¹ ≤
      (smallest_singular_product A k * smallest_singular_product B k)⁻¹ := by
    simpa only [← Matrix.mul_inv_rev A B, inv_prefix_product hAB hk, inv_prefix_product hA hk,
      inv_prefix_product hB hk, _root_.mul_inv_rev] using hPrefix
  exact (inv_le_inv₀ (smallest_singular_product_pos hAB k)
    (mul_pos (smallest_singular_product_pos hA k) (smallest_singular_product_pos hB k))).mp hInv

private theorem smallest_singular_product_full_det {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    smallest_singular_product A n = ‖A.det‖ := by
  rw [smallest_singular_product, Nat.sub_self, Nat.Ico_zero_eq_range,
    ← Fin.prod_univ_eq_prod_range, full_singular_value_product_eq_norm_det]

/-- The full-length case is an equality by determinant multiplication.
Math Workspace anchor: h-98e8d522502125d8 -/
theorem smallest_singular_product_mul_full_eq {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) :
    smallest_singular_product (A * B) n =
      smallest_singular_product A n * smallest_singular_product B n := by
  simp only [smallest_singular_product_full_det, Matrix.det_mul, norm_mul]

/-- The smallest singular value itself is supermultiplicative for invertible matrices.
Math Workspace anchor: h-98e8d522502125d8 -/
theorem smallest_singular_value_mul_ge {n : ℕ} {A B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ}
    (hA : A.det ≠ 0) (hB : B.det ≠ 0) :
    A.toEuclideanLin.singularValues n * B.toEuclideanLin.singularValues n ≤
      (A * B).toEuclideanLin.singularValues n := by
  simpa only [smallest_singular_product, Nat.add_sub_cancel, Nat.Ico_succ_singleton, Finset.prod_singleton]
    using smallest_singular_product_mul_ge (k := 1) hA hB (Nat.succ_le_succ (Nat.zero_le n))

/-- The ratio of the largest to the smallest singular value on a nonempty square matrix.
It is the two-norm condition number on invertible matrices. -/
noncomputable def two_norm_condition_number {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) : ℝ :=
  A.toEuclideanLin.singularValues 0 / A.toEuclideanLin.singularValues n

/-- The two-norm condition number is submultiplicative for invertible matrices.
Math Workspace anchor: h-98e8d522502125d8 -/
theorem two_norm_condition_number_mul_le {n : ℕ} {A B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ}
    (hA : A.det ≠ 0) (hB : B.det ≠ 0) :
    two_norm_condition_number (A * B) ≤ two_norm_condition_number A * two_norm_condition_number B := by
  have hAB : (A * B).det ≠ 0 := by rw [Matrix.det_mul]; exact mul_ne_zero hA hB
  have hTop : (A * B).toEuclideanLin.singularValues 0 ≤
      A.toEuclideanLin.singularValues 0 * B.toEuclideanLin.singularValues 0 := by
    simpa only [Fin.prod_univ_one, Fin.val_zero] using
      ExteriorPowers.singular_value_prefix_product_mul_le A B (k := 1) (by simp)
  have hPosA : 0 < A.toEuclideanLin.singularValues n := singular_value_pos_of_det_ne_zero hA (Fin.last n)
  have hPosB : 0 < B.toEuclideanLin.singularValues n := singular_value_pos_of_det_ne_zero hB (Fin.last n)
  have hPosAB : 0 < (A * B).toEuclideanLin.singularValues n :=
    singular_value_pos_of_det_ne_zero hAB (Fin.last n)
  rw [two_norm_condition_number, two_norm_condition_number, two_norm_condition_number, div_mul_div_comm]
  calc
    _ ≤ (A.toEuclideanLin.singularValues 0 * B.toEuclideanLin.singularValues 0) /
        (A * B).toEuclideanLin.singularValues n := div_le_div_of_nonneg_right hTop hPosAB.le
    _ ≤ _ := div_le_div_of_nonneg_left (mul_nonneg
      (A.toEuclideanLin.singularValues_nonneg _) (B.toEuclideanLin.singularValues_nonneg _))
      (mul_pos hPosA hPosB) (smallest_singular_value_mul_ge hA hB)

end MathLibrary.LinearAlgebra
