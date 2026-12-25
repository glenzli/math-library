import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Module

namespace MathLibrary.LinearAlgebra

open Matrix Module Polynomial
open scoped BigOperators InnerProductSpace Matrix

section OrthogonalCompression

variable {K V α β : Type*} [RCLike K] [NormedAddCommGroup V] [InnerProductSpace K V]
  [Fintype α] [Fintype β]

private noncomputable def splitOrthonormalBasis (S : Submodule K V) [S.HasOrthogonalProjection]
    (b : OrthonormalBasis α K S) (c : OrthonormalBasis β K Sᗮ) : OrthonormalBasis (α ⊕ β) K V :=
  (b.prod c).map S.orthogonalDecomposition.symm

@[simp] private theorem splitOrthonormalBasis_inl (S : Submodule K V) [S.HasOrthogonalProjection]
    (b : OrthonormalBasis α K S) (c : OrthonormalBasis β K Sᗮ) (i : α) :
    splitOrthonormalBasis S b c (.inl i) = b i := by
  simp [splitOrthonormalBasis]

@[simp] private theorem splitOrthonormalBasis_inr (S : Submodule K V) [S.HasOrthogonalProjection]
    (b : OrthonormalBasis α K S) (c : OrthonormalBasis β K Sᗮ) (i : β) :
    splitOrthonormalBasis S b c (.inr i) = c i := by
  simp [splitOrthonormalBasis]

private noncomputable def orthogonalCompression (T : End K V) (S : Submodule K V)
    [S.HasOrthogonalProjection] [Sᗮ.HasOrthogonalProjection] : End K Sᗮ :=
  Sᗮ.orthogonalProjection.toLinearMap.comp (T.comp Sᗮ.subtype)

private theorem toMatrix_orthogonal_split [FiniteDimensional K V] [DecidableEq α] [DecidableEq β]
    (T : End K V) (S : Submodule K V) [S.HasOrthogonalProjection] [Sᗮ.HasOrthogonalProjection]
    (hS : ∀ x ∈ S, T x ∈ S) (b : OrthonormalBasis α K S) (c : OrthonormalBasis β K Sᗮ) :
    LinearMap.toMatrixOrthonormal (splitOrthonormalBasis S b c) T =
      Matrix.fromBlocks (LinearMap.toMatrixOrthonormal b (T.restrict hS))
        (fun i j => ⟪(b i : V), T (c j)⟫_K) 0 (LinearMap.toMatrixOrthonormal c (orthogonalCompression T S)) := by
  ext i j
  rw [LinearMap.toMatrixOrthonormal_apply_apply]
  rcases i with i | i <;> rcases j with j | j
  · rw [splitOrthonormalBasis_inl, splitOrthonormalBasis_inl, fromBlocks_apply₁₁,
      LinearMap.toMatrixOrthonormal_apply_apply]
    rfl
  · simp
  · simp only [splitOrthonormalBasis_inl, splitOrthonormalBasis_inr, fromBlocks_apply₂₁, zero_apply]
    exact S.inner_left_of_mem_orthogonal (hS _ (b j).property) (c i).property
  · rw [splitOrthonormalBasis_inr, splitOrthonormalBasis_inr, fromBlocks_apply₂₂,
      LinearMap.toMatrixOrthonormal_apply_apply]
    exact (Sᗮ.inner_orthogonalProjection_eq_of_mem_left (c i) (T (c j))).symm

private theorem charpoly_orthogonal_split [FiniteDimensional K V] (T : End K V)
    (S : Submodule K V) (hS : ∀ x ∈ S, T x ∈ S) :
    T.charpoly = (T.restrict hS).charpoly * (orthogonalCompression T S).charpoly := by
  classical
  let b := stdOrthonormalBasis K S
  let c := stdOrthonormalBasis K Sᗮ
  rw [← LinearMap.charpoly_toMatrix T (splitOrthonormalBasis S b c).toBasis]
  change (LinearMap.toMatrixOrthonormal (splitOrthonormalBasis S b c) T).charpoly = _
  rw [toMatrix_orthogonal_split T S hS b c, Matrix.charpoly_fromBlocks_zero₂₁]
  exact congrArg₂ (· * ·) (LinearMap.charpoly_toMatrix (T.restrict hS) b.toBasis)
    (LinearMap.charpoly_toMatrix (orthogonalCompression T S) c.toBasis)

private theorem toMatrix_orthonormal_change [FiniteDimensional K V] [DecidableEq α]
    (b c : OrthonormalBasis α K V) (T : End K V) :
    let Q := b.toBasis.toMatrix c
    LinearMap.toMatrixOrthonormal c T = Qᴴ * LinearMap.toMatrixOrthonormal b T * Q := by
  intro Q
  have h_inverse : c.toBasis.toMatrix b = Qᴴ := by
    ext i j
    change c.repr (b j) i = star (b.repr (c i) j)
    rw [OrthonormalBasis.repr_apply_apply, OrthonormalBasis.repr_apply_apply]
    exact (inner_conj_symm (c i) (b j)).symm
  change LinearMap.toMatrix c.toBasis c.toBasis T = Qᴴ * LinearMap.toMatrix b.toBasis b.toBasis T * Q
  rw [← h_inverse]
  change LinearMap.toMatrix c.toBasis c.toBasis T =
    c.toBasis.toMatrix b * LinearMap.toMatrix b.toBasis b.toBasis T * b.toBasis.toMatrix c
  exact (basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix
    c.toBasis b.toBasis c.toBasis b.toBasis T).symm

private theorem restrict_span_singleton_eq_smul_one (T : End K V) (x : V) (μ : K)
    (hx : T x = μ • x) : ∃ hS : ∀ v ∈ K ∙ x, T v ∈ K ∙ x, T.restrict hS = μ • (1 : End K (K ∙ x)) := by
  have h (v : V) (hv : v ∈ K ∙ x) : T v = μ • v := by
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hv
    rw [map_smul, hx, smul_comm]
  let hS : ∀ v ∈ K ∙ x, T v ∈ K ∙ x := fun v hv => (h v hv).symm ▸ (K ∙ x).smul_mem μ hv
  refine ⟨hS, ?_⟩
  ext v
  exact h v v.property

private theorem charpoly_scalar_on_line (S : Submodule K V) [FiniteDimensional K S]
    (hS : finrank K S = 1) (μ : K) : (μ • (1 : End K S)).charpoly = X - C μ := by
  let b := (stdOrthonormalBasis K S).reindex (finCongr hS)
  rw [← LinearMap.charpoly_toMatrix (μ • (1 : End K S)) b.toBasis]
  change (LinearMap.toMatrixOrthonormal b (μ • (1 : End K S))).charpoly = _
  rw [map_smul, map_one]
  have h : μ • (1 : Matrix (Fin 1) (Fin 1) K) = Matrix.diagonal (fun _ => μ) := by
    ext i j
    simp [Matrix.smul_apply, Matrix.one_apply, Matrix.diagonal_apply]
  rw [h, Matrix.charpoly_diagonal, Fin.prod_univ_one]

end OrthogonalCompression

section ComplexSchur

universe u

private def prependFinEquiv (n : ℕ) : Fin 1 ⊕ Fin n ≃ Fin (n + 1) :=
  finSumFinEquiv.trans (finCongr (Nat.add_comm 1 n))

@[simp] private theorem prependFinEquiv_inl (n : ℕ) (i : Fin 1) : prependFinEquiv n (.inl i) = 0 := by
  apply Fin.ext
  simp [prependFinEquiv, Subsingleton.elim i 0]

@[simp] private theorem prependFinEquiv_inr (n : ℕ) (i : Fin n) : prependFinEquiv n (.inr i) = i.succ := by
  apply Fin.ext
  simp [prependFinEquiv]

private theorem ordered_complex_schur_basis (n : ℕ) :
    ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V],
      finrank ℂ V = n → ∀ (T : End ℂ V) (μ : Fin n → ℂ),
      T.charpoly = ∏ i, (X - C (μ i)) →
      ∃ b : OrthonormalBasis (Fin n) ℂ V, (LinearMap.toMatrixOrthonormal b T).BlockTriangular id ∧
        ∀ i, LinearMap.toMatrixOrthonormal b T i i = μ i := by
  induction n with
  | zero =>
    intro V _ _ _ hn T μ _
    let b := (stdOrthonormalBasis ℂ V).reindex (finCongr hn)
    exact ⟨b, fun _ i _ => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | succ n ih =>
    intro V _ _ _ hn T μ h_poly
    classical
    have h_root : T.charpoly.IsRoot (μ 0) := by
      rw [h_poly, Fin.prod_univ_succ]
      simp [Polynomial.IsRoot]
    obtain ⟨x, hx⟩ := ((End.hasEigenvalue_iff_isRoot_charpoly T (μ 0)).mpr h_root).exists_hasEigenvector
    let S := ℂ ∙ x
    obtain ⟨hS, h_scalar⟩ := restrict_span_singleton_eq_smul_one T x (μ 0) hx.apply_eq_smul
    have h_finS : finrank ℂ S = 1 := finrank_span_singleton hx.2
    have h_finW : finrank ℂ Sᗮ = n := by
      have h := S.finrank_add_finrank_orthogonal
      omega
    let W := orthogonalCompression T S
    have h_polyW : W.charpoly = ∏ i : Fin n, (X - C (μ i.succ)) := by
      have h := charpoly_orthogonal_split T S hS
      rw [h_scalar, charpoly_scalar_on_line S h_finS, h_poly, Fin.prod_univ_succ] at h
      exact mul_left_cancel₀ (X_sub_C_ne_zero (μ 0)) h.symm
    obtain ⟨c, h_c, h_diag⟩ := ih h_finW W (fun i => μ i.succ) h_polyW
    let a := (stdOrthonormalBasis ℂ S).reindex (finCongr h_finS)
    let d := splitOrthonormalBasis S a c
    let b := d.reindex (prependFinEquiv n)
    have h_m := toMatrix_orthogonal_split T S hS a c
    have h_read (i j : Fin 1 ⊕ Fin n) :
        LinearMap.toMatrixOrthonormal b T (prependFinEquiv n i) (prependFinEquiv n j) =
          (Matrix.fromBlocks (LinearMap.toMatrixOrthonormal a (T.restrict hS))
            (fun i j => ⟪(a i : V), T (c j)⟫_ℂ) 0 (LinearMap.toMatrixOrthonormal c W)) i j := by
      change LinearMap.toMatrixOrthonormal (d.reindex (prependFinEquiv n)) T _ _ = _
      rw [LinearMap.toMatrixOrthonormal_reindex]
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply]
      exact congrFun (congrFun h_m i) j
    have h_first : LinearMap.toMatrixOrthonormal a (T.restrict hS) = μ 0 • 1 := by
      rw [h_scalar, map_smul, map_one]
    refine ⟨b, ?_, ?_⟩
    · intro i j h
      induction i using Fin.cases with
      | zero =>
        have hj : j.val < 0 := h
        omega
      | succ i =>
        induction j using Fin.cases with
        | zero =>
          have hh := h_read (.inr i) (.inl 0)
          simpa using hh
        | succ j =>
          have hh := h_read (.inr i) (.inr j)
          simp only [prependFinEquiv_inr, Matrix.fromBlocks_apply₂₂] at hh
          rw [h_c (show j < i by simpa using h)] at hh
          exact hh
    · intro i
      induction i using Fin.cases with
      | zero =>
        have hh := h_read (.inl 0) (.inl 0)
        simpa [h_first, Matrix.smul_apply] using hh
      | succ i =>
        have hh := h_read (.inr i) (.inr i)
        simp only [prependFinEquiv_inr, Matrix.fromBlocks_apply₂₂] at hh
        rw [h_diag] at hh
        exact hh

/-- 复 Schur 三角化. Every prescribed ordering of the characteristic roots, including their
  multiplicities, is the diagonal of a unitary triangularization. -/
theorem ordered_complex_schur {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (μ : Fin n → ℂ)
    (h_poly : A.charpoly = ∏ i, (X - C (μ i))) :
    ∃ Q T : Matrix (Fin n) (Fin n) ℂ, Q ∈ Matrix.unitaryGroup (Fin n) ℂ ∧
      A = Q * T * Qᴴ ∧ T = Qᴴ * A * Q ∧ T.BlockTriangular id ∧ ∀ i, T i i = μ i := by
  classical
  let a := EuclideanSpace.basisFun (ι := Fin n) ℂ
  let F := (LinearMap.toMatrixOrthonormal a).symm A
  have hA : LinearMap.toMatrixOrthonormal a F = A := (LinearMap.toMatrixOrthonormal a).apply_symm_apply A
  have hF : F.charpoly = A.charpoly := by
    rw [← LinearMap.charpoly_toMatrix F a.toBasis]
    exact congrArg Matrix.charpoly hA
  obtain ⟨b, h_tri, h_diag⟩ := ordered_complex_schur_basis n (V := EuclideanSpace ℂ (Fin n)) (by simp)
    F μ (hF.trans h_poly)
  let Q := a.toBasis.toMatrix b
  let T := LinearMap.toMatrixOrthonormal b F
  have h_change : T = Qᴴ * A * Q := by
    rw [← hA]
    exact toMatrix_orthonormal_change a b F
  refine ⟨Q, T, a.toMatrix_orthonormalBasis_mem_unitary b, ?_, h_change, h_tri, h_diag⟩
  have hQ : Q * Qᴴ = 1 := a.toMatrix_orthonormalBasis_self_mul_conjTranspose b
  rw [h_change]
  calc
    A = (Q * Qᴴ) * A * (Q * Qᴴ) := by rw [hQ, one_mul, mul_one]
    _ = Q * (Qᴴ * A * Q) * Qᴴ := by noncomm_ring

end ComplexSchur

section NormalMatrices

open scoped Matrix.Norms.Frobenius

variable {n : ℕ}

private theorem charpoly_eq_product_complex_roots (A : Matrix (Fin n) (Fin n) ℂ) :
    ∃ μ : Fin n → ℂ, A.charpoly = ∏ i, (X - C (μ i)) := by
  classical
  have hs : A.charpoly.Splits := IsAlgClosed.splits _
  let l := A.charpoly.roots.toList
  have hl : l.length = n := by
    rw [Multiset.length_toList, ← hs.natDegree_eq_card_roots, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  let e := finCongr hl
  refine ⟨fun i => l.get (e.symm i), ?_⟩
  calc
    A.charpoly = (A.charpoly.roots.map fun z => X - C z).prod := hs.eq_prod_roots_of_monic A.charpoly_monic
    _ = (l.map fun z => X - C z).prod := (Multiset.prod_map_toList _ _).symm
    _ = ∏ i : Fin l.length, (X - C (l.get i)) := by
      rw [← List.ofFn_getElem_eq_map, Fin.prod_ofFn]
      rfl
    _ = ∏ i : Fin n, (X - C (l.get (e.symm i))) := by
      exact (e.symm.prod_comp (fun i => X - C (l.get i))).symm

/-- Every complex matrix has a unitary Schur form, including the empty matrix. -/
theorem complex_schur {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    ∃ Q T : Matrix (Fin n) (Fin n) ℂ, Q ∈ Matrix.unitaryGroup (Fin n) ℂ ∧
      A = Q * T * Qᴴ ∧ T = Qᴴ * A * Q ∧ T.BlockTriangular id ∧
      A.charpoly = ∏ i, (X - C (T i i)) := by
  classical
  obtain ⟨μ, hμ⟩ := charpoly_eq_product_complex_roots A
  obtain ⟨Q, T, hQ, hA, hT, htri, hdiag⟩ := ordered_complex_schur A μ hμ
  exact ⟨Q, T, hQ, hA, hT, htri, hμ.trans (by simp only [hdiag])⟩

private theorem norm_sq_Re_conj_mul (z : ℂ) : (star z * z).re = ‖z‖ ^ 2 := by
  rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

private theorem norm_sq_Re_mul_conj (z : ℂ) : (z * star z).re = ‖z‖ ^ 2 :=
  (congrArg Complex.re (mul_comm z (star z))).trans (norm_sq_Re_conj_mul z)

/-- The squared Frobenius norm is the sum of squared entry norms and the trace of `Aᴴ*A`. -/
theorem complex_frobenius_sq (A : Matrix (Fin n) (Fin n) ℂ) :
    ‖A‖ ^ 2 = ∑ i, ∑ j, ‖A i j‖ ^ 2 ∧ Matrix.trace (Aᴴ * A) = ((‖A‖ ^ 2 : ℝ) : ℂ) := by
  have h_sq : ‖A‖ ^ 2 = ∑ i, ∑ j, ‖A i j‖ ^ 2 := by
    rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
    simp_rw [Real.rpow_two]
    exact Real.sq_sqrt (by positivity)
  refine ⟨h_sq, ?_⟩
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply, h_sq, Complex.ofReal_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]

private theorem adjoint_products_of_conj (A Q : Matrix (Fin n) (Fin n) ℂ) (hQ : Q * Qᴴ = 1) :
    let T := Qᴴ * A * Q
    Tᴴ * T = Qᴴ * (Aᴴ * A) * Q ∧ T * Tᴴ = Qᴴ * (A * Aᴴ) * Q := by
  intro T
  have h_star : Tᴴ = Qᴴ * Aᴴ * Q := by simp [T, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  have h_mul (X Y : Matrix (Fin n) (Fin n) ℂ) :
      (Qᴴ * X * Q) * (Qᴴ * Y * Q) = Qᴴ * (X * Y) * Q := by
    calc
      _ = Qᴴ * X * (Q * Qᴴ) * Y * Q := by noncomm_ring
      _ = _ := by rw [hQ, mul_one, Matrix.mul_assoc (Qᴴ * X) Y Q, Matrix.mul_assoc Qᴴ X (Y * Q),
        ← Matrix.mul_assoc X Y Q, ← Matrix.mul_assoc Qᴴ (X * Y) Q]
  rw [h_star, show T = Qᴴ * A * Q by rfl, h_mul, h_mul]
  exact ⟨rfl, rfl⟩

private theorem adjoint_products_eq_conj (A Q : Matrix (Fin n) (Fin n) ℂ) (hQ : Q * Qᴴ = 1)
    (hnormal : Aᴴ * A = A * Aᴴ) :
    (Qᴴ * A * Q)ᴴ * (Qᴴ * A * Q) = (Qᴴ * A * Q) * (Qᴴ * A * Q)ᴴ := by
  have h := adjoint_products_of_conj A Q hQ
  rw [h.1, h.2, hnormal]

/-- Frobenius length is invariant under unitary similarity. -/
theorem complex_frobenius_sq_unitary_conj (A Q : Matrix (Fin n) (Fin n) ℂ)
    (hQ : Q ∈ Matrix.unitaryGroup (Fin n) ℂ) : ‖Qᴴ * A * Q‖ ^ 2 = ‖A‖ ^ 2 := by
  have hQQ : Q * Qᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hQ
  apply Complex.ofReal_injective
  rw [← (complex_frobenius_sq _).2, ← (complex_frobenius_sq A).2, (adjoint_products_of_conj A Q hQQ).1]
  rw [Matrix.trace_mul_comm (Qᴴ * (Aᴴ * A)) Q, ← mul_assoc, hQQ, one_mul]

private theorem diagonal_of_normal_triangular (T : Matrix (Fin n) (Fin n) ℂ)
    (htri : T.BlockTriangular id) (hnormal : Tᴴ * T = T * Tᴴ) : T = Matrix.diagonal T.diag := by
  classical
  let w : Fin n → Fin n → ℝ := fun i j => ‖T i j‖ ^ 2
  let g : Fin n → ℝ := fun i => (i.val : ℝ)
  have h_rows (i : Fin n) : (∑ j, w i j) = ∑ j, w j i := by
    have h := congrArg (fun A : Matrix (Fin n) (Fin n) ℂ => (A i i).re) hnormal.symm
    simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum,
      norm_sq_Re_mul_conj, norm_sq_Re_conj_mul, w] using h
  have h_sum : (∑ i, ∑ j, (g j - g i) * w i j) = 0 := by
    simp_rw [sub_mul, Finset.sum_sub_distrib]
    apply sub_eq_zero.mpr
    rw [Finset.sum_comm (f := fun i j => g j * w i j)]
    simp_rw [← Finset.mul_sum, h_rows]
  have h_nonneg (i j : Fin n) : 0 ≤ (g j - g i) * w i j := by
    by_cases hij : i ≤ j
    · apply mul_nonneg _ (sq_nonneg _)
      apply sub_nonneg.mpr
      change (i.val : ℝ) ≤ (j.val : ℝ)
      exact_mod_cast (show i.val ≤ j.val from hij)
    · simp [w, htri (show j < i from lt_of_not_ge hij)]
  ext i j
  by_cases hij : i = j
  · simp [hij]
  · rw [Matrix.diagonal_apply_ne _ hij]
    by_cases hlt : i < j
    · have h_le : (g j - g i) * w i j ≤ ∑ i, ∑ j, (g j - g i) * w i j := by
        exact (Finset.single_le_sum (fun j _ => h_nonneg i j) (Finset.mem_univ j)).trans
          (Finset.single_le_sum (fun i _ => Finset.sum_nonneg fun j _ => h_nonneg i j) (Finset.mem_univ i))
      have h_zero : (g j - g i) * w i j = 0 := le_antisymm (h_sum ▸ h_le) (h_nonneg i j)
      have h_pos : 0 < g j - g i := by
        apply sub_pos.mpr
        change (i.val : ℝ) < (j.val : ℝ)
        exact_mod_cast (show i.val < j.val from hlt)
      have hz : w i j = 0 := (mul_eq_zero.mp h_zero).resolve_left (ne_of_gt h_pos)
      exact norm_eq_zero.mp (eq_zero_of_pow_eq_zero hz)
    · exact htri (lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm hij))

private theorem diagonal_adjoint_products_eq (v : Fin n → ℂ) :
    (Matrix.diagonal v)ᴴ * Matrix.diagonal v = Matrix.diagonal v * (Matrix.diagonal v)ᴴ := by
  rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  exact mul_comm _ _

/-- 正规矩阵的酉谱定理. A complex matrix is normal exactly when it is unitarily diagonalizable. -/
theorem complex_normal_iff_unitarily_diagonalizable (A : Matrix (Fin n) (Fin n) ℂ) :
    Aᴴ * A = A * Aᴴ ↔ ∃ (Q : Matrix (Fin n) (Fin n) ℂ) (μ : Fin n → ℂ),
      Q ∈ Matrix.unitaryGroup (Fin n) ℂ ∧ A = Q * Matrix.diagonal μ * Qᴴ := by
  constructor
  · intro hnormal
    obtain ⟨Q, T, hQ, hA, hT, htri, _⟩ := complex_schur A
    have hQQ : Q * Qᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hQ
    have ht : Tᴴ * T = T * Tᴴ := by rw [hT]; exact adjoint_products_eq_conj A Q hQQ hnormal
    exact ⟨Q, T.diag, hQ, hA.trans (by rw [← diagonal_of_normal_triangular T htri ht])⟩
  · rintro ⟨Q, μ, hQ, hA⟩
    have hQQ : Qᴴ * Q = 1 := Matrix.mem_unitaryGroup_iff'.mp hQ
    have h := adjoint_products_eq_conj (Matrix.diagonal μ) Qᴴ
      (by simpa only [Matrix.conjTranspose_conjTranspose] using hQQ) (diagonal_adjoint_products_eq μ)
    simpa only [Matrix.conjTranspose_conjTranspose, ← hA] using h

private theorem triangular_frobenius_eq_diag_add (T : Matrix (Fin n) (Fin n) ℂ)
    (htri : T.BlockTriangular id) : ‖T‖ ^ 2 =
      (∑ i, ‖T i i‖ ^ 2) + ∑ i, ∑ j, if i < j then ‖T i j‖ ^ 2 else 0 := by
  rw [(complex_frobenius_sq T).1]
  have h (i j : Fin n) : ‖T i j‖ ^ 2 =
      (if i = j then ‖T i i‖ ^ 2 else 0) + (if i < j then ‖T i j‖ ^ 2 else 0) := by
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · simp [hlt, ne_of_lt hlt]
    · simp
    · simp [not_lt_of_ge hgt.le, ne_of_gt hgt, htri hgt]
  calc
    _ = ∑ i, ∑ j, ((if i = j then ‖T i i‖ ^ 2 else 0) + (if i < j then ‖T i j‖ ^ 2 else 0)) :=
      Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => h i j
    _ = _ := by simp [Finset.sum_add_distrib]

/-- The Frobenius deficit is the squared mass strictly above any Schur diagonal and
  vanishes exactly in the normal case. The roots are counted with algebraic multiplicity. -/
theorem complex_schur_frobenius_deficit (A : Matrix (Fin n) (Fin n) ℂ) (μ : Fin n → ℂ)
    (h_poly : A.charpoly = ∏ i, (X - C (μ i))) :
    let d := ‖A‖ ^ 2 - ∑ i, ‖μ i‖ ^ 2
    0 ≤ d ∧ (d = 0 ↔ Aᴴ * A = A * Aᴴ) ∧
      ∀ (Q T : Matrix (Fin n) (Fin n) ℂ), Q ∈ Matrix.unitaryGroup (Fin n) ℂ →
        T = Qᴴ * A * Q → T.BlockTriangular id → (∀ i, T i i = μ i) →
          d = ∑ i, ∑ j, if i < j then ‖T i j‖ ^ 2 else 0 := by
  intro d
  classical
  have h_id (Q T : Matrix (Fin n) (Fin n) ℂ) (hQ : Q ∈ Matrix.unitaryGroup (Fin n) ℂ)
      (hT : T = Qᴴ * A * Q) (h_tri : T.BlockTriangular id) (h_diag : ∀ i, T i i = μ i) :
      d = ∑ i, ∑ j, if i < j then ‖T i j‖ ^ 2 else 0 := by
    change ‖A‖ ^ 2 - (∑ i, ‖μ i‖ ^ 2) = _
    have h_inv : ‖T‖ ^ 2 = ‖A‖ ^ 2 := hT ▸ complex_frobenius_sq_unitary_conj A Q hQ
    rw [← h_inv, triangular_frobenius_eq_diag_add T h_tri]
    simp [h_diag]
  obtain ⟨Q, T, hQ, hA, hT, h_tri, h_diag⟩ := ordered_complex_schur A μ h_poly
  have h_d := h_id Q T hQ hT h_tri h_diag
  let f := fun i j : Fin n => if i < j then ‖T i j‖ ^ 2 else 0
  have hf (i j : Fin n) : 0 ≤ f i j := by unfold f; split_ifs <;> positivity
  change d = ∑ i, ∑ j, f i j at h_d
  refine ⟨h_d ▸ Finset.sum_nonneg (fun i _ => Finset.sum_nonneg fun j _ => hf i j), ?_, h_id⟩
  constructor
  · intro hz
    have h_upper : T = Matrix.diagonal μ := by
      ext i j
      rcases lt_trichotomy i j with hlt | rfl | hgt
      · have h_le : f i j ≤ ∑ i, ∑ j, f i j := by
          exact (Finset.single_le_sum (fun j _ => hf i j) (Finset.mem_univ j)).trans
            (Finset.single_le_sum (fun i _ => Finset.sum_nonneg fun j _ => hf i j) (Finset.mem_univ i))
        rw [← h_d, hz] at h_le
        have h_zero : f i j = 0 := le_antisymm h_le (hf i j)
        simp only [f, if_pos hlt] at h_zero
        rw [Matrix.diagonal_apply_ne _ (ne_of_lt hlt)]
        exact norm_eq_zero.mp (eq_zero_of_pow_eq_zero h_zero)
      · simpa using h_diag i
      · rw [h_tri hgt, Matrix.diagonal_apply_ne _ (ne_of_gt hgt)]
    exact (complex_normal_iff_unitarily_diagonalizable A).mpr ⟨Q, μ, hQ, hA.trans (by rw [h_upper])⟩
  · intro hnormal
    have hQQ : Q * Qᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hQ
    have ht : Tᴴ * T = T * Tᴴ := by rw [hT]; exact adjoint_products_eq_conj A Q hQQ hnormal
    rw [h_d]
    apply Finset.sum_eq_zero
    intro i _
    apply Finset.sum_eq_zero
    intro j _
    unfold f
    by_cases hlt : i < j
    · rw [if_pos hlt, diagonal_of_normal_triangular T h_tri ht, Matrix.diagonal_apply_ne _ (ne_of_lt hlt)]
      simp
    · rw [if_neg hlt]

end NormalMatrices

section RealTwoByTwo

private noncomputable def planarRotation (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![Real.cos θ, -Real.sin θ; Real.sin θ, Real.cos θ]

private theorem planarRotation_orthogonal (θ : ℝ) : planarRotation θ ∈ Matrix.orthogonalGroup (Fin 2) ℝ := by
  apply (Matrix.mem_orthogonalGroup_iff' (Fin 2) ℝ).mpr
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [planarRotation, Matrix.mul_apply, Fin.sum_univ_two]
  all_goals nlinarith [Real.sin_sq_add_cos_sq θ]

private theorem real_charpoly_orthogonal_conj {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A Q : Matrix ι ι ℝ) (hQ : Q ∈ Matrix.orthogonalGroup ι ℝ) : (Qᵀ * A * Q).charpoly = A.charpoly := by
  rw [Matrix.charpoly_mul_comm (Qᵀ * A) Q, ← mul_assoc, (Matrix.mem_orthogonalGroup_iff _ ℝ).mp hQ, one_mul]

/-- An irreducible real two-dimensional block has an orthogonal basis in which the two
  diagonal entries coincide, the off-diagonal product is negative, and its spectrum is a conjugate pair. -/
theorem real_two_by_two_equal_diagonal (A : Matrix (Fin 2) (Fin 2) ℝ)
    (h_no_root : ∀ x : ℝ, ¬ A.charpoly.IsRoot x) :
    ∃ (Q : Matrix (Fin 2) (Fin 2) ℝ) (a b c η : ℝ), Q ∈ Matrix.orthogonalGroup (Fin 2) ℝ ∧
      Qᵀ * A * Q = !![a, b; c, a] ∧ b * c < 0 ∧ 0 < η ∧
      (A.map Complex.ofRealHom).charpoly =
        (X - C ((a : ℂ) + (η : ℂ) * Complex.I)) * (X - C ((a : ℂ) - (η : ℂ) * Complex.I)) := by
  let f := fun θ : ℝ => ((planarRotation θ)ᵀ * A * planarRotation θ) 0 0
  have h_f (θ : ℝ) : f θ = A 0 0 * Real.cos θ ^ 2 +
      (A 0 1 + A 1 0) * Real.sin θ * Real.cos θ + A 1 1 * Real.sin θ ^ 2 := by
    simp [f, planarRotation, Matrix.mul_apply, Fin.sum_univ_two]
    ring
  have h_cont : Continuous f := by
    rw [show f = fun θ => A 0 0 * Real.cos θ ^ 2 +
      (A 0 1 + A 1 0) * Real.sin θ * Real.cos θ + A 1 1 * Real.sin θ ^ 2 from funext h_f]
    fun_prop
  have h_f₀ : f 0 = A 0 0 := by simp [h_f]
  have h_f₁ : f (Real.pi / 2) = A 1 1 := by simp [h_f]
  let a := (A 0 0 + A 1 1) / 2
  have h_a : a ∈ Set.uIcc (f 0) (f (Real.pi / 2)) := by
    rw [h_f₀, h_f₁]
    change min (A 0 0) (A 1 1) ≤ a ∧ a ≤ max (A 0 0) (A 1 1)
    rcases le_total (A 0 0) (A 1 1) with h | h
    · rw [min_eq_left h, max_eq_right h]
      constructor <;> dsimp [a] <;> linarith
    · rw [min_eq_right h, max_eq_left h]
      constructor <;> dsimp [a] <;> linarith
  obtain ⟨θ, _, hθ⟩ := intermediate_value_uIcc h_cont.continuousOn h_a
  let Q := planarRotation θ
  let B := Qᵀ * A * Q
  have hQ : Q ∈ Matrix.orthogonalGroup (Fin 2) ℝ := planarRotation_orthogonal θ
  have h₀₀ : B 0 0 = a := hθ
  have h_trace : B.trace = A.trace := by
    change (Qᵀ * A * Q).trace = A.trace
    rw [Matrix.trace_mul_comm (Qᵀ * A) Q, ← mul_assoc, (Matrix.mem_orthogonalGroup_iff _ ℝ).mp hQ, one_mul]
  have h₁₁ : B 1 1 = a := by
    simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two, h₀₀] at h_trace
    dsimp [a] at *
    linarith
  let b := B 0 1
  let c := B 1 0
  have h_matrix : B = !![a, b; c, a] := by
    ext i j
    fin_cases i <;> fin_cases j
    · exact h₀₀
    · rfl
    · rfl
    · exact h₁₁
  have h_char : B.charpoly = A.charpoly := real_charpoly_orthogonal_conj A Q hQ
  have h_poly : B.charpoly = (X - C a) ^ 2 - C (b * c) := by
    rw [Matrix.charpoly_fin_two]
    simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two, Matrix.det_fin_two, h₀₀, h₁₁,
      map_add, map_sub, map_mul, ← show B 0 1 = b by rfl, ← show B 1 0 = c by rfl]
    ring
  have h_bc : b * c < 0 := by
    by_contra! h
    apply h_no_root (a + Real.sqrt (b * c))
    rw [← h_char, h_poly]
    simp [Polynomial.IsRoot, Real.sq_sqrt h]
  let η := Real.sqrt (-(b * c))
  have hη : 0 < η := Real.sqrt_pos.2 (neg_pos.mpr h_bc)
  have hη₂ : η ^ 2 = -(b * c) := Real.sq_sqrt (neg_nonneg.mpr h_bc.le)
  refine ⟨Q, a, b, c, η, hQ, h_matrix, h_bc, hη, ?_⟩
  rw [Matrix.charpoly_map, ← h_char, h_poly]
  simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C, map_add, map_sub]
  change (X - C (a : ℂ)) ^ 2 - C ((b * c : ℝ) : ℂ) = _
  have h_c : C (((η : ℂ) * Complex.I) ^ 2) = C (((b * c : ℝ) : ℂ)) := by
    congr 1
    rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow, hη₂, Complex.ofReal_neg, mul_neg, mul_one, neg_neg]
  rw [← h_c, map_pow]
  ring

end RealTwoByTwo

section RealInvariantSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

private theorem independent_real_imaginary_parts (T : End ℝ V) (x y : V) (a η : ℝ)
    (hη : η ≠ 0) (h_notzero : x ≠ 0 ∨ y ≠ 0)
    (hx : T x = a • x - η • y) (hy : T y = η • x + a • y) :
    LinearIndependent ℝ (![x, y] : Fin 2 → V) := by
  have hxn : x ≠ 0 := by
    intro h
    have h0 := hx
    rw [h, map_zero, smul_zero, zero_sub, eq_comm, neg_eq_zero] at h0
    exact h_notzero.elim (fun hn => hn h) fun hn => hn ((smul_eq_zero.mp h0).resolve_left hη)
  apply Fintype.linearIndependent_iff.mpr
  intro g hg i
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hg
  have h_rot : (g 1 * η) • x - (g 0 * η) • y = 0 := calc
    _ = T (g 0 • x + g 1 • y) - a • (g 0 • x + g 1 • y) := by
      simp only [map_add, map_smul, hx, hy]
      module
    _ = 0 := by rw [hg, map_zero, smul_zero, sub_self]
  have h_ann : (η * (g 0 ^ 2 + g 1 ^ 2)) • x = 0 := calc
    _ = (g 0 * η) • (g 0 • x + g 1 • y) + g 1 • ((g 1 * η) • x - (g 0 * η) • y) := by module
    _ = 0 := by rw [hg, h_rot, smul_zero, smul_zero, add_zero]
  have he := (mul_eq_zero.mp ((smul_eq_zero.mp h_ann).resolve_right hxn)).resolve_left hη
  have hz₀ : g 0 = 0 := by nlinarith [sq_nonneg (g 0), sq_nonneg (g 1)]
  have hz₁ : g 1 = 0 := by nlinarith [sq_nonneg (g 0), sq_nonneg (g 1)]
  refine Fin.cases hz₀ (fun j => ?_) i
  exact (show j.succ = (1 : Fin 2) from congrArg Fin.succ (Subsingleton.elim j (0 : Fin 1))).symm ▸ hz₁

private theorem invariant_plane_of_real_imaginary_parts [FiniteDimensional ℝ V]
    (T : End ℝ V) (x y : V) (a η : ℝ) (hη : η ≠ 0)
    (h_notzero : x ≠ 0 ∨ y ≠ 0) (hx : T x = a • x - η • y) (hy : T y = η • x + a • y) :
    ∃ (S : Submodule ℝ V) (hS : ∀ x ∈ S, T x ∈ S),
      finrank ℝ S = 2 ∧ ∀ z : ℝ, ¬ (T.restrict hS).charpoly.IsRoot z := by
  let v : Fin 2 → V := ![x, y]
  let S := Submodule.span ℝ (Set.range v)
  let b : Basis (Fin 2) ℝ S := Basis.span (independent_real_imaginary_parts T x y a η hη h_notzero hx hy)
  have hb (i : Fin 2) : (b i : V) = v i := Basis.coe_span_apply _ _
  have h_x : x ∈ S := Submodule.subset_span ⟨0, rfl⟩
  have h_y : y ∈ S := Submodule.subset_span ⟨1, rfl⟩
  have hS : ∀ x ∈ S, T x ∈ S := by
    change S ≤ S.comap T
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    change T (v i) ∈ S
    fin_cases i
    · change T x ∈ S
      rw [hx]
      exact S.sub_mem (S.smul_mem a h_x) (S.smul_mem η h_y)
    · change T y ∈ S
      rw [hy]
      exact S.add_mem (S.smul_mem η h_x) (S.smul_mem a h_y)
  have hxS : T.restrict hS (b 0) = a • b 0 - η • b 1 := by
    apply Subtype.ext
    change T (b 0 : V) = a • (b 0 : V) - η • (b 1 : V)
    rw [hb, hb]
    exact hx
  have hyS : T.restrict hS (b 1) = η • b 0 + a • b 1 := by
    apply Subtype.ext
    change T (b 1 : V) = η • (b 0 : V) + a • (b 1 : V)
    rw [hb, hb]
    exact hy
  have h_matrix : LinearMap.toMatrix b b (T.restrict hS) = !![a, η; -η, a] := by
    ext i j
    rw [LinearMap.toMatrix_apply]
    refine Fin.cases ?_ (fun j => ?_) j
    · rw [hxS, map_sub, map_smul, map_smul]
      fin_cases i <;> simp
    · rw [show j = 0 from Subsingleton.elim _ _]
      change b.repr (T.restrict hS (b 1)) i = _
      rw [hyS, map_add, map_smul, map_smul]
      fin_cases i <;> simp
  refine ⟨S, hS, (Module.finrank_eq_card_basis b).trans (Fintype.card_fin 2), fun z hz => ?_⟩
  rw [← LinearMap.charpoly_toMatrix (T.restrict hS) b, h_matrix, Matrix.charpoly_fin_two,
    Matrix.trace_fin_two_of, Matrix.det_fin_two] at hz
  have h_eq : z ^ 2 - (a + a) * z + (a * a - η * (-η)) = 0 := by
    simpa [Polynomial.IsRoot] using hz
  nlinarith [sq_nonneg (z - a), sq_pos_of_ne_zero hη]

private theorem real_endomorphism_has_small_invariant_space [FiniteDimensional ℝ V]
    (T : End ℝ V) (h_nonzero : 0 < finrank ℝ V) :
    ∃ (S : Submodule ℝ V) (hS : ∀ x ∈ S, T x ∈ S), finrank ℝ S = 1 ∨
      (finrank ℝ S = 2 ∧ ∀ z : ℝ, ¬ (T.restrict hS).charpoly.IsRoot z) := by
  classical
  let I := Fin (finrank ℝ V)
  let b := Module.finBasis ℝ V
  let A := LinearMap.toMatrix b b T
  let F : End ℂ (I → ℂ) := Matrix.toLin' (A.map Complex.ofRealHom)
  haveI : Nonempty I := ⟨⟨0, h_nonzero⟩⟩
  obtain ⟨z, hz⟩ := End.exists_eigenvalue F
  obtain ⟨w, hw⟩ := hz.exists_hasEigenvector
  let xr : I → ℝ := fun i => (w i).re
  let yr : I → ℝ := fun i => (w i).im
  let x := b.equivFun.symm xr
  let y := b.equivFun.symm yr
  have h_Tx : b.equivFun (T x) = A *ᵥ xr := by
    calc
      _ = A *ᵥ b.equivFun x := (LinearMap.toMatrix_mulVec_repr b b T x).symm
      _ = _ := by rw [LinearEquiv.apply_symm_apply]
  have h_Ty : b.equivFun (T y) = A *ᵥ yr := by
    calc
      _ = A *ᵥ b.equivFun y := (LinearMap.toMatrix_mulVec_repr b b T y).symm
      _ = _ := by rw [LinearEquiv.apply_symm_apply]
  have h_coord (i : I) : ∑ j, (A i j : ℂ) * w j = z * w i := by
    have h := congrFun hw.apply_eq_smul i
    simpa [F, Matrix.toLin'_apply', Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct] using h
  have hx : T x = z.re • x - z.im • y := by
    apply b.equivFun.injective
    rw [h_Tx, map_sub, map_smul, map_smul]
    change A *ᵥ xr = z.re • b.equivFun (b.equivFun.symm xr) - z.im • b.equivFun (b.equivFun.symm yr)
    simp only [LinearEquiv.apply_symm_apply]
    ext i
    simpa [Matrix.mulVec, dotProduct, Complex.re_sum, Complex.mul_re, xr, yr] using congrArg Complex.re (h_coord i)
  have hy : T y = z.im • x + z.re • y := by
    apply b.equivFun.injective
    rw [h_Ty, map_add, map_smul, map_smul]
    change A *ᵥ yr = z.im • b.equivFun (b.equivFun.symm xr) + z.re • b.equivFun (b.equivFun.symm yr)
    simp only [LinearEquiv.apply_symm_apply]
    ext i
    simpa [Matrix.mulVec, dotProduct, Complex.im_sum, Complex.mul_im, xr, yr, add_comm] using
      congrArg Complex.im (h_coord i)
  have h_notzero : x ≠ 0 ∨ y ≠ 0 := by
    by_contra! h
    apply hw.2
    have h_x : xr = 0 := by
      have hx' := congrArg b.equivFun h.1
      change b.equivFun (b.equivFun.symm xr) = b.equivFun 0 at hx'
      simpa only [LinearEquiv.apply_symm_apply, map_zero] using hx'
    have h_y : yr = 0 := by
      have hy' := congrArg b.equivFun h.2
      change b.equivFun (b.equivFun.symm yr) = b.equivFun 0 at hy'
      simpa only [LinearEquiv.apply_symm_apply, map_zero] using hy'
    funext i
    apply Complex.ext
    · exact congrFun h_x i
    · exact congrFun h_y i
  by_cases hη : z.im = 0
  · have h_line (u : V) (hu : u ≠ 0) (h_act : T u = z.re • u) :
        ∃ (S : Submodule ℝ V) (hS : ∀ x ∈ S, T x ∈ S), finrank ℝ S = 1 ∨
          (finrank ℝ S = 2 ∧ ∀ z : ℝ, ¬ (T.restrict hS).charpoly.IsRoot z) := by
      obtain ⟨hS, _⟩ := restrict_span_singleton_eq_smul_one T u z.re h_act
      exact ⟨ℝ ∙ u, hS, Or.inl (finrank_span_singleton hu)⟩
    rcases h_notzero with h | h
    · exact h_line x h (by simpa [hη] using hx)
    · exact h_line y h (by simpa [hη] using hy)
  · obtain ⟨S, hS, h⟩ := invariant_plane_of_real_imaginary_parts T x y z.re z.im hη h_notzero hx hy
    exact ⟨S, hS, Or.inr h⟩

end RealInvariantSpace

section RealSchur

universe u

private theorem exists_orthonormalBasis_of_unitary {K V ι : Type*} [RCLike K] [NormedAddCommGroup V]
    [InnerProductSpace K V] [FiniteDimensional K V] [Fintype ι] [DecidableEq ι]
    (a : OrthonormalBasis ι K V) (Q : Matrix ι ι K) (hQ : Q ∈ Matrix.unitaryGroup ι K) :
    ∃ b : OrthonormalBasis ι K V, a.toBasis.toMatrix b = Q := by
  let v : ι → V := fun i => a.repr.symm (WithLp.toLp 2 (fun j => Q j i))
  have hQ' : Qᴴ * Q = 1 := Matrix.mem_unitaryGroup_iff'.mp hQ
  have h_on : Orthonormal K v := by
    apply orthonormal_iff_ite.mpr
    intro i j
    change ⟪a.repr.symm _, a.repr.symm _⟫_K = _
    rw [LinearIsometryEquiv.inner_map_map]
    simpa only [PiLp.inner_apply, WithLp.ofLp_toLp, RCLike.inner_apply', Matrix.mul_apply,
      Matrix.conjTranspose_apply, Matrix.one_apply, RCLike.star_def] using congrFun (congrFun hQ' i) j
  have hv := h_on.linearIndependent
  let b₀ := Basis.mk hv (hv.span_eq_top_of_card_eq_finrank' (Module.finrank_eq_card_basis a.toBasis).symm).ge
  have hb₀ : ⇑b₀ = v := funext (Basis.mk_apply _ _)
  let b := b₀.toOrthonormalBasis (hb₀.symm ▸ h_on)
  refine ⟨b, ?_⟩
  ext i j
  have hb : b j = v j := by simpa only [b, Basis.coe_toOrthonormalBasis] using congrFun hb₀ j
  change a.repr (b j) i = Q i j
  rw [hb]
  simp [v]

private theorem real_small_plane_orthonormal_form {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (T : End ℝ V) (h_dim : finrank ℝ V = 2)
    (h_no_root : ∀ x : ℝ, ¬ T.charpoly.IsRoot x) :
    ∃ (b : OrthonormalBasis (Fin 2) ℝ V) (a p q η : ℝ),
      LinearMap.toMatrixOrthonormal b T = !![a, p; q, a] ∧ p * q < 0 ∧ 0 < η ∧
      ((!![a, p; q, a] : Matrix (Fin 2) (Fin 2) ℝ).map Complex.ofRealHom).charpoly =
        (X - C ((a : ℂ) + (η : ℂ) * Complex.I)) * (X - C ((a : ℂ) - (η : ℂ) * Complex.I)) := by
  let e := (stdOrthonormalBasis ℝ V).reindex (finCongr h_dim)
  let A := LinearMap.toMatrixOrthonormal e T
  have h_char : A.charpoly = T.charpoly := LinearMap.charpoly_toMatrix T e.toBasis
  obtain ⟨Q, a, p, q, η, hQ, h_schur, h_pq, hη, h_complex⟩ :=
    real_two_by_two_equal_diagonal A (by simpa only [h_char] using h_no_root)
  obtain ⟨b, hb⟩ := exists_orthonormalBasis_of_unitary e Q hQ
  have h_change := toMatrix_orthonormal_change e b T
  change LinearMap.toMatrixOrthonormal b T = (e.toBasis.toMatrix b)ᴴ * A * e.toBasis.toMatrix b at h_change
  rw [hb, Matrix.conjTranspose_eq_transpose_of_trivial, h_schur] at h_change
  refine ⟨b, a, p, q, η, h_change, h_pq, hη, ?_⟩
  rw [Matrix.charpoly_map, ← h_schur, real_charpoly_orthogonal_conj A Q hQ, ← Matrix.charpoly_map]
  exact h_complex

/-- A real block upper triangular Schur matrix, built in order from 1×1 real blocks and
  2×2 blocks with equal diagonals and a nonreal conjugate pair. -/
inductive RealSchurBlocks : {n : ℕ} → Matrix (Fin n) (Fin n) ℝ → Prop
  | empty (T : Matrix (Fin 0) (Fin 0) ℝ) : RealSchurBlocks T
  | prependOne {n : ℕ} (a : ℝ) (R : Matrix (Fin 1) (Fin n) ℝ) (B : Matrix (Fin n) (Fin n) ℝ)
      (tail : RealSchurBlocks B) :
      RealSchurBlocks ((Matrix.fromBlocks (Matrix.diagonal fun _ => a) R 0 B).reindex finSumFinEquiv finSumFinEquiv)
  | prependTwo {n : ℕ} (a b c η : ℝ) (h_bc : b * c < 0) (hη : 0 < η)
      (h_pair : ((!![a, b; c, a] : Matrix (Fin 2) (Fin 2) ℝ).map Complex.ofRealHom).charpoly =
        (X - C ((a : ℂ) + (η : ℂ) * Complex.I)) * (X - C ((a : ℂ) - (η : ℂ) * Complex.I)))
      (R : Matrix (Fin 2) (Fin n) ℝ) (B : Matrix (Fin n) (Fin n) ℝ) (tail : RealSchurBlocks B) :
      RealSchurBlocks ((Matrix.fromBlocks !![a, b; c, a] R 0 B).reindex finSumFinEquiv finSumFinEquiv)

private theorem real_schur_basis (n : ℕ) :
    ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V],
      finrank ℝ V = n → ∀ T : End ℝ V, ∃ b : OrthonormalBasis (Fin n) ℝ V,
        RealSchurBlocks (LinearMap.toMatrixOrthonormal b T) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro V _ _ _ hn T
    by_cases h0 : n = 0
    · rw [h0] at hn ⊢
      let b := (stdOrthonormalBasis ℝ V).reindex (finCongr hn)
      exact ⟨b, RealSchurBlocks.empty _⟩
    obtain ⟨S, hS, h_kind⟩ := real_endomorphism_has_small_invariant_space T (by omega)
    let r := finrank ℝ Sᗮ
    let W := orthogonalCompression T S
    have h_dims : finrank ℝ S + r = n := S.finrank_add_finrank_orthogonal.trans hn
    have hr : r < n := by rcases h_kind with h | ⟨h, _⟩ <;> omega
    obtain ⟨c, hc⟩ := ih r hr rfl W
    rcases h_kind with h_line | ⟨h_plane, h_no_root⟩
    · have h_total : n = 1 + r := by omega
      rw [h_total]
      let a := (stdOrthonormalBasis ℝ S).reindex (finCongr h_line)
      let b := (splitOrthonormalBasis S a c).reindex finSumFinEquiv
      let M := LinearMap.toMatrixOrthonormal a (T.restrict hS)
      have h_head : M = Matrix.diagonal (fun _ => M 0 0) := by
        ext i j
        have hi : i = 0 := Subsingleton.elim _ _
        have hj : j = 0 := Subsingleton.elim _ _
        rw [hi, hj, Matrix.diagonal_apply_eq]
      refine ⟨b, ?_⟩
      change RealSchurBlocks (LinearMap.toMatrixOrthonormal ((splitOrthonormalBasis S a c).reindex finSumFinEquiv) T)
      rw [LinearMap.toMatrixOrthonormal_reindex, toMatrix_orthogonal_split T S hS]
      change RealSchurBlocks ((Matrix.fromBlocks M _ 0 (LinearMap.toMatrixOrthonormal c W)).reindex _ _)
      rw [h_head]
      exact RealSchurBlocks.prependOne _ _ _ hc
    · have h_total : n = 2 + r := by omega
      rw [h_total]
      obtain ⟨a, α, p, q, η, h_block, h_pq, hη, h_pair⟩ :=
        real_small_plane_orthonormal_form (T.restrict hS) h_plane h_no_root
      let b := (splitOrthonormalBasis S a c).reindex finSumFinEquiv
      refine ⟨b, ?_⟩
      change RealSchurBlocks (LinearMap.toMatrixOrthonormal ((splitOrthonormalBasis S a c).reindex finSumFinEquiv) T)
      rw [LinearMap.toMatrixOrthonormal_reindex, toMatrix_orthogonal_split T S hS, h_block]
      exact RealSchurBlocks.prependTwo α p q η h_pq hη h_pair _ _ hc

/-- 实 Schur 形. Orthogonal similarity puts every real square matrix into consecutive
  real scalar blocks and the specified real 2×2 blocks with nonreal conjugate spectrum. -/
theorem real_schur {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    ∃ Q T : Matrix (Fin n) (Fin n) ℝ, Q ∈ Matrix.orthogonalGroup (Fin n) ℝ ∧
      A = Q * T * Qᵀ ∧ T = Qᵀ * A * Q ∧ RealSchurBlocks T := by
  let a := EuclideanSpace.basisFun (ι := Fin n) ℝ
  let F := (LinearMap.toMatrixOrthonormal a).symm A
  have hA : LinearMap.toMatrixOrthonormal a F = A := (LinearMap.toMatrixOrthonormal a).apply_symm_apply A
  obtain ⟨b, hb⟩ := real_schur_basis n (V := EuclideanSpace ℝ (Fin n)) (by simp) F
  let Q := a.toBasis.toMatrix b
  let T := LinearMap.toMatrixOrthonormal b F
  have hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ := a.toMatrix_orthonormalBasis_mem_orthogonal b
  have h_change : T = Qᵀ * A * Q := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial, ← hA]
    exact toMatrix_orthonormal_change a b F
  refine ⟨Q, T, hQ, ?_, h_change, hb⟩
  have hQQ : Q * Qᵀ = 1 := (Matrix.mem_orthogonalGroup_iff _ ℝ).mp hQ
  rw [h_change]
  calc
    A = (Q * Qᵀ) * A * (Q * Qᵀ) := by rw [hQQ, one_mul, mul_one]
    _ = Q * (Qᵀ * A * Q) * Qᵀ := by noncomm_ring

end RealSchur

section SchurExercises

open scoped Matrix.Norms.Frobenius

/-- `ch15-ex02`. The two eigenvalues are both one and the Frobenius deficit is one. -/
theorem complex_size_two_schur_deficit :
    let A : Matrix (Fin 2) (Fin 2) ℂ := !![1, Complex.I; 0, 1]
    A.charpoly = (X - 1) ^ 2 ∧ ‖A‖ ^ 2 = 3 ∧ ‖A‖ ^ 2 - ∑ _ : Fin 2, ‖(1 : ℂ)‖ ^ 2 = 1 ∧
      Aᴴ * A ≠ A * Aᴴ ∧
      ¬ ∃ (Q : Matrix (Fin 2) (Fin 2) ℂ) (μ : Fin 2 → ℂ),
        Q ∈ Matrix.unitaryGroup (Fin 2) ℂ ∧ A = Q * Matrix.diagonal μ * Qᴴ := by
  intro A
  have h_tri : A.BlockTriangular id := by
    intro i j h
    fin_cases i <;> fin_cases j <;> first | rfl | contradiction
  have h_poly : A.charpoly = (X - 1) ^ 2 := by
    rw [Matrix.charpoly_of_upperTriangular A h_tri, Fin.prod_univ_two, pow_two]
    simp [A]
  have h_sq : ‖A‖ ^ 2 = 3 := by
    rw [(complex_frobenius_sq A).1]
    norm_num [A, Fin.sum_univ_two, Complex.norm_I]
  have h_def : ‖A‖ ^ 2 - ∑ _ : Fin 2, ‖(1 : ℂ)‖ ^ 2 = 1 := by
    rw [h_sq]
    norm_num [Fin.sum_univ_two]
  have h_fact : A.charpoly = ∏ _ : Fin 2, (X - C (1 : ℂ)) := by
    simpa [Fin.prod_univ_two, pow_two] using h_poly
  have h_no_normal : Aᴴ * A ≠ A * Aᴴ := by
    intro h
    have h_zero := (complex_schur_frobenius_deficit A (fun _ => 1) h_fact).2.1.mpr h
    linarith
  exact ⟨h_poly, h_sq, h_def, h_no_normal,
    fun h => h_no_normal ((complex_normal_iff_unitarily_diagonalizable A).mpr h)⟩

/-- `ch15-ex05`. A quarter turn has no real orthogonal triangularization. Its two
  prescribed normalized complex eigenvectors are the columns of a diagonalizing unitary. -/
theorem quarter_turn_schur_forms :
    let R : Matrix (Fin 2) (Fin 2) ℝ := !![0, -1; 1, 0]
    let A : Matrix (Fin 2) (Fin 2) ℂ := R.map Complex.ofRealHom
    let t : ℂ := ((Real.sqrt 2)⁻¹ : ℝ)
    let Q : Matrix (Fin 2) (Fin 2) ℂ := !![t, t; -Complex.I * t, Complex.I * t]
    let D := Matrix.diagonal ![Complex.I, -Complex.I]
    R.charpoly = X ^ 2 + 1 ∧
      (∀ P : Matrix (Fin 2) (Fin 2) ℝ, P ∈ Matrix.orthogonalGroup (Fin 2) ℝ →
        ¬ (Pᵀ * R * P).BlockTriangular id) ∧
      Qᴴ * Q = 1 ∧ A * Q = Q * D ∧ Qᴴ * A * Q = D := by
  intro R A t Q D
  have h_char : R.charpoly = X ^ 2 + 1 := by
    rw [Matrix.charpoly_fin_two, Matrix.trace_fin_two, Matrix.det_fin_two]
    norm_num [R]
  have h_real (P : Matrix (Fin 2) (Fin 2) ℝ) (hP : P ∈ Matrix.orthogonalGroup (Fin 2) ℝ) :
      ¬ (Pᵀ * R * P).BlockTriangular id := by
    let B := Pᵀ * R * P
    intro h_tri
    have h_poly := (real_charpoly_orthogonal_conj R P hP).trans h_char
    have h_root : B.charpoly.IsRoot (B 0 0) := by
      rw [Matrix.charpoly_of_upperTriangular B h_tri, Fin.prod_univ_two]
      simp [Polynomial.IsRoot]
    rw [show B.charpoly = X ^ 2 + 1 from h_poly] at h_root
    have h : B 0 0 ^ 2 + 1 = 0 := by simpa [Polynomial.IsRoot] using h_root
    nlinarith [sq_nonneg (B 0 0)]
  have h_sqrt : (Real.sqrt 2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h_square_real : ((Real.sqrt 2 : ℝ)⁻¹) ^ 2 = 1 / 2 := by rw [inv_pow, h_sqrt, one_div]
  have ht : t ^ 2 = (1 : ℂ) / 2 := by
    change (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 2 = (1 : ℂ) / 2
    rw [← Complex.ofReal_pow, h_square_real]
    norm_num
  have ht_star : (starRingEnd ℂ) t = t := Complex.conj_ofReal _
  have h_Q : Qᴴ * Q = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      (simp [Q, Matrix.mul_apply, Fin.sum_univ_two, ht_star];
        first | linear_combination 2 * ht - t ^ 2 * Complex.I_sq
              | linear_combination t ^ 2 * Complex.I_sq)
  have h_act : A * Q = Q * D := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A, R, Q, D, Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply, mul_comm]
    all_goals rw [← mul_assoc, Complex.I_mul_I, neg_one_mul, neg_neg]
  refine ⟨h_char, h_real, h_Q, h_act, ?_⟩
  rw [mul_assoc, h_act, ← mul_assoc, h_Q, one_mul]

end SchurExercises

end MathLibrary.LinearAlgebra
