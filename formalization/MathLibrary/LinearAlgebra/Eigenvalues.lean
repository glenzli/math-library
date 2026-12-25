import Mathlib.Algebra.DirectSum.Module
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Module.Submodule.Invariant
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.LinearAlgebra.Charpoly.BaseChange
import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Eigenspace.Matrix
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Projection

namespace MathLibrary.LinearAlgebra

open Module
open scoped BigOperators Matrix

section Eigenspaces

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- 一维不变子空间. A nonzero vector spans an invariant line exactly when it is an
  eigenvector for a unique eigenvalue. -/
theorem invariant_line_iff_eigenvector (T : End K V) (v : V) (hv : v ≠ 0) :
    Submodule.span K {v} ∈ T.invtSubmodule ↔ ∃! μ : K, T.HasEigenvector μ v := by
  rw [End.mem_invtSubmodule_iff_map_le, LinearMap.map_span, Set.image_singleton,
    Submodule.span_singleton_le_iff_mem, Submodule.mem_span_singleton]
  simp only [End.hasEigenvector_iff, End.mem_eigenspace_iff]
  constructor
  · rintro ⟨μ, hμ⟩
    exact ⟨μ, ⟨hμ.symm, hv⟩, fun ν hν => smul_left_injective K hv (hν.1.symm.trans hμ.symm)⟩
  · rintro ⟨μ, hμ, _⟩
    exact ⟨μ, hμ.1.symm⟩

/-- 换基与特征值检验. The eigenspace condition transports to the homogeneous
  equation with matrix `μI - A` in the specified basis. -/
theorem mem_eigenspace_iff_coordinate_kernel {ι : Type*} [Fintype ι] [DecidableEq ι]
    (T : End K V) (b : Basis ι K V) (μ : K) (v : V) :
    v ∈ T.eigenspace μ ↔
      (μ • (1 : Matrix ι ι K) - LinearMap.toMatrix b b T) *ᵥ b.equivFun v = 0 := by
  rw [End.mem_eigenspace_iff, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    Basis.equivFun_apply, LinearMap.toMatrix_mulVec_repr, sub_eq_zero]
  have h_scale : μ • ⇑(b.repr v) = ⇑(b.repr (μ • v)) := by rw [map_smul]; rfl
  rw [h_scale]
  constructor
  · intro h
    rw [h]
  · intro h
    exact b.equivFun.injective (by simpa only [Basis.equivFun_apply] using h.symm)

/-- 对角化判据. In a fixed basis, a matrix is diagonal precisely when every basis
  vector is an eigenvector of the represented endomorphism. -/
theorem toMatrix_eq_diagonal_iff_basis_is_eigenvectors {ι : Type*} [Fintype ι] [DecidableEq ι]
    (T : End K V) (b : Basis ι K V) :
    (∃ d : ι → K, LinearMap.toMatrix b b T = Matrix.diagonal d) ↔
      ∀ j : ι, ∃ μ : K, T.HasEigenvector μ (b j) := by
  constructor
  · rintro ⟨d, hd⟩ j
    refine ⟨d j, ?_⟩
    rw [← Matrix.toLin_toMatrix b b T, hd]
    exact hasEigenvector_toLin_diagonal d j b
  · intro h
    choose d hd using h
    refine ⟨d, ?_⟩
    ext i j
    rw [LinearMap.toMatrix_apply, (hd j).apply_eq_smul, map_smul, Finsupp.smul_apply, Basis.repr_self_apply,
      Matrix.diagonal_apply]
    by_cases h_eq : i = j
    · simp [h_eq]
    · simp [h_eq, Ne.symm h_eq]

variable [FiniteDimensional K V]

/-- 对角化判据. A basis of eigenvectors exists exactly when the eigenspaces span the space. -/
theorem eigenbasis_iff_eigenspaces_span (T : End K V) :
    (∃ B : Basis (Fin (finrank K V)) K V, ∀ j, ∃ μ : K, T.HasEigenvector μ (B j)) ↔
      (⨆ μ : K, T.eigenspace μ) = ⊤ := by
  classical
  constructor
  · rintro ⟨B, hB⟩
    apply (Submodule.eq_top_iff_forall_basis_mem B).2
    intro j
    obtain ⟨μ, hμ⟩ := hB j
    exact Submodule.mem_iSup_of_mem μ hμ.1
  · intro h
    let h_sum := DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top T.eigenspaces_iSupIndep h
    let B := h_sum.collectedBasis (fun μ : K => Module.finBasis K (T.eigenspace μ))
    let reindex := B.indexEquiv (Module.finBasis K V)
    refine ⟨B.reindex reindex, ?_⟩
    intro j
    refine ⟨(reindex.symm j).1, End.hasEigenvector_iff.mpr ⟨?_, (B.reindex reindex).ne_zero j⟩⟩
    rw [Basis.reindex_apply]
    exact h_sum.collectedBasis_mem _ _

omit [FiniteDimensional K V] in
private theorem iSup_eigenvalues_eq_iSup (T : End K V) :
    (⨆ μ : T.Eigenvalues, T.eigenspace μ.val) = ⨆ μ : K, T.eigenspace μ := by
  apply le_antisymm
  · exact iSup_le fun μ => le_iSup T.eigenspace μ.val
  · apply iSup_le
    intro μ
    by_cases hμ : T.HasEigenvalue μ
    · exact le_iSup (fun ν : T.Eigenvalues => T.eigenspace ν.val) ⟨μ, hμ⟩
    · have h_zero : T.eigenspace μ = ⊥ := not_ne_iff.mp (fun h => hμ (End.hasEigenvalue_iff.mpr h))
      rw [h_zero]
      exact bot_le

/-- 对角化判据. The dimension sum over distinct eigenvalues equals the ambient dimension
  exactly when their eigenspaces span the whole space. -/
theorem eigenspaces_span_iff_sum_finrank (T : End K V) :
    (⨆ μ : K, T.eigenspace μ) = ⊤ ↔
      (∑ μ : T.Eigenvalues, finrank K (T.eigenspace μ.val)) = finrank K V := by
  classical
  let E := fun μ : T.Eigenvalues => T.eigenspace μ.val
  let incl := DirectSum.coeLinearMap E
  have h_independent : iSupIndep E := T.eigenspaces_iSupIndep.comp Subtype.val_injective
  have h_range : LinearMap.range incl = ⨆ μ : K, T.eigenspace μ :=
    DirectSum.range_coeLinearMap.trans (iSup_eigenvalues_eq_iSup T)
  have h_dim : finrank K (⨆ μ : K, T.eigenspace μ : Submodule K V) =
      ∑ μ : T.Eigenvalues, finrank K (T.eigenspace μ.val) := by
    rw [← h_range, ← (LinearEquiv.ofInjective incl h_independent.dfinsupp_lsum_injective).finrank_eq,
      Module.finrank_directSum]
  rw [← h_dim]
  exact ⟨fun h => by rw [h, finrank_top], Submodule.eq_top_of_finrank_eq⟩

private theorem sum_charpoly_rootMultiplicity (T : End K V) :
    (∑ μ : T.Eigenvalues, T.charpoly.rootMultiplicity μ.val) = T.charpoly.roots.card := by
  classical
  rw [← Multiset.toFinset_sum_count_eq]
  simp_rw [Polynomial.count_roots]
  apply Finset.sum_bij (fun μ _ => μ.val)
  · intro μ _
    exact Multiset.mem_toFinset.mpr <|
      (Polynomial.mem_roots T.charpoly_monic.ne_zero).mpr <|
        (End.hasEigenvalue_iff_isRoot_charpoly T μ.val).mp μ.property
  · intro μ _ ν _ h
    exact Subtype.ext h
  · intro μ hμ
    have h_root := (Polynomial.mem_roots T.charpoly_monic.ne_zero).mp (Multiset.mem_toFinset.mp hμ)
    exact ⟨⟨μ, (End.hasEigenvalue_iff_isRoot_charpoly T μ).mpr h_root⟩, Finset.mem_univ _, rfl⟩
  · intros
    rfl

/-- 重数判据. Spanning by eigenspaces is equivalent to splitting of the characteristic
  polynomial and agreement of geometric and algebraic multiplicities at every eigenvalue. -/
theorem eigenspaces_span_iff_charpoly_splits_and_multiplicities (T : End K V) :
    (⨆ μ : K, T.eigenspace μ) = ⊤ ↔
      T.charpoly.Splits ∧ ∀ μ : T.Eigenvalues,
        finrank K (T.eigenspace μ.val) = T.charpoly.rootMultiplicity μ.val := by
  classical
  rw [eigenspaces_span_iff_sum_finrank]
  have h_bound (μ : T.Eigenvalues) :
      finrank K (T.eigenspace μ.val) ≤ T.charpoly.rootMultiplicity μ.val :=
    T.finrank_eigenspace_le μ.val
  constructor
  · intro h_dim
    have h_card : T.charpoly.roots.card = finrank K V := by
      apply le_antisymm
      · rw [← T.charpoly_natDegree]
        exact Polynomial.card_roots' T.charpoly
      · rw [← sum_charpoly_rootMultiplicity, ← h_dim]
        exact Finset.sum_le_sum fun μ _ => h_bound μ
    refine ⟨Polynomial.splits_iff_card_roots.mpr (h_card.trans T.charpoly_natDegree.symm), ?_⟩
    intro μ
    apply (h_bound μ).antisymm
    by_contra! hlt
    have h_sum_lt := Finset.sum_lt_sum (fun ν _ => h_bound ν) ⟨μ, Finset.mem_univ μ, hlt⟩
    rw [h_dim, sum_charpoly_rootMultiplicity, h_card] at h_sum_lt
    exact (lt_irrefl _ h_sum_lt)
  · rintro ⟨h_split, h_eq⟩
    simp_rw [h_eq]
    rw [sum_charpoly_rootMultiplicity, ← h_split.natDegree_eq_card_roots, T.charpoly_natDegree]

end Eigenspaces

section Complexification

open scoped TensorProduct

variable (V : Type*) [AddCommGroup V] [Module ℝ V]

/-- 复化. Real and imaginary pairs identify with scalar extension to ℂ. Under this
  identification the complex scalar action and the extension of a real map are the two
  componentwise formulas. -/
theorem complexification_pair_realization :
    ∃ e : (V × V) ≃ₗ[ℝ] (ℂ ⊗[ℝ] V),
      (∀ u v : V, e (u, v) = (1 : ℂ) ⊗ₜ[ℝ] u + Complex.I ⊗ₜ[ℝ] v) ∧
      (∀ (z : ℂ) (u v : V),
        z • e (u, v) = e (z.re • u - z.im • v, z.im • u + z.re • v)) ∧
      ∀ (T : V →ₗ[ℝ] V) (u v : V), T.baseChange ℂ (e (u, v)) = e (T u, T v) := by
  let join : (V × V) →ₗ[ℝ] (ℂ ⊗[ℝ] V) :=
    (TensorProduct.mk ℝ ℂ V 1).coprod (TensorProduct.mk ℝ ℂ V Complex.I)
  let takeReal : (ℂ ⊗[ℝ] V) →ₗ[ℝ] V :=
    TensorProduct.lift ((LinearMap.lsmul ℝ V).comp Complex.reLm)
  let takeImag : (ℂ ⊗[ℝ] V) →ₗ[ℝ] V :=
    TensorProduct.lift ((LinearMap.lsmul ℝ V).comp Complex.imLm)
  let split := takeReal.prod takeImag
  have h_join (u v : V) : join (u, v) = (1 : ℂ) ⊗ₜ[ℝ] u + Complex.I ⊗ₜ[ℝ] v := rfl
  have h_split (z : ℂ) (x : V) : split (z ⊗ₜ[ℝ] x) = (z.re • x, z.im • x) := rfl
  have h_forward : join.comp split = LinearMap.id := by
    apply TensorProduct.ext'
    intro z x
    rw [LinearMap.comp_apply, h_split, h_join, LinearMap.id_apply,
      TensorProduct.tmul_smul, TensorProduct.tmul_smul, TensorProduct.smul_tmul',
      TensorProduct.smul_tmul', ← TensorProduct.add_tmul]
    change ((z.re : ℂ) * 1 + (z.im : ℂ) * Complex.I) ⊗ₜ[ℝ] x = z ⊗ₜ[ℝ] x
    rw [mul_one, Complex.re_add_im]
  have h_backward : split.comp join = LinearMap.id := by
    apply LinearMap.ext
    rintro ⟨u, v⟩
    rw [LinearMap.comp_apply, h_join, map_add, h_split, h_split, LinearMap.id_apply]
    simp
  let e : (V × V) ≃ₗ[ℝ] (ℂ ⊗[ℝ] V) := LinearEquiv.ofLinear join split h_forward h_backward
  have h_apply (u v : V) : e (u, v) = (1 : ℂ) ⊗ₜ[ℝ] u + Complex.I ⊗ₜ[ℝ] v := h_join u v
  refine ⟨e, h_apply, ?_, ?_⟩
  · intro z u v
    have he : Function.Injective split := e.symm.injective
    apply he
    rw [h_apply u v, smul_add, TensorProduct.smul_tmul', TensorProduct.smul_tmul', map_add,
      h_split, h_split]
    change ((z * 1).re • u + (z * Complex.I).re • v,
      (z * 1).im • u + (z * Complex.I).im • v) = split (e (_, _))
    have h_inverse (uv : V × V) : split (e uv) = uv := e.symm_apply_apply uv
    rw [h_inverse]
    simp [Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
  · intro T u v
    simp only [h_apply, map_add, LinearMap.baseChange_tmul]

/-- 复化. In the complexified basis the matrix is obtained by including each real entry
  in ℂ, as required by the real and imaginary pair model. -/
theorem complexification_toMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Basis ι ℝ V) (T : V →ₗ[ℝ] V) :
    LinearMap.toMatrix (b.baseChange ℂ) (b.baseChange ℂ) (T.baseChange ℂ) =
      (LinearMap.toMatrix b b T).map (algebraMap ℝ ℂ) := by
  ext i j
  simp [LinearMap.toMatrix_apply, ← Algebra.algebraMap_eq_smul_one]

end Complexification

open scoped TensorProduct

private theorem complexification_matrix_coordinates {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) :
    ∃ e : (ℂ ⊗[ℝ] (ι → ℝ)) ≃ₗ[ℂ] (ι → ℂ),
      e.conj ((Matrix.toLin' A).baseChange ℂ) = Matrix.toLin' (A.map (algebraMap ℝ ℂ)) := by
  let b := (Pi.basisFun ℝ ι).baseChange ℂ
  refine ⟨b.equivFun, ?_⟩
  apply LinearMap.toMatrix'.injective
  rw [LinearMap.toMatrix'_toLin']
  change LinearMap.toMatrix b b ((Matrix.toLin' A).baseChange ℂ) = _
  rw [complexification_toMatrix, LinearMap.toMatrix_eq_toMatrix', LinearMap.toMatrix'_toLin']

section PlaneExamples

open Matrix Polynomial

private def quarter_turn (K : Type*) [Field K] : End K (Fin 2 → K) :=
  Matrix.toLin' !![0, -1; 1, 0]

private theorem quarter_turn_apply (K : Type*) [Field K] (v : Fin 2 → K) :
    quarter_turn K v = ![-v 1, v 0] := by
  ext i
  fin_cases i <;>
    simp [quarter_turn, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private theorem quarter_turn_eigen_data (K : Type*) [Field K] :
    (quarter_turn K).charpoly = X ^ 2 + 1 ∧
      (∀ μ : K, (quarter_turn K).HasEigenvalue μ ↔ μ ^ 2 = -1) ∧
      ∀ μ : K, μ ^ 2 = -1 → (quarter_turn K).eigenspace μ = Submodule.span K {(![1, -μ] : Fin 2 → K)} := by
  have h_poly : (quarter_turn K).charpoly = X ^ 2 + 1 := by
    rw [← LinearMap.charpoly_toMatrix (quarter_turn K) (Pi.basisFun K (Fin 2)),
      LinearMap.toMatrix_eq_toMatrix', quarter_turn, LinearMap.toMatrix'_toLin', Matrix.charpoly_fin_two]
    simp [Matrix.trace, Matrix.det_fin_two_of, Fin.sum_univ_two]
  refine ⟨h_poly, ?_, ?_⟩
  · intro μ
    rw [End.hasEigenvalue_iff_isRoot_charpoly, h_poly]
    simpa only [Polynomial.IsRoot, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_one] using (add_eq_zero_iff_eq_neg : μ ^ 2 + 1 = 0 ↔ μ ^ 2 = -1)
  · intro μ hμ
    ext v
    rw [End.mem_eigenspace_iff, Submodule.mem_span_singleton, quarter_turn_apply]
    constructor
    · intro h
      have h_entry := congrFun h (0 : Fin 2)
      simp [Pi.smul_apply] at h_entry
      refine ⟨v 0, ?_⟩
      ext i
      fin_cases i
      · simp [Pi.smul_apply]
      · change v 0 * -μ = v 1
        rw [mul_neg, mul_comm (v 0) μ, ← h_entry, neg_neg]
    · rintro ⟨a, rfl⟩
      ext i
      fin_cases i
      · simp [Pi.smul_apply, mul_comm]
      · have h_arith : a = μ * (a * -μ) := by
          calc
            a = a * -(μ ^ 2) := by rw [hμ, neg_neg, mul_one]
            _ = μ * (a * -μ) := by ring
        simpa [Pi.smul_apply] using h_arith

private theorem complex_square_eq_neg_one (μ : ℂ) : μ ^ 2 = -1 ↔ μ = Complex.I ∨ μ = -Complex.I := by
  constructor
  · intro h
    have h_factor : (μ - Complex.I) * (μ + Complex.I) = 0 := by
      calc
        _ = μ ^ 2 - Complex.I ^ 2 := by ring
        _ = 0 := by rw [h, Complex.I_sq, sub_self]
    simpa only [mul_eq_zero, sub_eq_zero, add_eq_zero_iff_eq_neg] using h_factor
  · rintro (rfl | rfl) <;> simp [Complex.I_sq]

/-- 四分之一圈的转动. The real quarter turn has no eigenvalue and no invariant line.
In the complexified standard coordinates its eigenspaces are the two stated lines. -/
theorem quarter_turn_real_and_complex_eigenvalues :
    let R := quarter_turn ℝ
    let C := quarter_turn ℂ
    (∀ v : Fin 2 → ℝ, R v = ![-v 1, v 0]) ∧
      R.charpoly = X ^ 2 + 1 ∧ (∀ μ : ℝ, ¬ R.HasEigenvalue μ) ∧
      (∀ v : Fin 2 → ℝ, v ≠ 0 → Submodule.span ℝ {v} ∉ R.invtSubmodule) ∧
      (∀ v : Fin 2 → ℂ, C v = ![-v 1, v 0]) ∧ C.charpoly = X ^ 2 + 1 ∧
      (∃ e : (ℂ ⊗[ℝ] (Fin 2 → ℝ)) ≃ₗ[ℂ] (Fin 2 → ℂ), e.conj (R.baseChange ℂ) = C) ∧
      (∀ μ : ℂ, C.HasEigenvalue μ ↔ μ = Complex.I ∨ μ = -Complex.I) ∧
      ∀ μ : ℂ, (μ = Complex.I ∨ μ = -Complex.I) →
        C.eigenspace μ = Submodule.span ℂ {(![1, -μ] : Fin 2 → ℂ)} := by
  intro R C
  obtain ⟨h_real_poly, h_real_roots, _⟩ := quarter_turn_eigen_data ℝ
  obtain ⟨h_complex_poly, h_complex_roots, h_complex_spaces⟩ := quarter_turn_eigen_data ℂ
  have h_no_real (μ : ℝ) : ¬ R.HasEigenvalue μ := by
    intro h
    have h_sq := (h_real_roots μ).mp h
    nlinarith [sq_nonneg μ]
  refine ⟨quarter_turn_apply ℝ, h_real_poly, h_no_real, ?_, quarter_turn_apply ℂ, h_complex_poly,
    ?_, fun μ => (h_complex_roots μ).trans (complex_square_eq_neg_one μ), ?_⟩
  · intro v hv h
    obtain ⟨μ, hμ, _⟩ := (invariant_line_iff_eigenvector R v hv).mp h
    exact h_no_real μ (End.hasEigenvalue_of_hasEigenvector hμ)
  · let A : Matrix (Fin 2) (Fin 2) ℝ := !![0, -1; 1, 0]
    let B : Matrix (Fin 2) (Fin 2) ℂ := !![0, -1; 1, 0]
    have h_map : A.map (algebraMap ℝ ℂ) = B := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [A, B]
    obtain ⟨e, he⟩ := complexification_matrix_coordinates A
    exact ⟨e, he.trans (congrArg Matrix.toLin' h_map)⟩
  · exact fun μ hμ => h_complex_spaces μ ((complex_square_eq_neg_one μ).mpr hμ)

/-- 重根也可能少一个方向. The size-two Jordan matrix has algebraic multiplicity two
  and geometric multiplicity one over either of the textbook's scalar fields. -/
theorem repeated_root_jordan_matrix (K : Type*) [Field K] :
    let J : Matrix (Fin 2) (Fin 2) K := !![2, 1; 0, 2]
    let T : End K (Fin 2 → K) := Matrix.toLin' J
    T.charpoly = (X - C (2 : K)) ^ 2 ∧
      T.eigenspace 2 = Submodule.span K {(![1, 0] : Fin 2 → K)} ∧
      T.charpoly.rootMultiplicity 2 = 2 ∧ finrank K (T.eigenspace 2) = 1 ∧
      ¬ ∃ b : Basis (Fin 2) K (Fin 2 → K), ∀ j, ∃ μ : K, T.HasEigenvector μ (b j) := by
  intro J T
  have h_apply (v : Fin 2 → K) : T v = ![2 * v 0 + v 1, 2 * v 1] := by
    ext i
    fin_cases i <;>
      simp [J, T, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have h_poly : T.charpoly = (X - C (2 : K)) ^ 2 := by
    rw [← LinearMap.charpoly_toMatrix T (Pi.basisFun K (Fin 2)), LinearMap.toMatrix_eq_toMatrix',
      show T = Matrix.toLin' J by rfl, LinearMap.toMatrix'_toLin', Matrix.charpoly_fin_two]
    simp [J, Matrix.trace, Matrix.det_fin_two_of, Fin.sum_univ_two, map_add, map_mul]
    ring
  have h_space : T.eigenspace 2 = Submodule.span K {(![1, 0] : Fin 2 → K)} := by
    ext v
    rw [End.mem_eigenspace_iff, Submodule.mem_span_singleton, h_apply]
    constructor
    · intro he
      have h_entry := congrFun he (0 : Fin 2)
      have h_zero : v 1 = 0 := by simpa [Pi.smul_apply] using h_entry
      refine ⟨v 0, ?_⟩
      ext i
      fin_cases i <;> simp [Pi.smul_apply, h_zero]
    · rintro ⟨a, rfl⟩
      ext i
      fin_cases i <;> simp [Pi.smul_apply]
  have h_nonzero : (![1, 0] : Fin 2 → K) ≠ 0 := by
    intro h
    have h_entry := congrFun h (0 : Fin 2)
    simp at h_entry
  refine ⟨h_poly, h_space, ?_, ?_, ?_⟩
  · rw [h_poly, Polynomial.rootMultiplicity_X_sub_C_pow]
  · rw [h_space, finrank_span_singleton h_nonzero]
  · rintro ⟨b, hb⟩
    let snd : (Fin 2 → K) →ₗ[K] K := LinearMap.proj 1
    have h_zero : snd = 0 := b.ext fun j => by
      obtain ⟨μ, hμ⟩ := hb j
      have h_value := (End.hasEigenvalue_iff_isRoot_charpoly T μ).mp (End.hasEigenvalue_of_hasEigenvector hμ)
      rw [h_poly] at h_value
      have h_eq : μ = 2 := by simpa [Polynomial.IsRoot, sub_eq_zero] using h_value
      have h_mem : b j ∈ T.eigenspace 2 := h_eq ▸ hμ.1
      rw [h_space, Submodule.mem_span_singleton] at h_mem
      obtain ⟨a, ha⟩ := h_mem
      rw [← ha]
      simp [snd]
    have h_entry := LinearMap.congr_fun h_zero ![0, 1]
    simp [snd] at h_entry

end PlaneExamples

section RealMatrixExercises

open Matrix Polynomial

local notation "R2" => Fin 2 → ℝ

/-- `ch06-ex01`. The specified real matrix has exactly the two displayed eigenspaces,
  which also give all its one-dimensional invariant subspaces. -/
theorem two_by_two_eigenspaces_and_invariant_lines :
    let B : Matrix (Fin 2) (Fin 2) ℝ := !![-2, 2; -1, 1]
    let T : End ℝ R2 := Matrix.toLin' B
    let E₀ := Submodule.span ℝ {(![1, 1] : R2)}
    let E₁ := Submodule.span ℝ {(![2, 1] : R2)}
    let S : Matrix (Fin 2) (Fin 2) ℝ := !![1, 2; 1, 1]
    T.charpoly = X * (X + 1) ∧ (∀ μ : ℝ, T.HasEigenvalue μ ↔ μ = 0 ∨ μ = -1) ∧
      T.eigenspace 0 = E₀ ∧ T.eigenspace (-1) = E₁ ∧ IsUnit S ∧
      S⁻¹ * B * S = Matrix.diagonal ![0, -1] ∧
      ∀ W : Submodule ℝ R2, (W ∈ T.invtSubmodule ∧ finrank ℝ W = 1) ↔ W = E₀ ∨ W = E₁ := by
  intro B T E₀ E₁ S
  have h_apply (v : R2) : T v = ![-2 * v 0 + 2 * v 1, -v 0 + v 1] := by
    ext i
    fin_cases i <;>
      simp [T, B, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have h_trace : B.trace = -1 := by
    norm_num [B, Matrix.trace, Fin.sum_univ_two]
  have h_det : B.det = 0 := by
    norm_num [B, Matrix.det_fin_two_of]
  have h_poly : T.charpoly = X * (X + 1) := by
    rw [← LinearMap.charpoly_toMatrix T (Pi.basisFun ℝ (Fin 2)), LinearMap.toMatrix_eq_toMatrix',
      show T = Matrix.toLin' B by rfl, LinearMap.toMatrix'_toLin', Matrix.charpoly_fin_two, h_trace, h_det]
    simp
    ring
  have h_values (μ : ℝ) : T.HasEigenvalue μ ↔ μ = 0 ∨ μ = -1 := by
    rw [End.hasEigenvalue_iff_isRoot_charpoly, h_poly]
    simp only [Polynomial.IsRoot, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_add,
      Polynomial.eval_one, mul_eq_zero]
    constructor <;> rintro (h | h)
    · exact .inl h
    · right
      linarith
    · exact .inl h
    · right
      linarith
  have h_E₀ : T.eigenspace 0 = E₀ := by
    ext v
    change v ∈ T.eigenspace 0 ↔ v ∈ Submodule.span ℝ {(![1, 1] : R2)}
    rw [End.mem_eigenspace_iff, Submodule.mem_span_singleton]
    constructor
    · intro h
      have h_second := congrFun h (1 : Fin 2)
      simp [h_apply, Pi.smul_apply] at h_second
      refine ⟨v 1, ?_⟩
      ext i
      fin_cases i <;> simp [Pi.smul_apply]
      linarith
    · rintro ⟨a, rfl⟩
      rw [h_apply]
      ext i
      fin_cases i <;> simp [Pi.smul_apply]
  have h_E₁ : T.eigenspace (-1) = E₁ := by
    ext v
    change v ∈ T.eigenspace (-1) ↔ v ∈ Submodule.span ℝ {(![2, 1] : R2)}
    rw [End.mem_eigenspace_iff, Submodule.mem_span_singleton]
    constructor
    · intro h
      have h_second := congrFun h (1 : Fin 2)
      simp [h_apply, Pi.smul_apply] at h_second
      refine ⟨v 1, ?_⟩
      ext i
      fin_cases i <;> simp [Pi.smul_apply]
      linarith
    · rintro ⟨a, rfl⟩
      rw [h_apply]
      ext i
      fin_cases i <;> simp [Pi.smul_apply] <;> ring
  have h_det_S : IsUnit S.det := by
    norm_num [S, Matrix.det_fin_two_of, isUnit_iff_ne_zero]
  have h_products : B * S = S * Matrix.diagonal ![0, -1] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [S, B, Matrix.mul_apply, Matrix.diagonal_apply, Fin.sum_univ_two]
  have h_diag : S⁻¹ * B * S = Matrix.diagonal ![0, -1] := by
    rw [Matrix.mul_assoc, h_products, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ h_det_S, one_mul]
  have h_nonzero₀ : (![1, 1] : R2) ≠ 0 := by
    intro h
    have h_entry := congrFun h (0 : Fin 2)
    norm_num at h_entry
  have h_nonzero₁ : (![2, 1] : R2) ≠ 0 := by
    intro h
    have h_entry := congrFun h (1 : Fin 2)
    norm_num at h_entry
  have h_dim₀ : finrank ℝ E₀ = 1 := finrank_span_singleton h_nonzero₀
  have h_dim₁ : finrank ℝ E₁ = 1 := finrank_span_singleton h_nonzero₁
  refine ⟨h_poly, h_values, h_E₀, h_E₁, (Matrix.isUnit_iff_isUnit_det S).mpr h_det_S, h_diag,
    fun W => ?_⟩
  constructor
  · rintro ⟨h_invariant, h_dimension⟩
    have h_nonzero : W ≠ ⊥ := by
      intro h
      rw [h, finrank_bot] at h_dimension
      contradiction
    obtain ⟨v, h_v, h_v_nonzero⟩ := W.ne_bot_iff.mp h_nonzero
    have h_span : Submodule.span ℝ {v} = W := by
      apply Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem v W).2 h_v)
      rw [h_dimension, finrank_span_singleton h_v_nonzero]
    obtain ⟨μ, h_eigen, _⟩ := (invariant_line_iff_eigenvector T v h_v_nonzero).mp (by
      rw [h_span]
      exact h_invariant)
    have h_le : W ≤ T.eigenspace μ :=
      h_span ▸ (Submodule.span_singleton_le_iff_mem v (T.eigenspace μ)).2 h_eigen.1
    rcases (h_values μ).mp (End.hasEigenvalue_of_hasEigenvector h_eigen) with hμ | hμ
    · rw [hμ, h_E₀] at h_le
      exact .inl (Submodule.eq_of_le_of_finrank_le h_le (by rw [h_dimension, h_dim₀]))
    · rw [hμ, h_E₁] at h_le
      exact .inr (Submodule.eq_of_le_of_finrank_le h_le (by rw [h_dimension, h_dim₁]))
  · rintro (rfl | rfl)
    · exact ⟨h_E₀ ▸ T.eigenspace_mem_invtSubmodule 0, h_dim₀⟩
    · exact ⟨h_E₁ ▸ T.eigenspace_mem_invtSubmodule (-1), h_dim₁⟩

local notation "R3" => Fin 3 → ℝ

/-- `ch06-ex02`. The parameter family has an eigenbasis precisely at `s = 0`.
  The eigenspace equations distinguish the repeated eigenvalue from the coincident case. -/
theorem parameter_matrix_diagonalizable_iff_zero (s : ℝ) :
    let A : Matrix (Fin 3) (Fin 3) ℝ := !![1, s, 1; 0, 1, 0; 0, 0, s]
    let T : End ℝ R3 := Matrix.toLin' A
    T.charpoly = (X - 1) ^ 2 * (X - C s) ∧ (∀ μ : ℝ, T.HasEigenvalue μ ↔ μ = 1 ∨ μ = s) ∧
      (∀ v : R3, v ∈ T.eigenspace 1 ↔ s * v 1 + v 2 = 0 ∧ (s - 1) * v 2 = 0) ∧
      (s ≠ 1 → ∀ v : R3, v ∈ T.eigenspace s ↔ v 1 = 0 ∧ v 2 = (s - 1) * v 0) ∧
      ((∃ b : Basis (Fin 3) ℝ R3, ∀ j, ∃ μ : ℝ, T.HasEigenvector μ (b j)) ↔ s = 0) ∧
      (s = 0 → ∃ b : Basis (Fin 3) ℝ R3, b 0 = ![1, 0, 0] ∧ b 1 = ![0, 1, 0] ∧
        b 2 = ![1, 0, -1] ∧ ∀ j, ∃ μ : ℝ, T.HasEigenvector μ (b j)) := by
  intro A T
  have h_apply (v : R3) : T v = ![v 0 + s * v 1 + v 2, v 1, s * v 2] := by
    ext i
    fin_cases i <;>
      simp [A, T, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.cons_val_two]
  have h_upper : A.BlockTriangular id := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | rfl | norm_num at hij
  have h_poly : T.charpoly = (X - 1) ^ 2 * (X - C s) := by
    rw [← LinearMap.charpoly_toMatrix T (Pi.basisFun ℝ (Fin 3)), LinearMap.toMatrix_eq_toMatrix',
      show T = Matrix.toLin' A by rfl, LinearMap.toMatrix'_toLin', Matrix.charpoly_of_upperTriangular A h_upper]
    simp [A, Fin.prod_univ_three, Matrix.cons_val_two, pow_two]
  have h_values (μ : ℝ) : T.HasEigenvalue μ ↔ μ = 1 ∨ μ = s := by
    rw [End.hasEigenvalue_iff_isRoot_charpoly, h_poly]
    simp [Polynomial.IsRoot, pow_two, mul_eq_zero, sub_eq_zero]
  have h_eigenspace₁ (v : R3) : v ∈ T.eigenspace 1 ↔
      s * v 1 + v 2 = 0 ∧ (s - 1) * v 2 = 0 := by
    rw [End.mem_eigenspace_iff, one_smul, h_apply]
    constructor
    · intro h
      have h_first := congrFun h (0 : Fin 3)
      have h_last := congrFun h (2 : Fin 3)
      simp at h_first h_last
      constructor <;> nlinarith only [h_first, h_last]
    · rintro ⟨h₁, h₂⟩
      ext i
      fin_cases i <;> simp
      all_goals nlinarith only [h₁, h₂]
  have h_eigenspace_s (h : s ≠ 1) (v : R3) : v ∈ T.eigenspace s ↔
      v 1 = 0 ∧ v 2 = (s - 1) * v 0 := by
    rw [End.mem_eigenspace_iff, h_apply]
    constructor
    · intro he
      have h_first := congrFun he (0 : Fin 3)
      have h_second := congrFun he (1 : Fin 3)
      simp [Pi.smul_apply] at h_first h_second
      have h_prod : (s - 1) * v 1 = 0 := by nlinarith only [h_second]
      have h_y := (mul_eq_zero.mp h_prod).resolve_left (sub_ne_zero.mpr h)
      rw [h_y, mul_zero, add_zero] at h_first
      exact ⟨h_y, by nlinarith only [h_first]⟩
    · rintro ⟨hy, hz⟩
      ext i
      fin_cases i <;> simp [Pi.smul_apply, hy]
      nlinarith only [hz]
  have h_basis (hs : s = 0) : ∃ b : Basis (Fin 3) ℝ R3,
      b 0 = ![1, 0, 0] ∧ b 1 = ![0, 1, 0] ∧ b 2 = ![1, 0, -1] ∧
      ∀ j, ∃ μ : ℝ, T.HasEigenvector μ (b j) := by
    let E := Pi.basisFun ℝ (Fin 3)
    let P : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, 1; 0, 1, 0; 0, 0, -1]
    have h_det : IsUnit P.det := by
      norm_num [P, Matrix.det_fin_three, Matrix.cons_val_two, isUnit_iff_ne_zero]
    let b := E.map (P.toLinearEquiv E h_det)
    have h_col (j : Fin 3) : b j = P.col j := by
      rw [show b = E.map (P.toLinearEquiv E h_det) by rfl, Basis.map_apply, Matrix.toLinearEquiv_apply]
      change (Matrix.toLin (Pi.basisFun ℝ (Fin 3)) (Pi.basisFun ℝ (Fin 3)) P) (E j) = _
      rw [Matrix.toLin_eq_toLin', show E j = Pi.single j 1 by exact Pi.basisFun_apply _ _ _,
        Matrix.toLin'_apply, Matrix.mulVec_single_one]
    have hb₀ : b 0 = ![1, 0, 0] := by rw [h_col]; ext i; fin_cases i <;> rfl
    have hb₁ : b 1 = ![0, 1, 0] := by rw [h_col]; ext i; fin_cases i <;> rfl
    have hb₂ : b 2 = ![1, 0, -1] := by rw [h_col]; ext i; fin_cases i <;> rfl
    refine ⟨b, hb₀, hb₁, hb₂, fun j => ?_⟩
    fin_cases j
    · refine ⟨1, ⟨(h_eigenspace₁ _).mpr ?_, b.ne_zero _⟩⟩
      change s * (b 0) 1 + (b 0) 2 = 0 ∧ (s - 1) * (b 0) 2 = 0
      rw [hb₀]
      norm_num [Matrix.cons_val_two]
    · refine ⟨1, ⟨(h_eigenspace₁ _).mpr ?_, b.ne_zero _⟩⟩
      change s * (b 1) 1 + (b 1) 2 = 0 ∧ (s - 1) * (b 1) 2 = 0
      rw [hb₁, hs]
      norm_num [Matrix.cons_val_two]
    · refine ⟨s, ⟨(h_eigenspace_s (by rw [hs]; norm_num) _).mpr ?_, b.ne_zero _⟩⟩
      change (b 2) 1 = 0 ∧ (b 2) 2 = (s - 1) * (b 2) 0
      rw [hb₂, hs]
      norm_num [Matrix.cons_val_two]
  refine ⟨h_poly, h_values, h_eigenspace₁, h_eigenspace_s, ?_, h_basis⟩
  constructor
  · rintro ⟨b, hb⟩
    by_contra h_nz
    let y : R3 →ₗ[ℝ] ℝ := LinearMap.proj 1
    let z : R3 →ₗ[ℝ] ℝ := LinearMap.proj 2
    by_cases h_eq : s = 1
    · have h_zero : y + z = 0 := b.ext fun j => by
        obtain ⟨μ, hμ⟩ := hb j
        have hμ₁ : μ = 1 := by simpa [h_eq] using (h_values μ).mp (End.hasEigenvalue_of_hasEigenvector hμ)
        have he := ((h_eigenspace₁ _).mp (hμ₁ ▸ hμ.1)).1
        simpa [y, z, h_eq] using he
      have h_entry := LinearMap.congr_fun h_zero ![0, 1, 0]
      norm_num [y, z, Matrix.cons_val_two] at h_entry
    · have h_zero : y = 0 := b.ext fun j => by
        obtain ⟨μ, hμ⟩ := hb j
        rcases (h_values μ).mp (End.hasEigenvalue_of_hasEigenvector hμ) with hμ₁ | hμs
        · have he := (h_eigenspace₁ _).mp (hμ₁ ▸ hμ.1)
          have hz := (mul_eq_zero.mp he.2).resolve_left (sub_ne_zero.mpr h_eq)
          rw [hz, add_zero] at he
          exact (mul_eq_zero.mp he.1).resolve_left h_nz
        · exact ((h_eigenspace_s h_eq _).mp (hμs ▸ hμ.1)).1
      have h_entry := LinearMap.congr_fun h_zero ![0, 1, 0]
      norm_num [y] at h_entry
  · intro hs
    obtain ⟨b, _, _, _, h_eigen⟩ := h_basis hs
    exact ⟨b, h_eigen⟩

/-- 三维更新的换基. The update has an explicit eigenbasis and formula for every
  iterate. Its mixed-eigenvalue invariant plane is not any one eigenspace. -/
theorem three_dimensional_update_eigenbasis_and_powers :
    let A : Matrix (Fin 3) (Fin 3) ℝ := !![2, 0, 1; 0, 2, -1; 0, 0, 3]
    let T : End ℝ R3 := Matrix.toLin' A
    let S : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, 1; 0, 1, -1; 0, 0, 1]
    let W := Submodule.span ℝ {(![1, 0, 0] : R3), (![1, -1, 1] : R3)}
    (∀ v : R3, T v = ![2 * v 0 + v 2, 2 * v 1 - v 2, 3 * v 2]) ∧
      T.charpoly = (X - 2) ^ 2 * (X - 3) ∧ (∀ μ : ℝ, T.HasEigenvalue μ ↔ μ = 2 ∨ μ = 3) ∧
      (∀ v : R3, v ∈ T.eigenspace 2 ↔ v 2 = 0) ∧
      (∀ v : R3, v ∈ T.eigenspace 3 ↔ v 0 = v 2 ∧ v 1 = -v 2) ∧
      (∃ b : Basis (Fin 3) ℝ R3, (∀ j, b j = S.col j) ∧ IsUnit S ∧
        S⁻¹ * A * S = Matrix.diagonal ![2, 2, 3] ∧
        LinearMap.toMatrix b b T = Matrix.diagonal ![2, 2, 3]) ∧
      (∀ v : R3, v = (v 0 - v 2) • ![1, 0, 0] + (v 1 + v 2) • ![0, 1, 0] +
        v 2 • ![1, -1, 1]) ∧
      (∀ (n : ℕ) (v : R3), (T ^ n) v =
        ![(2 : ℝ) ^ n * (v 0 - v 2) + 3 ^ n * v 2,
          2 ^ n * (v 1 + v 2) - 3 ^ n * v 2, 3 ^ n * v 2]) ∧
      W ∈ T.invtSubmodule ∧ (∀ μ : ℝ, W ≠ T.eigenspace μ) := by
  intro A T S W
  have h_apply (v : R3) : T v = ![2 * v 0 + v 2, 2 * v 1 - v 2, 3 * v 2] := by
    ext i
    fin_cases i <;>
      simp [A, T, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
        Matrix.cons_val_two, sub_eq_add_neg]
  have h_upper : A.BlockTriangular id := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | rfl | norm_num at hij
  have h_poly : T.charpoly = (X - 2) ^ 2 * (X - 3) := by
    rw [← LinearMap.charpoly_toMatrix T (Pi.basisFun ℝ (Fin 3)), LinearMap.toMatrix_eq_toMatrix',
      show T = Matrix.toLin' A by rfl, LinearMap.toMatrix'_toLin', Matrix.charpoly_of_upperTriangular A h_upper]
    simp [A, Fin.prod_univ_three, Matrix.cons_val_two, pow_two, Polynomial.C_ofNat]
  have h_values (μ : ℝ) : T.HasEigenvalue μ ↔ μ = 2 ∨ μ = 3 := by
    rw [End.hasEigenvalue_iff_isRoot_charpoly, h_poly]
    simp [Polynomial.IsRoot, pow_two, mul_eq_zero, sub_eq_zero]
  have h_space₂ (v : R3) : v ∈ T.eigenspace 2 ↔ v 2 = 0 := by
    rw [End.mem_eigenspace_iff, h_apply]
    constructor
    · intro h
      have h_entry := congrFun h (0 : Fin 3)
      simpa [Pi.smul_apply] using h_entry
    · intro h
      ext i
      fin_cases i <;> simp [Pi.smul_apply, h]
  have h_space₃ (v : R3) : v ∈ T.eigenspace 3 ↔ v 0 = v 2 ∧ v 1 = -v 2 := by
    rw [End.mem_eigenspace_iff, h_apply]
    constructor
    · intro h
      have h₀ := congrFun h (0 : Fin 3)
      have h₁ := congrFun h (1 : Fin 3)
      simp [Pi.smul_apply] at h₀ h₁
      constructor <;> linarith
    · rintro ⟨h₀, h₁⟩
      ext i
      fin_cases i <;> simp [Pi.smul_apply, h₀, h₁]
      all_goals ring
  have h_det : IsUnit S.det := by
    norm_num [S, Matrix.det_fin_three, Matrix.cons_val_two]
  have h_unit : IsUnit S := (Matrix.isUnit_iff_isUnit_det S).mpr h_det
  have h_eigen_products : A * S = S * Matrix.diagonal ![2, 2, 3] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [A, S, Matrix.mul_apply, Matrix.diagonal_apply, Fin.sum_univ_three, Matrix.cons_val_two]
  have h_diag : S⁻¹ * A * S = Matrix.diagonal ![2, 2, 3] := by
    rw [Matrix.mul_assoc, h_eigen_products, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ h_det, one_mul]
  have h_li : LinearIndependent ℝ S.col := Matrix.linearIndependent_cols_of_isUnit h_unit
  let b := Basis.mk h_li (h_li.span_eq_top_of_card_eq_finrank' (by simp)).ge
  have h_col (j : Fin 3) : b j = S.col j := Basis.mk_apply _ _ j
  let E := Pi.basisFun ℝ (Fin 3)
  have h_S : E.toMatrix b = S := by
    ext i j
    simp [Basis.toMatrix_apply, Pi.basisFun_repr, E, h_col, Matrix.col_apply]
  have h_Sinv : b.toMatrix E = S⁻¹ := by
    symm
    apply Matrix.inv_eq_left_inv
    rw [← h_S, Basis.toMatrix_mul_toMatrix_flip]
  have h_std : LinearMap.toMatrix E E T = A := by
    rw [show LinearMap.toMatrix E E = LinearMap.toMatrix' from LinearMap.toMatrix_eq_toMatrix',
      show T = Matrix.toLin' A by rfl, LinearMap.toMatrix'_toLin']
  have h_b_matrix : LinearMap.toMatrix b b T = Matrix.diagonal ![2, 2, 3] := by
    rw [← basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix b E b E T, h_Sinv, h_std, h_S, h_diag]
  refine ⟨h_apply, h_poly, h_values, h_space₂, h_space₃, ⟨b, h_col, h_unit, h_diag, h_b_matrix⟩,
    ?_, ?_, ?_, ?_⟩
  · intro v
    ext i
    fin_cases i <;> simp [Pi.add_apply]
  · intro n v
    induction n with
    | zero =>
      ext i
      fin_cases i <;> simp [End.one_apply]
    | succ n ih =>
      rw [pow_succ', End.mul_apply, ih, h_apply]
      ext i
      fin_cases i <;> simp [pow_succ', Matrix.cons_val_two] <;> ring
  · rw [End.mem_invtSubmodule_iff_map_le, LinearMap.map_span, Submodule.span_le]
    rintro _ ⟨u, hu, rfl⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu
    rcases hu with rfl | rfl
    · have h_vec : (![1, 0, 0] : R3) ∈ W := Submodule.subset_span (by simp)
      have h_img : T (![1, 0, 0] : R3) = (2 : ℝ) • ![1, 0, 0] :=
        (h_space₂ _).mpr rfl |> End.mem_eigenspace_iff.mp
      rw [h_img]
      exact W.smul_mem _ h_vec
    · have h_vec : (![1, -1, 1] : R3) ∈ W := Submodule.subset_span (by simp)
      have h_img : T (![1, -1, 1] : R3) = (3 : ℝ) • ![1, -1, 1] :=
        (h_space₃ _).mpr ⟨rfl, rfl⟩ |> End.mem_eigenspace_iff.mp
      rw [h_img]
      exact W.smul_mem _ h_vec
  · intro μ hW
    have h_vec₁ : (![1, 0, 0] : R3) ∈ W := Submodule.subset_span (by simp)
    have h_vec₂ : (![1, -1, 1] : R3) ∈ W := Submodule.subset_span (by simp)
    have h₁ := congrFun (End.mem_eigenspace_iff.mp (hW ▸ h_vec₁)) (0 : Fin 3)
    have h₂ := congrFun (End.mem_eigenspace_iff.mp (hW ▸ h_vec₂)) (2 : Fin 3)
    norm_num [h_apply, Pi.smul_apply, Matrix.cons_val_two] at h₁ h₂
    linarith

private def quarter_turn_with_scale (K : Type*) [Field K] : End K (Fin 3 → K) :=
  Matrix.toLin' !![0, -1, 0; 1, 0, 0; 0, 0, 2]

private theorem quarter_turn_with_scale_apply (K : Type*) [Field K] (v : Fin 3 → K) :
    quarter_turn_with_scale K v = ![-v 1, v 0, 2 * v 2] := by
  ext i
  fin_cases i <;>
    simp [quarter_turn_with_scale, Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three, Matrix.cons_val_two]

private theorem quarter_turn_with_scale_charpoly (K : Type*) [Field K] :
    (quarter_turn_with_scale K).charpoly = (X ^ 2 + 1) * (X - C (2 : K)) := by
  rw [← LinearMap.charpoly_toMatrix (quarter_turn_with_scale K) (Pi.basisFun K (Fin 3)),
    LinearMap.toMatrix_eq_toMatrix', quarter_turn_with_scale, LinearMap.toMatrix'_toLin']
  simp [Matrix.charpoly, Matrix.det_fin_three, Matrix.charmatrix_apply_eq,
    Matrix.charmatrix_apply_ne, Matrix.cons_val_two, pow_two]
  ring

private theorem quarter_turn_with_scale_eigenvalue_iff (K : Type*) [Field K] (μ : K) :
    (quarter_turn_with_scale K).HasEigenvalue μ ↔ μ ^ 2 = -1 ∨ μ = 2 := by
  rw [End.hasEigenvalue_iff_isRoot_charpoly, quarter_turn_with_scale_charpoly]
  simp [Polynomial.IsRoot, mul_eq_zero, sub_eq_zero, add_eq_zero_iff_eq_neg]

private theorem quarter_turn_with_scale_eigenspace_two (K : Type*) [Field K] [CharZero K] :
    (quarter_turn_with_scale K).eigenspace 2 = Submodule.span K {(![0, 0, 1] : Fin 3 → K)} := by
  ext v
  rw [End.mem_eigenspace_iff, quarter_turn_with_scale_apply, Submodule.mem_span_singleton]
  constructor
  · intro h
    have h_first := congrFun h (0 : Fin 3)
    have h_second := congrFun h (1 : Fin 3)
    simp [Pi.smul_apply] at h_first h_second
    have h_prod : 5 * v 0 = 0 := by linear_combination h_second - 2 * h_first
    have hx : v 0 = 0 := (mul_eq_zero.mp h_prod).resolve_left (by norm_num)
    have hy : v 1 = 0 := by simpa [hx] using h_first
    refine ⟨v 2, ?_⟩
    ext i
    fin_cases i <;> simp [Pi.smul_apply, hx, hy]
  · rintro ⟨a, rfl⟩
    ext i
    fin_cases i <;> simp [Pi.smul_apply, Matrix.cons_val_two]

private theorem quarter_turn_with_scale_eigenspace_complex (μ : ℂ) (h_sq : μ ^ 2 = -1) :
    (quarter_turn_with_scale ℂ).eigenspace μ = Submodule.span ℂ {(![1, -μ, 0] : Fin 3 → ℂ)} := by
  have h_ne : μ ≠ 2 := by
    intro h
    rw [h] at h_sq
    norm_num at h_sq
  ext v
  rw [End.mem_eigenspace_iff, quarter_turn_with_scale_apply, Submodule.mem_span_singleton]
  constructor
  · intro h
    have h_first := congrFun h (0 : Fin 3)
    have h_third := congrFun h (2 : Fin 3)
    simp [Pi.smul_apply, Matrix.cons_val_two] at h_first h_third
    have hz := h_third.resolve_left h_ne.symm
    refine ⟨v 0, ?_⟩
    ext i
    fin_cases i
    · simp [Pi.smul_apply]
    · change v 0 * -μ = v 1
      rw [mul_neg, mul_comm (v 0) μ, ← h_first, neg_neg]
    · simp [Pi.smul_apply, hz]
  · rintro ⟨a, rfl⟩
    ext i
    fin_cases i
    · simp [Pi.smul_apply, mul_comm]
    · have h_arith : a = μ * (a * -μ) := by
        calc
          a = a * -(μ ^ 2) := by rw [h_sq, neg_neg, mul_one]
          _ = μ * (a * -μ) := by ring
      simpa [Pi.smul_apply] using h_arith
    · simp [Pi.smul_apply]

/-- `ch06-ex03`. The quarter turn with a scaled third coordinate is diagonalizable
  after complexification. The real rotation plane is invariant and contains no eigenvector. -/
theorem scaled_rotation_real_and_complex_eigen_data :
    let T := quarter_turn_with_scale ℝ
    let Tℂ := quarter_turn_with_scale ℂ
    let W := LinearMap.ker (LinearMap.proj 2 : R3 →ₗ[ℝ] ℝ)
    (∀ v : R3, T v = ![-v 1, v 0, 2 * v 2]) ∧
      (∀ v : Fin 3 → ℂ, Tℂ v = ![-v 1, v 0, 2 * v 2]) ∧
      T.charpoly = (X ^ 2 + 1) * (X - 2) ∧ Tℂ.charpoly = (X ^ 2 + 1) * (X - 2) ∧
      (∃ e : (ℂ ⊗[ℝ] R3) ≃ₗ[ℂ] (Fin 3 → ℂ), e.conj (T.baseChange ℂ) = Tℂ) ∧
      (∀ μ : ℝ, T.HasEigenvalue μ ↔ μ = 2) ∧
      (∀ μ : ℂ, Tℂ.HasEigenvalue μ ↔ μ = Complex.I ∨ μ = -Complex.I ∨ μ = 2) ∧
      T.eigenspace 2 = Submodule.span ℝ {(![0, 0, 1] : R3)} ∧
      Tℂ.eigenspace 2 = Submodule.span ℂ {(![0, 0, 1] : Fin 3 → ℂ)} ∧
      (∀ μ : ℂ, (μ = Complex.I ∨ μ = -Complex.I) →
        Tℂ.eigenspace μ = Submodule.span ℂ {(![1, -μ, 0] : Fin 3 → ℂ)}) ∧
      (¬ ∃ b : Basis (Fin 3) ℝ R3, ∀ j, ∃ μ : ℝ, T.HasEigenvector μ (b j)) ∧
      (∃ b : Basis (Fin 3) ℂ (Fin 3 → ℂ), ∀ j, ∃ μ : ℂ, Tℂ.HasEigenvector μ (b j)) ∧
      (∀ v : R3, v ∈ W ↔ v 2 = 0) ∧ finrank ℝ W = 2 ∧ W ∈ T.invtSubmodule ∧
      ∀ v ∈ W, ∀ μ : ℝ, ¬ T.HasEigenvector μ v := by
  intro T Tℂ W
  have h_values_R (μ : ℝ) : T.HasEigenvalue μ ↔ μ = 2 := by
    rw [show T = quarter_turn_with_scale ℝ by rfl, quarter_turn_with_scale_eigenvalue_iff]
    have h_no : μ ^ 2 ≠ -1 := by nlinarith [sq_nonneg μ]
    simp [h_no]
  have h_values_C (μ : ℂ) : Tℂ.HasEigenvalue μ ↔ μ = Complex.I ∨ μ = -Complex.I ∨ μ = 2 := by
    rw [show Tℂ = quarter_turn_with_scale ℂ by rfl, quarter_turn_with_scale_eigenvalue_iff,
      complex_square_eq_neg_one, or_assoc]
  have h_E_R : T.eigenspace 2 = Submodule.span ℝ {(![0, 0, 1] : R3)} :=
    quarter_turn_with_scale_eigenspace_two ℝ
  have h_W (v : R3) : v ∈ W ↔ v 2 = 0 := Iff.rfl
  refine ⟨quarter_turn_with_scale_apply ℝ, quarter_turn_with_scale_apply ℂ, ?_, ?_, ?_, h_values_R,
    h_values_C, h_E_R, quarter_turn_with_scale_eigenspace_two ℂ, ?_, ?_, ?_, h_W, ?_, ?_, ?_⟩
  · simpa only [Polynomial.C_ofNat] using quarter_turn_with_scale_charpoly ℝ
  · simpa only [Polynomial.C_ofNat] using quarter_turn_with_scale_charpoly ℂ
  · let A : Matrix (Fin 3) (Fin 3) ℝ := !![0, -1, 0; 1, 0, 0; 0, 0, 2]
    let B : Matrix (Fin 3) (Fin 3) ℂ := !![0, -1, 0; 1, 0, 0; 0, 0, 2]
    have h_map : A.map (algebraMap ℝ ℂ) = B := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [A, B, Matrix.cons_val_two, map_ofNat]
    obtain ⟨e, he⟩ := complexification_matrix_coordinates A
    exact ⟨e, he.trans (congrArg Matrix.toLin' h_map)⟩
  · exact fun μ h => quarter_turn_with_scale_eigenspace_complex μ ((complex_square_eq_neg_one μ).mpr h)
  · rintro ⟨b, h_basis⟩
    let fst : R3 →ₗ[ℝ] ℝ := LinearMap.proj 0
    have h_zero : fst = 0 := b.ext fun j => by
      obtain ⟨μ, hμ⟩ := h_basis j
      have h_eq := (h_values_R μ).mp (End.hasEigenvalue_of_hasEigenvector hμ)
      have h_e : b j ∈ T.eigenspace 2 := h_eq ▸ hμ.1
      rw [h_E_R, Submodule.mem_span_singleton] at h_e
      obtain ⟨a, ha⟩ := h_e
      rw [← ha]
      simp [fst]
    have h_entry := LinearMap.congr_fun h_zero ![1, 0, 0]
    norm_num [fst] at h_entry
  · let values : Fin 3 → ℂ := ![2, Complex.I, -Complex.I]
    have h_inj : Function.Injective values := by
      intro i j h
      have h_im := congrArg Complex.im h
      fin_cases i <;> fin_cases j <;> first | rfl | norm_num [values, Matrix.cons_val_two] at h_im
    have h_eigenvalue (j : Fin 3) : Tℂ.HasEigenvalue (values j) := by
      apply (h_values_C _).mpr
      fin_cases j <;> simp [values, Matrix.cons_val_two]
    choose v hv using fun j => (h_eigenvalue j).exists_hasEigenvector
    have h_li := Tℂ.eigenvectors_linearIndependent' values h_inj v hv
    let b := Basis.mk h_li (h_li.span_eq_top_of_card_eq_finrank' (by simp)).ge
    refine ⟨b, fun j => ⟨values j, ?_⟩⟩
    simpa [b, Basis.mk_apply] using hv j
  · let proj : R3 →ₗ[ℝ] ℝ := LinearMap.proj 2
    have h_surj : Function.Surjective proj := by
      intro a
      exact ⟨![0, 0, a], rfl⟩
    have h_dim := proj.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr h_surj, finrank_top, Module.finrank_self,
      Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h_dim
    change finrank ℝ (LinearMap.ker proj) = 2
    omega
  · rw [End.mem_invtSubmodule_iff_forall_mem_of_mem]
    intro v hv
    have hz := (h_W v).mp hv
    apply (h_W (T v)).mpr
    rw [quarter_turn_with_scale_apply, Matrix.cons_val_two]
    simp [hz]
  · intro v hv μ hμ
    have h_eq := (h_values_R μ).mp (End.hasEigenvalue_of_hasEigenvector hμ)
    have h_e : v ∈ T.eigenspace 2 := h_eq ▸ hμ.1
    rw [h_E_R, Submodule.mem_span_singleton] at h_e
    obtain ⟨a, rfl⟩ := h_e
    have ha : a = 0 := by
      simpa [Pi.smul_apply, Matrix.cons_val_two] using (h_W _).mp hv
    exact hμ.2 (by simp [ha])

end RealMatrixExercises

section IdempotentExercise

open Polynomial

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- `ch06-ex04`. The kernel and range give the unique eigenspace decomposition of an
  idempotent. Its characteristic polynomial has one factor per dimension of the two summands. -/
theorem idempotent_eigenspace_decomposition_and_charpoly (T : End K V) (hT : IsIdempotentElem T) :
    T.eigenspace 1 = LinearMap.range T ∧
      (∀ v : V, (v - T v) + T v = v ∧ v - T v ∈ T.eigenspace 0 ∧ T v ∈ T.eigenspace 1 ∧
        ∃! w : T.eigenspace 0 × T.eigenspace 1, (w.1 : V) + (w.2 : V) = v) ∧
      (⨆ μ : K, T.eigenspace μ) = ⊤ ∧
      T.charpoly = X ^ (finrank K V - finrank K (LinearMap.range T)) *
        (X - 1) ^ finrank K (LinearMap.range T) := by
  have h₀ : T.eigenspace 0 = LinearMap.ker T := End.eigenspace_zero T
  have h₁ : T.eigenspace 1 = LinearMap.range T := by
    ext v
    rw [End.mem_eigenspace_iff, one_smul, LinearMap.IsIdempotentElem.mem_range_iff hT]
  have h_split (v : V) : T (T v) = T v := LinearMap.congr_fun (show T * T = T from hT) v
  have h_complement : IsCompl (T.eigenspace 0) (T.eigenspace 1) := by
    rw [h₀, h₁]
    exact (LinearMap.IsIdempotentElem.isCompl hT).symm
  refine ⟨h₁, ?_, ?_, ?_⟩
  · intro v
    refine ⟨sub_add_cancel v (T v), ?_, ?_, Submodule.existsUnique_add_of_isCompl_prod h_complement v⟩
    · rw [h₀, LinearMap.mem_ker, map_sub, h_split, sub_self]
    · rw [h₁]
      exact LinearMap.mem_range_self _ _
  · apply top_unique
    rw [← h_complement.sup_eq_top]
    exact sup_le (le_iSup T.eigenspace 0) (le_iSup T.eigenspace 1)
  · have h_dim := T.finrank_range_add_finrank_ker
    have h_ker_dim : finrank K (LinearMap.ker T) = finrank K V - finrank K (LinearMap.range T) := by
      omega
    have h_char := congrArg LinearMap.charpoly (LinearMap.IsIdempotentElem.isProj_range _ hT).eq_conj_prodMap
    rw [LinearEquiv.charpoly_conj, LinearMap.charpoly_prodMap, ← Module.End.one_eq_id,
      LinearMap.charpoly_one, LinearMap.charpoly_zero, h_ker_dim, mul_comm] at h_char
    exact h_char

end IdempotentExercise

end MathLibrary.LinearAlgebra
