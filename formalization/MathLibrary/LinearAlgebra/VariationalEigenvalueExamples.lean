import MathLibrary.LinearAlgebra.VariationalEigenvalues
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.LinearAlgebra.Eigenspace.Matrix
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# Variational eigenvalue examples

Concrete matrices use the standard real Euclidean coordinates. The variational
claims quantify over arbitrary subspaces in those coordinates.
-/

open scoped Matrix InnerProductSpace BigOperators
open Matrix Module Set

namespace MathLibrary.LinearAlgebra.VariationalEigenvalues

private theorem euclidean_finrank (n : ℕ) : finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := by
  rw [finrank_euclideanSpace, Fintype.card_fin]

private theorem diagonal_symmetric {n : ℕ} (d : Fin n → ℝ) : (Matrix.diagonal d).toEuclideanLin.IsSymmetric :=
  Matrix.isHermitian_iff_isSymmetric.mp (Matrix.isHermitian_diagonal d)

private theorem matrix_basis_eigenvector {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} {A : E →ₗ[ℝ] E} (b : OrthonormalBasis (Fin n) ℝ E) {d : Fin n → ℝ}
    (hd : A.toMatrix b.toBasis b.toBasis = Matrix.diagonal d) (i : Fin n) : A (b i) = d i • b i := by
  have he := (hasEigenvector_toLin_diagonal d i b.toBasis).apply_eq_smul
  rw [← hd, Matrix.toLin_toMatrix] at he
  exact he

private theorem diagonal_basis_eigenvector {n : ℕ} (d : Fin n → ℝ) (i : Fin n) :
    Matrix.toEuclideanLin (Matrix.diagonal d) (EuclideanSpace.basisFun (Fin n) ℝ i) =
      d i • EuclideanSpace.basisFun (Fin n) ℝ i := by
  rw [Matrix.toEuclideanLin_eq_toLin_orthonormal]
  exact (hasEigenvector_toLin_diagonal d i (EuclideanSpace.basisFun (Fin n) ℝ).toBasis).apply_eq_smul

@[simp] private theorem vector_three_last (a b c : ℝ) : (![a, b, c] : Fin 3 → ℝ) 2 = c := rfl
@[simp] private theorem vector_four_third (a b c d : ℝ) : (![a, b, c, d] : Fin 4 → ℝ) 2 = c := rfl
@[simp] private theorem vector_four_last (a b c d : ℝ) : (![a, b, c, d] : Fin 4 → ℝ) 3 = d := rfl

private theorem monotone_fin_three_of_adjacent (d : Fin 3 → ℝ) (h₀ : d 0 ≤ d 1) (h₁ : d 1 ≤ d 2) :
    Monotone d := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> first | exact h₀ | exact h₁ | exact h₀.trans h₁ | exact le_rfl | contradiction

private theorem monotone_fin_four_of_adjacent (d : Fin 4 → ℝ) (h₀ : d 0 ≤ d 1) (h₁ : d 1 ≤ d 2)
    (h₂ : d 2 ≤ d 3) : Monotone d := by
  intro i j hij
  fin_cases i <;> fin_cases j <;>
    first | exact h₀ | exact h₁ | exact h₂ | exact h₀.trans h₁ | exact h₁.trans h₂ |
      exact h₀.trans (h₁.trans h₂) | exact le_rfl | contradiction

/-- The middle eigenvalue in Example 35.2 attains the two variational bounds
on the stated coordinate planes, with arbitrary two-dimensional competitors. -/
theorem avoid_steepest_direction :
    let d : Fin 3 → ℝ := ![-2, 1, 7]
    let A := (Matrix.diagonal d).toEuclideanLin
    let b := EuclideanSpace.basisFun (Fin 3) ℝ
    ascending_eigenvalue (diagonal_symmetric d) (euclidean_finrank 3) 1 = 1 ∧
      IsLeast (subspace_max_rayleigh A '' {L : Submodule ℝ (EuclideanSpace ℝ (Fin 3)) | finrank ℝ L = 2}) 1 ∧
      IsGreatest (subspace_min_rayleigh A '' {L : Submodule ℝ (EuclideanSpace ℝ (Fin 3)) | finrank ℝ L = 2}) 1 ∧
      subspace_max_rayleigh A (lower_eigenspan b 1) = 1 ∧ subspace_min_rayleigh A (upper_eigenspan b 1) = 1 := by
  dsimp only
  let d : Fin 3 → ℝ := ![-2, 1, 7]
  let A := (Matrix.diagonal d).toEuclideanLin
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  have hmono : Monotone d := monotone_fin_three_of_adjacent _ (by norm_num [d]) (by norm_num [d])
  have he := diagonal_basis_eigenvector d
  obtain ⟨hm, hM⟩ := courant_fischer_in_eigenbasis A b d hmono he 1
  obtain ⟨hlow, hupp⟩ := eigenspan_rayleigh_extrema A b d hmono he 1
  exact ⟨ascending_eigenvalue_eq_of_eigenbasis (diagonal_symmetric d) (euclidean_finrank 3) b d hmono he 1,
    hm, hM, hlow.csSup_eq, hupp.csInf_eq⟩

/-- For the four-dimensional diagonal example, all two-dimensional subspaces
have minimum Rayleigh value at most four, with equality at the last two axes. -/
theorem trial_plane_rayleigh_maximin :
    let d : Fin 4 → ℝ := ![-3, -1, 4, 8]
    let A := (Matrix.diagonal d).toEuclideanLin
    let b := EuclideanSpace.basisFun (Fin 4) ℝ
    IsGreatest (subspace_min_rayleigh A '' {L : Submodule ℝ (EuclideanSpace ℝ (Fin 4)) | finrank ℝ L = 2}) 4 ∧
      finrank ℝ (upper_eigenspan b 2) = 2 ∧ subspace_min_rayleigh A (upper_eigenspan b 2) = 4 := by
  dsimp only
  let d : Fin 4 → ℝ := ![-3, -1, 4, 8]
  let A := (Matrix.diagonal d).toEuclideanLin
  let b := EuclideanSpace.basisFun (Fin 4) ℝ
  have hmono : Monotone d := monotone_fin_four_of_adjacent _ (by norm_num [d])
    (by norm_num [d]) (by norm_num [d])
  have he := diagonal_basis_eigenvector d
  exact ⟨(courant_fischer_in_eigenbasis A b d hmono he 2).2, (eigenspan_dimensions b 2).2,
    (eigenspan_rayleigh_extrema A b d hmono he 2).2.csInf_eq⟩

private theorem weyl_middle_bounds {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {A B : E →ₗ[ℝ] E} (hA : A.IsSymmetric) (hB : B.IsSymmetric)
    (hn : finrank ℝ E = 3) :
    let a := ascending_eigenvalue hA hn
    let b := ascending_eigenvalue hB hn
    let t := ascending_eigenvalue (hA.add hB) hn (1 : Fin 3)
    max (a 0 + b 1) (a 1 + b 0) ≤ t ∧ t ≤ min (a 1 + b 2) (a 2 + b 1) := by
  dsimp only
  exact ⟨max_le (weyl_eigenvalue_lower hA hB hn 0 1 (by decide))
    (weyl_eigenvalue_lower hA hB hn 1 0 (by decide)),
    le_min (weyl_eigenvalue_upper hA hB hn 1 2 (by decide)) (weyl_eigenvalue_upper hA hB hn 2 1 (by decide))⟩

/-- Example 35.6, with both same-index estimates, both Weyl bounds using the
middle indices, and the improved actual interval. -/
theorem three_dimensional_weyl_example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {A B : E →ₗ[ℝ] E} (hA : A.IsSymmetric) (hB : B.IsSymmetric)
    (hn : finrank ℝ E = 3) (ha : ascending_eigenvalue hA hn = ![0, 1, 8])
    (hb : ascending_eigenvalue hB hn = ![-3, 2, 4]) :
    let c := ascending_eigenvalue (hA.add hB) hn
    c 0 ≤ 3 ∧ 3 ≤ c 2 ∧ -2 ≤ c 1 ∧ 2 ≤ c 1 ∧ c 1 ≤ 5 := by
  have hlow := weyl_eigenvalue_lower hA hB hn 1 1 (by decide)
  have hupp := weyl_eigenvalue_upper hA hB hn 1 1 (by decide)
  obtain ⟨hbase, _⟩ := weyl_same_index hA hB hn (1 : Fin 3)
  obtain ⟨hmin, hmax⟩ := weyl_middle_bounds hA hB hn
  rw [ha, hb] at hlow hupp hbase hmin hmax
  norm_num [max_def, min_def] at hlow hupp hbase hmin hmax
  exact ⟨hupp, hlow, hbase, hmin, hmax⟩

/-- For the third exercise these are the best bounds from the Weyl indices
that address the middle position. -/
theorem three_dimensional_weyl_exercise {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {A B : E →ₗ[ℝ] E} (hA : A.IsSymmetric) (hB : B.IsSymmetric)
    (hn : finrank ℝ E = 3) (ha : ascending_eigenvalue hA hn = ![0, 3, 9])
    (hb : ascending_eigenvalue hB hn = ![-5, 2, 7]) :
    let c := ascending_eigenvalue (hA.add hB) hn
    IsGreatest {x : ℝ | ∃ i j : Fin 3, i.val + j.val = 1 ∧
        x = ascending_eigenvalue hA hn i + ascending_eigenvalue hB hn j} 2 ∧
    IsLeast {x : ℝ | ∃ i j : Fin 3, i.val + j.val = 3 ∧
        x = ascending_eigenvalue hA hn i + ascending_eigenvalue hB hn j} 10 ∧
    2 ≤ c 1 ∧ c 1 ≤ 10 ∧ -5 ≤ c 0 ∧ c 2 ≤ 16 := by
  dsimp only
  rw [ha, hb]
  obtain ⟨hmin, hmax⟩ := weyl_middle_bounds hA hB hn
  rw [ha, hb] at hmin hmax
  norm_num [max_def, min_def] at hmin hmax
  have hfirst := weyl_eigenvalue_lower hA hB hn 0 0 (by decide)
  have hlast := weyl_eigenvalue_upper hA hB hn 2 2 (by decide)
  rw [ha, hb] at hfirst hlast
  norm_num at hfirst hlast
  refine ⟨⟨⟨0, 1, rfl, by norm_num⟩, ?_⟩, ⟨⟨1, 2, rfl, by norm_num⟩, ?_⟩, hmin, hmax, hfirst, hlast⟩
  · rintro _ ⟨i, j, hij, rfl⟩
    fin_cases i <;> fin_cases j <;> (norm_num at hij; try norm_num)
  · rintro _ ⟨i, j, hij, rfl⟩
    fin_cases i <;> fin_cases j <;> (norm_num at hij; try norm_num)

private noncomputable def matrix_column {n m : ℕ} (Q : Matrix (Fin n) (Fin m) ℝ) (j : Fin m) :
    EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun i => Q i j)

private theorem matrix_column_orthonormal {n m : ℕ} {Q : Matrix (Fin n) (Fin m) ℝ}
    (hQ : Qᵀ * Q = 1) : Orthonormal ℝ (matrix_column Q) := by
  rw [orthonormal_iff_ite]
  intro i j
  change (fun k => Q k j) ⬝ᵥ star (fun k => Q k i) = (1 : Matrix (Fin m) (Fin m) ℝ) i j
  rw [← hQ]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, Pi.star_apply, star_trivial, mul_comm]

private noncomputable def matrix_column_basis {n m : ℕ} {Q : Matrix (Fin n) (Fin m) ℝ}
    (hQ : Qᵀ * Q = 1) : OrthonormalBasis (Fin m) ℝ (Submodule.span ℝ (Set.range (matrix_column Q))) :=
  let b := Basis.span (matrix_column_orthonormal hQ).linearIndependent
  b.toOrthonormalBasis (by
    convert orthonormal_span (matrix_column_orthonormal hQ) using 1
    funext i
    exact Basis.span_apply _ i)

private theorem matrix_column_basis_apply {n m : ℕ} {Q : Matrix (Fin n) (Fin m) ℝ}
    (hQ : Qᵀ * Q = 1) (i : Fin m) :
    ((matrix_column_basis hQ i : Submodule.span ℝ (Set.range (matrix_column Q))) : EuclideanSpace ℝ (Fin n)) =
      matrix_column Q i := by
  let c := matrix_column_basis hQ
  have hb : c.toBasis = Basis.span (matrix_column_orthonormal hQ).linearIndependent :=
    by unfold c matrix_column_basis; apply Basis.toBasis_toOrthonormalBasis
  calc
    (c i : EuclideanSpace ℝ (Fin n)) = (c.toBasis i : EuclideanSpace ℝ (Fin n)) :=
      congrArg Subtype.val (congrFun c.coe_toBasis.symm i)
    _ = matrix_column Q i := by rw [hb]; exact Basis.coe_span_apply _ _

private theorem matrix_column_compression {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (Q : Matrix (Fin n) (Fin m) ℝ) (hQ : Qᵀ * Q = 1) :
    let U := Submodule.span ℝ (Set.range (matrix_column Q))
    let c := matrix_column_basis hQ
    (compression A.toEuclideanLin U).toMatrix c.toBasis c.toBasis = Qᵀ * A * Q := by
  intro U c
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  have hA : A.toEuclideanLin.toMatrix b.toBasis b.toBasis = A := by
    rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, LinearMap.toMatrix_toLin]
  have h : U.subtype.toMatrix c.toBasis b.toBasis = Q := by
    ext i j
    rw [LinearMap.toMatrix_apply, b.coe_toBasis_repr_apply]
    change (c j : EuclideanSpace ℝ (Fin n)) i = Q i j
    exact congrArg (fun x : EuclideanSpace ℝ (Fin n) => x i) (matrix_column_basis_apply hQ j)
  exact (compression_to_matrix A.toEuclideanLin U b c).trans
    (congrArg₂ (fun Q' A' => Q'ᵀ * A' * Q') h hA)

private theorem matrix_column_span_rows_eq {n m : ℕ} {Q : Matrix (Fin n) (Fin m) ℝ}
    {i j : Fin n} (hQ : ∀ k, Q i k = Q j k) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ Submodule.span ℝ (Set.range (matrix_column Q))) : x i = x j := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨k, rfl⟩ := hx
    exact hQ k
  | zero => rfl
  | add x y _ _ hx hy =>
    change x i + y i = x j + y j
    rw [hx, hy]
  | smul a x _ hx =>
    change a * x i = a * x j
    rw [hx]

private theorem diagonal_frame_not_invariant {n m : ℕ} (d : Fin n → ℝ)
    (Q : Matrix (Fin n) (Fin m) ℝ) {i j : Fin n} (hQ : ∀ k, Q i k = Q j k)
    (hd : d i ≠ d j) (k : Fin m) (hne : Q j k ≠ 0) :
    ¬ ∀ x ∈ Submodule.span ℝ (Set.range (matrix_column Q)), (Matrix.diagonal d).toEuclideanLin x ∈
      Submodule.span ℝ (Set.range (matrix_column Q)) := by
  intro h
  have he := matrix_column_span_rows_eq hQ (h (matrix_column Q k) (Submodule.subset_span (mem_range_self k)))
  rw [Matrix.toLpLin_apply] at he
  change (Matrix.diagonal d *ᵥ (fun i => Q i k)) i = (Matrix.diagonal d *ᵥ (fun i => Q i k)) j at he
  simp only [Matrix.mulVec, dotProduct, Matrix.diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, if_true] at he
  rw [hQ k] at he
  exact hd ((mul_left_inj' hne).mp he)

private theorem ascending_eigenvalues_of_permuted_diagonal {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {n : ℕ}
    {A : E →ₗ[ℝ] E} (hA : A.IsSymmetric) (hn : finrank ℝ E = n)
    (b : OrthonormalBasis (Fin n) ℝ E) {d : Fin n → ℝ}
    (hDiag : A.toMatrix b.toBasis b.toBasis = Matrix.diagonal d) (σ : Equiv.Perm (Fin n))
    (hmono : Monotone (d ∘ σ)) : ascending_eigenvalue hA hn = d ∘ σ := by
  funext i
  refine ascending_eigenvalue_eq_of_eigenbasis hA hn (b.reindex σ.symm) _ hmono ?_ i
  intro j
  rw [OrthonormalBasis.reindex_apply, Equiv.symm_symm]
  exact matrix_basis_eigenvector b hDiag (σ j)

private theorem inverse_sqrt_two_sq : (√(2 : ℝ))⁻¹ * (√(2 : ℝ))⁻¹ = 1 / 2 := by
  rw [← pow_two, inv_pow, Real.sq_sqrt (by norm_num), one_div]

private theorem inverse_sqrt_two_ne : (√(2 : ℝ))⁻¹ ≠ 0 :=
  inv_ne_zero (Real.sqrt_ne_zero'.mpr (by norm_num))

/-- Example 35.4 uses the stated rotated plane and gives the actual compressed
matrix and its ordered spectrum, while that plane fails invariance. -/
theorem diagonal_three_rotated_compression :
    let Q : Matrix (Fin 3) (Fin 2) ℝ := !![(√2)⁻¹, 0; 0, 1; (√2)⁻¹, 0]
    let A := (Matrix.diagonal (![0, 2, 5] : Fin 3 → ℝ)).toEuclideanLin
    ∃ (U : Submodule ℝ (EuclideanSpace ℝ (Fin 3))) (b : OrthonormalBasis (Fin 2) ℝ U),
      (∀ j, (b j : EuclideanSpace ℝ (Fin 3)) = WithLp.toLp 2 (fun i => Q i j)) ∧
      (compression A U).toMatrix b.toBasis b.toBasis = Matrix.diagonal (![5 / 2, 2] : Fin 2 → ℝ) ∧
      ascending_eigenvalue (compression_is_symmetric (diagonal_symmetric ![0, 2, 5]) U)
        (by rw [Module.finrank_eq_card_basis b.toBasis, Fintype.card_fin]) = ![2, 5 / 2] ∧
      ¬ ∀ x ∈ U, A x ∈ U := by
  dsimp only
  let Q : Matrix (Fin 3) (Fin 2) ℝ := !![(√2)⁻¹, 0; 0, 1; (√2)⁻¹, 0]
  let d : Fin 3 → ℝ := ![0, 2, 5]
  have hQ : Qᵀ * Q = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Q, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_succ, inverse_sqrt_two_sq]
  let U := Submodule.span ℝ (Set.range (matrix_column Q))
  let b := matrix_column_basis hQ
  have hD : Qᵀ * Matrix.diagonal d * Q = Matrix.diagonal (![5 / 2, 2] : Fin 2 → ℝ) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Q, d, Matrix.mul_apply, Matrix.mul_diagonal, Matrix.diagonal_apply, Fin.sum_univ_succ]
    all_goals nlinarith only [inverse_sqrt_two_sq]
  have hC := (matrix_column_compression (Matrix.diagonal d) Q hQ).trans hD
  refine ⟨U, b, matrix_column_basis_apply hQ, hC, ?_, ?_⟩
  · have h := ascending_eigenvalues_of_permuted_diagonal (compression_is_symmetric (diagonal_symmetric d) U)
      (by rw [Module.finrank_eq_card_basis b.toBasis, Fintype.card_fin]) b hC (Equiv.swap 0 1) ?_
    · exact h.trans (by funext i; fin_cases i <;> rfl)
    · intro i j hij
      fin_cases i <;> fin_cases j <;> (try contradiction) <;> norm_num [Function.comp_apply, Equiv.swap_apply_def]
  · exact diagonal_frame_not_invariant d Q (i := 0) (j := 2)
      (by intro k; fin_cases k <;> rfl) (by norm_num [d]) 0 inverse_sqrt_two_ne

/-- Exercise 35.2 uses the actual two stated mixed coordinates and gives the
matrix `diag(4,3)`, the ordered spectrum `(3,4)`, and failure of invariance. -/
theorem diagonal_four_rotated_compression :
    let Q : Matrix (Fin 4) (Fin 2) ℝ := !![(√2)⁻¹, 0; 0, (√2)⁻¹; 0, (√2)⁻¹; (√2)⁻¹, 0]
    let A := (Matrix.diagonal (![0, 2, 4, 8] : Fin 4 → ℝ)).toEuclideanLin
    ∃ (U : Submodule ℝ (EuclideanSpace ℝ (Fin 4))) (b : OrthonormalBasis (Fin 2) ℝ U),
      (∀ j, (b j : EuclideanSpace ℝ (Fin 4)) = WithLp.toLp 2 (fun i => Q i j)) ∧
      (compression A U).toMatrix b.toBasis b.toBasis = Matrix.diagonal (![4, 3] : Fin 2 → ℝ) ∧
      ascending_eigenvalue (compression_is_symmetric (diagonal_symmetric ![0, 2, 4, 8]) U)
        (by rw [Module.finrank_eq_card_basis b.toBasis, Fintype.card_fin]) = ![3, 4] ∧
      ¬ ∀ x ∈ U, A x ∈ U := by
  dsimp only
  let Q : Matrix (Fin 4) (Fin 2) ℝ := !![(√2)⁻¹, 0; 0, (√2)⁻¹; 0, (√2)⁻¹; (√2)⁻¹, 0]
  let d : Fin 4 → ℝ := ![0, 2, 4, 8]
  have hQ : Qᵀ * Q = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Q, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_succ, inverse_sqrt_two_sq]
  let U := Submodule.span ℝ (Set.range (matrix_column Q))
  let b := matrix_column_basis hQ
  have hD : Qᵀ * Matrix.diagonal d * Q = Matrix.diagonal (![4, 3] : Fin 2 → ℝ) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Q, d, Matrix.mul_apply, Matrix.mul_diagonal, Matrix.diagonal_apply, Fin.sum_univ_succ]
    all_goals nlinarith only [inverse_sqrt_two_sq]
  have hC := (matrix_column_compression (Matrix.diagonal d) Q hQ).trans hD
  refine ⟨U, b, matrix_column_basis_apply hQ, hC, ?_, ?_⟩
  · have h := ascending_eigenvalues_of_permuted_diagonal (compression_is_symmetric (diagonal_symmetric d) U)
      (by rw [Module.finrank_eq_card_basis b.toBasis, Fintype.card_fin]) b hC (Equiv.swap 0 1) ?_
    · exact h.trans (by funext i; fin_cases i <;> rfl)
    · intro i j hij
      fin_cases i <;> fin_cases j <;> (try contradiction) <;> norm_num [Function.comp_apply, Equiv.swap_apply_def]
  · exact diagonal_frame_not_invariant d Q (i := 0) (j := 3)
      (by intro k; fin_cases k <;> rfl) (by norm_num [d]) 0 inverse_sqrt_two_ne

/-- A diagonal rank-one update with a free spike above the span of the old
spectrum. The upper bounds are attained at all positions before the last. -/
theorem diagonal_rank_one_spike (n : ℕ) (a M : ℝ) (hM : (n : ℝ) < M) :
    let d : Fin (n + 1) → ℝ := fun i => a + i.val
    let e : Fin (n + 1) → ℝ := fun i => if i = 0 then M else 0
    let s : Fin (n + 1) → ℝ := fun i => if i = Fin.last n then a + M else a + i.val + 1
    (Matrix.diagonal e).rank = 1 ∧ (Matrix.diagonal e).PosSemidef ∧
      Matrix.diagonal d + Matrix.diagonal e = Matrix.diagonal (d + e) ∧
      ascending_eigenvalue (diagonal_symmetric d) (euclidean_finrank (n + 1)) = d ∧
      ascending_eigenvalue (diagonal_symmetric (d + e)) (euclidean_finrank (n + 1)) = s ∧
      (∀ i : Fin n, d i.castSucc ≤ s i.castSucc ∧ s i.castSucc = d i.succ) ∧
      d (Fin.last n) < s (Fin.last n) := by
  intro d e s
  let b := EuclideanSpace.basisFun (Fin (n + 1)) ℝ
  have hmat (f : Fin (n + 1) → ℝ) :
      (Matrix.diagonal f).toEuclideanLin.toMatrix b.toBasis b.toBasis = Matrix.diagonal f := by
    rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, LinearMap.toMatrix_toLin]
  have hM₀ : 0 < M := (Nat.cast_nonneg n).trans_lt hM
  have hbound (i : Fin (n + 1)) (hi : i ≠ Fin.last n) : (i.val : ℝ) + 1 ≤ n := by
    exact_mod_cast (show i.val + 1 ≤ n from Fin.val_lt_last hi)
  have hsmono : Monotone s := by
    intro i j hij
    by_cases hj : j = Fin.last n
    · subst j
      by_cases hi : i = Fin.last n
      · subst i
        exact le_rfl
      · simp only [s, if_neg hi, if_pos rfl]
        linarith [hbound i hi]
    · have hi : i ≠ Fin.last n := by
        intro hi
        subst i
        exact (not_lt_of_ge hij) (Fin.val_lt_last hj)
      simp only [s, if_neg hi, if_neg hj]
      have hh : (i.val : ℝ) ≤ j.val := Nat.cast_le.mpr hij
      linarith
  have hr : (d + e) ∘ finRotate (n + 1) = s := by
    funext i
    by_cases hi : i = Fin.last n
    · subst i
      simp [d, e, s]
    · have hrot := coe_finRotate_of_ne_last hi
      have hne : finRotate (n + 1) i ≠ 0 := by
        intro he
        rw [he, Fin.val_zero] at hrot
        omega
      change a + ((finRotate (n + 1) i).val : ℝ) + (if finRotate (n + 1) i = 0 then M else 0) =
        if i = Fin.last n then a + M else a + i.val + 1
      rw [if_neg hne, if_neg hi, hrot, Nat.cast_add, Nat.cast_one, add_zero, add_assoc]
  refine ⟨?_, ?_, Matrix.diagonal_add _ _, ?_, ?_, ?_, ?_⟩
  · rw [Matrix.rank_diagonal]
    letI : Unique {i : Fin (n + 1) // e i ≠ 0} :=
      { default := ⟨0, by simpa [e] using hM₀.ne'⟩
        uniq := by
          intro i
          apply Subtype.ext
          by_contra hi
          apply i.property
          exact if_neg hi }
    exact Fintype.card_unique
  · refine Matrix.PosSemidef.diagonal (fun i => ?_)
    exact ite_nonneg hM₀.le le_rfl
  · exact ascending_eigenvalues_of_permuted_diagonal (diagonal_symmetric d) (euclidean_finrank (n + 1))
      b (hmat d) (Equiv.refl _) (fun i j hij => add_le_add_right (Nat.cast_le.mpr hij) a)
  · exact (ascending_eigenvalues_of_permuted_diagonal (diagonal_symmetric (d + e)) (euclidean_finrank (n + 1))
      b (hmat (d + e)) (finRotate (n + 1)) (hr.symm ▸ hsmono)).trans hr
  · intro i
    have hi : i.castSucc ≠ Fin.last n := by
      intro he
      have hh := congrArg Fin.val he
      change i.val = n at hh
      omega
    simp [d, s, hi, add_assoc]
  · simpa [d, s] using add_lt_add_left hM a

/-- The exact rank-one update in the text, including its large new final
value and both attained shift inequalities. -/
theorem diagonal_three_rank_one_nine :
    let d : Fin 3 → ℝ := ![1, 2, 3]
    let e : Fin 3 → ℝ := ![9, 0, 0]
    (Matrix.diagonal e).rank = 1 ∧ (Matrix.diagonal e).PosSemidef ∧
    Matrix.diagonal d + Matrix.diagonal e = Matrix.diagonal (![10, 2, 3] : Fin 3 → ℝ) ∧
    ascending_eigenvalue (diagonal_symmetric ![10, 2, 3]) (euclidean_finrank 3) = ![2, 3, 10] ∧
    ‖(Matrix.diagonal e).toEuclideanLin.toContinuousLinearMap‖ = 9 := by
  have hd : (fun i : Fin 3 => (1 : ℝ) + i.val) = ![1, 2, 3] := by funext i; fin_cases i <;> norm_num
  have he : (fun i : Fin 3 => if i = 0 then (9 : ℝ) else 0) = ![9, 0, 0] := by
    funext i
    fin_cases i <;> norm_num
  have hnew : (![1, 2, 3] : Fin 3 → ℝ) + ![9, 0, 0] = ![10, 2, 3] := by
    funext i
    fin_cases i <;> norm_num
  have hsort : (fun i : Fin 3 => if i = Fin.last 2 then (1 : ℝ) + 9 else (1 : ℝ) + i.val + 1) = ![2, 3, 10] := by
    funext i
    fin_cases i <;> norm_num [Fin.last]
  obtain ⟨hr, hpsd, hmatrix, _, hvals, _, _⟩ := diagonal_rank_one_spike 2 1 9 (by norm_num)
  change (Matrix.diagonal (fun i : Fin 3 => if i = 0 then (9 : ℝ) else 0)).rank = 1 at hr
  change (Matrix.diagonal (fun i : Fin 3 => if i = 0 then (9 : ℝ) else 0)).PosSemidef at hpsd
  rw [hd, he, hnew] at hmatrix
  simp only [he] at hr hpsd
  have hdiag : (fun i : Fin 3 => (1 : ℝ) + i.val) + (fun i : Fin 3 => if i = 0 then (9 : ℝ) else 0) =
      ![10, 2, 3] := by rw [hd, he, hnew]
  have hs := congrArg (fun d : Fin 3 → ℝ => ascending_eigenvalue (diagonal_symmetric d) (euclidean_finrank 3)) hdiag
  refine ⟨hr, hpsd, hmatrix, hs.symm.trans (hvals.trans hsort), ?_⟩
  let e : Fin 3 → ℝ := ![9, 0, 0]
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  have hmat : (Matrix.diagonal e).toEuclideanLin.toMatrix b.toBasis b.toBasis = Matrix.diagonal e := by
    rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, LinearMap.toMatrix_toLin]
  have hperm : e ∘ finRotate 3 = ![0, 0, 9] := by funext i; fin_cases i <;> rfl
  have hmono : Monotone (e ∘ finRotate 3) := by
    rw [hperm]
    exact monotone_fin_three_of_adjacent _ (by norm_num) (by norm_num)
  have hEa := (ascending_eigenvalues_of_permuted_diagonal (diagonal_symmetric e) (euclidean_finrank 3)
    b hmat (finRotate 3) hmono).trans hperm
  change ‖(Matrix.diagonal e).toEuclideanLin.toContinuousLinearMap‖ = 9
  rw [norm_eq_max_abs_ascending_eigenvalue (diagonal_symmetric e) (euclidean_finrank 3), hEa]
  refine le_antisymm (Finset.sup'_le Finset.univ_nonempty _ ?_) ?_
  · intro i _
    fin_cases i <;> norm_num
  · simpa only [vector_three_last, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 9)] using
      Finset.le_sup' (fun i : Fin 3 => |(![0, 0, 9] : Fin 3 → ℝ) i|) (Finset.mem_univ (2 : Fin 3))

/-- Exercise 35.5 preserves the spike parameter `M>3`. The last ordered new
value equals `M`, and the three earlier values attain their shifted bounds. -/
theorem diagonal_four_rank_one_spike (M : ℝ) (hM : 3 < M) :
    let d : Fin 4 → ℝ := ![0, 1, 2, 3]
    let e : Fin 4 → ℝ := ![M, 0, 0, 0]
    (Matrix.diagonal e).rank = 1 ∧ (Matrix.diagonal e).PosSemidef ∧
      Matrix.diagonal d + Matrix.diagonal e = Matrix.diagonal (![M, 1, 2, 3] : Fin 4 → ℝ) ∧
      ascending_eigenvalue (diagonal_symmetric ![M, 1, 2, 3]) (euclidean_finrank 4) = ![1, 2, 3, M] ∧
      (∀ i : Fin 3, d i.castSucc ≤ (![1, 2, 3, M] : Fin 4 → ℝ) i.castSucc ∧
        (![1, 2, 3, M] : Fin 4 → ℝ) i.castSucc = d i.succ) ∧
      d (Fin.last 3) < (![1, 2, 3, M] : Fin 4 → ℝ) (Fin.last 3) := by
  have hd : (fun i : Fin 4 => (0 : ℝ) + i.val) = ![0, 1, 2, 3] := by funext i; fin_cases i <;> norm_num
  have he : (fun i : Fin 4 => if i = 0 then M else 0) = ![M, 0, 0, 0] := by
    funext i
    fin_cases i <;> norm_num
  have hnew : (![0, 1, 2, 3] : Fin 4 → ℝ) + ![M, 0, 0, 0] = ![M, 1, 2, 3] := by
    funext i
    fin_cases i <;> norm_num
  have hsort : (fun i : Fin 4 => if i = Fin.last 3 then (0 : ℝ) + M else (0 : ℝ) + i.val + 1) =
      ![1, 2, 3, M] := by funext i; fin_cases i <;> norm_num [Fin.last]
  obtain ⟨hr, hpsd, hmatrix, _, hvals, _, _⟩ := diagonal_rank_one_spike 3 0 M (by simpa using hM)
  change (Matrix.diagonal (fun i : Fin 4 => if i = 0 then M else 0)).rank = 1 at hr
  change (Matrix.diagonal (fun i : Fin 4 => if i = 0 then M else 0)).PosSemidef at hpsd
  rw [hd, he, hnew] at hmatrix
  simp only [he] at hr hpsd
  have hdiag : (fun i : Fin 4 => (0 : ℝ) + i.val) + (fun i : Fin 4 => if i = 0 then M else 0) =
      ![M, 1, 2, 3] := by rw [hd, he, hnew]
  have hs := congrArg (fun d : Fin 4 → ℝ => ascending_eigenvalue (diagonal_symmetric d) (euclidean_finrank 4)) hdiag
  refine ⟨hr, hpsd, hmatrix, hs.symm.trans (hvals.trans hsort), ?_, ?_⟩
  · intro i
    fin_cases i <;> norm_num
  · exact hM

end MathLibrary.LinearAlgebra.VariationalEigenvalues
