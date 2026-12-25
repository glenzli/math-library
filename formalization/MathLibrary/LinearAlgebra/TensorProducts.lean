import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.SingularValues
import Mathlib.Analysis.InnerProductSpace.TensorProduct
import Mathlib.LinearAlgebra.Matrix.Vec
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.TensorProduct.Matrix
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.RingTheory.Flat.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

namespace MathLibrary.LinearAlgebra.TensorProducts

open scoped Kronecker TensorProduct
open Module Matrix

section Algebraic

variable {K U V U' V' : Type*} [Field K]
variable [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]
variable [AddCommGroup U'] [Module K U'] [AddCommGroup V'] [Module K V']

/-- The rank product in “核、像与内积”, including maps with zero source or range. -/
theorem finrank_range_map (A : U →ₗ[K] U') (B : V →ₗ[K] V') :
    finrank K (TensorProduct.map A B).range = finrank K A.range * finrank K B.range := by
  rw [TensorProduct.range_map, ← TensorProduct.range_mapIncl]
  rw [LinearMap.finrank_range_of_inj
    (Module.Flat.tensorProduct_mapIncl_injective_of_right A.range B.range)]
  exact Module.finrank_tensorProduct

/-- The rectangular Kronecker rank law in matrix coordinates. -/
theorem rank_kronecker {ι ι' κ κ' : Type*} [Fintype ι] [Fintype ι']
    [Fintype κ] [Fintype κ'] (A : Matrix ι' ι K) (B : Matrix κ' κ K) :
    (A ⊗ₖ B).rank = A.rank * B.rank := by
  classical
  let a := Pi.basisFun K ι
  let a' := Pi.basisFun K ι'
  let b := Pi.basisFun K κ
  let b' := Pi.basisFun K κ'
  rw [Matrix.rank_eq_finrank_range_toLin (A ⊗ₖ B) (a'.tensorProduct b') (a.tensorProduct b),
    Matrix.toLin_kronecker, finrank_range_map, ← Matrix.rank_eq_finrank_range_toLin A a' a,
    ← Matrix.rank_eq_finrank_range_toLin B b' b]

/-- The kernel formula in “核、像与内积” for arbitrary linear maps of vector spaces. -/
theorem ker_map (A : U →ₗ[K] U') (B : V →ₗ[K] V') :
    (TensorProduct.map A B).ker =
      (TensorProduct.mapIncl A.ker (⊤ : Submodule K V)).range ⊔
        (TensorProduct.mapIncl (⊤ : Submodule K U) B.ker).range := by
  have hcomp : TensorProduct.map A B = TensorProduct.mapIncl A.range B.range ∘ₗ
      TensorProduct.map A.rangeRestrict B.rangeRestrict := by
    apply TensorProduct.ext'
    intro u v
    rfl
  have hA : Function.Exact A.ker.subtype A.rangeRestrict := by
    rw [LinearMap.exact_iff, LinearMap.ker_rangeRestrict, Submodule.range_subtype]
  have hB : Function.Exact B.ker.subtype B.rangeRestrict := by
    rw [LinearMap.exact_iff, LinearMap.ker_rangeRestrict, Submodule.range_subtype]
  rw [hcomp, LinearMap.ker_comp_of_ker_eq_bot _
    (LinearMap.ker_eq_bot.mpr
      (Module.Flat.tensorProduct_mapIncl_injective_of_right A.range B.range)),
    TensorProduct.map_ker hA A.surjective_rangeRestrict hB B.surjective_rangeRestrict,
    sup_comm]
  simp [LinearMap.lTensor, LinearMap.rTensor, TensorProduct.range_map]

end Algebraic

section Coordinates

variable {K : Type*}
variable {n m p q : ℕ}

/-- The textbook's column stack uses Mathlib's column-row coordinates on `Fin (m * n)`. -/
def columnVector (X : Matrix (Fin n) (Fin m) K) : Fin (m * n) → K :=
  X.vec ∘ finProdFinEquiv.symm

/-- The zero-based index of entry `(i,j)` in a stack of columns is `i + n * j`. -/
theorem columnVector_at (X : Matrix (Fin n) (Fin m) K) (i : Fin n) (j : Fin m) :
    columnVector X ⟨i.val + n * j.val, (finProdFinEquiv (j, i)).isLt⟩ = X i j := by
  change X.vec (finProdFinEquiv.symm (finProdFinEquiv (j, i))) = X i j
  rw [Equiv.symm_apply_apply]
  rfl

/-- “列展开决定了哪一个因子在前”, with a single flattened `Fin` coordinate. -/
theorem columnVector_mul_transpose [CommSemiring K]
    (A : Matrix (Fin p) (Fin n) K) (X : Matrix (Fin n) (Fin m) K)
    (B : Matrix (Fin q) (Fin m) K) :
    columnVector (A * X * Bᵀ) =
      reindex finProdFinEquiv finProdFinEquiv (B ⊗ₖ A) *ᵥ columnVector X := by
  unfold columnVector
  rw [reindex_apply, submatrix_mulVec_equiv, Equiv.symm_symm]
  rw [show (X.vec ∘ finProdFinEquiv.symm) ∘ finProdFinEquiv = X.vec by
    funext x
    simp]
  rw [kronecker_mulVec_vec]

/-- In the complex adjoint variant, the first factor is entrywise-conjugated. -/
theorem columnVector_mul_conjTranspose
    [CommSemiring K] [Star K]
    (A : Matrix (Fin p) (Fin n) K) (X : Matrix (Fin n) (Fin m) K)
    (B : Matrix (Fin q) (Fin m) K) :
    columnVector (A * X * Bᴴ) =
      reindex finProdFinEquiv finProdFinEquiv (B.map star ⊗ₖ A) *ᵥ columnVector X := by
  exact columnVector_mul_transpose A X (B.map star)

end Coordinates

/-- The exercise's tensor has the rank-two identity as its coefficient matrix. -/
theorem diagonal_tensor_is_not_simple :
    let b := Pi.basisFun ℝ (Fin 2)
    ¬ ∃ u v, b 0 ⊗ₜ[ℝ] b 0 + b 1 ⊗ₜ[ℝ] b 1 = u ⊗ₜ[ℝ] v := by
  dsimp only
  let b := Pi.basisFun ℝ (Fin 2)
  rintro ⟨u, v, huv⟩
  let c := b.tensorProduct b
  have hm : Matrix.vecMulVec u v = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j
    have h := congrArg (fun x => c.repr x (i, j)) huv
    change c.repr (b 0 ⊗ₜ[ℝ] b 0 + b 1 ⊗ₜ[ℝ] b 1) (i, j) =
      c.repr (u ⊗ₜ[ℝ] v) (i, j) at h
    rw [map_add, Finsupp.add_apply, ← Basis.tensorProduct_apply' b b (0, 0),
      ← Basis.tensorProduct_apply' b b (1, 1), Basis.repr_self, Basis.repr_self,
      Basis.tensorProduct_repr_tmul_apply] at h
    change Finsupp.single (0, 0) (1 : ℝ) (i, j) +
      Finsupp.single (1, 1) (1 : ℝ) (i, j) = v j * u i at h
    rw [vecMulVec_apply, mul_comm, ← h]
    fin_cases i <;> fin_cases j <;> norm_num [Finsupp.single_apply, Matrix.one_apply]
  have hrank := Matrix.rank_vecMulVec_le u v
  rw [hm, Matrix.rank_one] at hrank
  simp at hrank

/-- The rank, nullity and intersection in the exercise with domains of dimension three and four. -/
theorem tensor_rank_two_by_one
    (A : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)) (B : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ))
    (hA : finrank ℝ A.range = 2) (hB : finrank ℝ B.range = 1) :
    let P := (TensorProduct.mapIncl A.ker (⊤ : Submodule ℝ (Fin 4 → ℝ))).range
    let Q := (TensorProduct.mapIncl (⊤ : Submodule ℝ (Fin 3 → ℝ)) B.ker).range
    let I := (TensorProduct.mapIncl A.ker B.ker).range
    finrank ℝ (TensorProduct.map A B).range = 2 ∧
      finrank ℝ (TensorProduct.map A B).ker = 10 ∧ P ⊓ Q = I ∧
      finrank ℝ P = 4 ∧ finrank ℝ Q = 9 ∧ finrank ℝ I = 3 := by
  dsimp only
  have hR : finrank ℝ (TensorProduct.map A B).range = 2 := by
    simp [finrank_range_map, hA, hB]
  have hK := (TensorProduct.map A B).finrank_range_add_finrank_ker
  rw [hR, Module.finrank_tensorProduct] at hK
  simp at hK
  have kA := A.finrank_range_add_finrank_ker
  have kB := B.finrank_range_add_finrank_ker
  rw [hA] at kA
  rw [hB] at kB
  simp at kA kB
  have hdim (P : Submodule ℝ (Fin 3 → ℝ)) (Q : Submodule ℝ (Fin 4 → ℝ)) :
      finrank ℝ (TensorProduct.mapIncl P Q).range = finrank ℝ P * finrank ℝ Q := by
    rw [LinearMap.finrank_range_of_inj
      (Module.Flat.tensorProduct_mapIncl_injective_of_right P Q)]
    exact Module.finrank_tensorProduct
  let P := (TensorProduct.mapIncl A.ker (⊤ : Submodule ℝ (Fin 4 → ℝ))).range
  let Q := (TensorProduct.mapIncl (⊤ : Submodule ℝ (Fin 3 → ℝ)) B.ker).range
  let I := (TensorProduct.mapIncl A.ker B.ker).range
  have k : finrank ℝ (TensorProduct.map A B).ker = 10 := by omega
  have hp : finrank ℝ P = 4 := by
    change finrank ℝ (TensorProduct.mapIncl A.ker ⊤).range = 4
    rw [hdim, finrank_top]
    simp
    omega
  have hq : finrank ℝ Q = 9 := by
    change finrank ℝ (TensorProduct.mapIncl ⊤ B.ker).range = 9
    rw [hdim, finrank_top]
    simp
    omega
  have hi : finrank ℝ I = 3 := by
    change finrank ℝ (TensorProduct.mapIncl A.ker B.ker).range = 3
    rw [hdim, show finrank ℝ A.ker = 1 by omega, show finrank ℝ B.ker = 3 by omega]
  have hsup : P ⊔ Q = (TensorProduct.map A B).ker := (ker_map A B).symm
  have hInf := Submodule.finrank_sup_add_finrank_inf_eq P Q
  rw [hsup, k, hp, hq] at hInf
  have hle : I ≤ P ⊓ Q := le_inf
    (TensorProduct.range_mapIncl_mono le_rfl le_top)
    (TensorProduct.range_mapIncl_mono le_top le_rfl)
  have heq : I = P ⊓ Q := Submodule.eq_of_le_of_finrank_le hle (by rw [hi]; omega)
  exact ⟨hR, k, heq.symm, hp, hq, hi⟩

/-- Both computations in the rectangular column-stacking exercise, with intermediate values. -/
theorem rectangular_column_stacking_example {K : Type*} [CommRing K] :
    let A : Matrix (Fin 1) (Fin 2) K := !![1, 2]
    let X : Matrix (Fin 2) (Fin 3) K := !![1, 0, 2; 3, -1, 1]
    let B : Matrix (Fin 2) (Fin 3) K := !![0, 1, 1; 1, 1, 0]
    A * X = !![7, -2, 4] ∧ A * X * Bᵀ = !![2, 5] ∧
      columnVector X = ![1, 3, 0, -1, 2, 1] ∧
      reindex finProdFinEquiv finProdFinEquiv (B ⊗ₖ A) =
        !![0, 0, 1, 2, 1, 2; 1, 2, 1, 2, 0, 0] ∧
      reindex finProdFinEquiv finProdFinEquiv (B ⊗ₖ A) *ᵥ columnVector X = ![2, 5] := by
  intro A X B
  have hAX : A * X = !![7, -2, 4] := by
    ext i j
    fin_cases i
    fin_cases j <;> norm_num [A, X, mul_apply, Fin.sum_univ_two, Matrix.cons_val_succ']
  have hDirect : (!![7, -2, 4] : Matrix (Fin 1) (Fin 3) K) * Bᵀ = !![2, 5] := by
    ext i j
    fin_cases i
    fin_cases j <;>
      norm_num [B, mul_apply, Fin.sum_univ_three, Matrix.cons_val_two, Matrix.cons_val_succ']
  have hvec : columnVector X = ![1, 3, 0, -1, 2, 1] := by
    funext i
    fin_cases i <;> rfl
  have hkronecker : reindex finProdFinEquiv finProdFinEquiv (B ⊗ₖ A) =
      !![0, 0, 1, 2, 1, 2; 1, 2, 1, 2, 0, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [A, B, reindex_apply, kronecker_apply, submatrix_apply, finProdFinEquiv,
        Fin.divNat, Fin.modNat, Matrix.cons_val_succ']
  refine ⟨hAX, by rw [hAX, hDirect], hvec, hkronecker, ?_⟩
  rw [hkronecker, hvec]
  funext i
  fin_cases i <;> norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

/-- The exercise's one-dimensional failure when conjugation is omitted. -/
theorem complex_column_stacking_example :
    let A : Matrix (Fin 1) (Fin 1) ℂ := !![1]
    let X : Matrix (Fin 1) (Fin 1) ℂ := !![1]
    let B : Matrix (Fin 1) (Fin 1) ℂ := !![Complex.I]
    columnVector (A * X * Bᴴ) 0 = -Complex.I ∧
      (reindex finProdFinEquiv finProdFinEquiv (B ⊗ₖ A) *ᵥ columnVector X) 0 = Complex.I ∧
      (reindex finProdFinEquiv finProdFinEquiv (B.map star ⊗ₖ A) *ᵥ columnVector X) 0 =
        -Complex.I ∧
      columnVector (A * X * Bᴴ) 0 ≠
        (reindex finProdFinEquiv finProdFinEquiv (B ⊗ₖ A) *ᵥ columnVector X) 0 := by
  dsimp only
  have hAdj : columnVector
      ((!![1] : Matrix (Fin 1) (Fin 1) ℂ) * !![1] *
        (!![Complex.I] : Matrix (Fin 1) (Fin 1) ℂ)ᴴ) 0 = -Complex.I := by
    change ((!![1] * !![1] * !![Complex.I]ᴴ : Matrix (Fin 1) (Fin 1) ℂ) 0 0) =
      -Complex.I
    simp only [Matrix.mul_apply, Fin.sum_univ_one, Matrix.conjTranspose_apply]
    change 1 * 1 * star Complex.I = -Complex.I
    simp
  have hTranspose : (reindex finProdFinEquiv finProdFinEquiv
      ((!![Complex.I] : Matrix (Fin 1) (Fin 1) ℂ) ⊗ₖ
        (!![1] : Matrix (Fin 1) (Fin 1) ℂ)) *ᵥ columnVector (!![1] : Matrix (Fin 1) (Fin 1) ℂ)) 0 =
      Complex.I := by
    rw [← columnVector_mul_transpose]
    change ((!![1] * !![1] * !![Complex.I]ᵀ : Matrix (Fin 1) (Fin 1) ℂ) 0 0) =
      Complex.I
    simp only [Matrix.mul_apply, Fin.sum_univ_one, Matrix.transpose_apply]
    change 1 * 1 * Complex.I = Complex.I
    simp
  refine ⟨hAdj, hTranspose, ?_, ?_⟩
  · rw [← columnVector_mul_conjTranspose]
    exact hAdj
  · rw [hAdj, hTranspose]
    intro h
    have him := congrArg Complex.im h
    norm_num at him

noncomputable section

variable {K E F G H : Type*} [RCLike K]
variable [NormedAddCommGroup E] [InnerProductSpace K E] [FiniteDimensional K E]
variable [NormedAddCommGroup F] [InnerProductSpace K F] [FiniteDimensional K F]
variable [NormedAddCommGroup G] [InnerProductSpace K G] [FiniteDimensional K G]
variable [NormedAddCommGroup H] [InnerProductSpace K H] [FiniteDimensional K H]

/-- Singular values indexed by every domain direction, including zeros. -/
def domainSingularValues (T : E →ₗ[K] F) : Multiset ℝ :=
  (Finset.univ : Finset (Fin (finrank K E))).val.map (fun i : Fin (finrank K E) => T.singularValues i)

/-- Positive singular values with multiplicity, also for rectangular and zero-size operators. -/
def positiveSingularValues (T : E →ₗ[K] F) : Multiset ℝ :=
  (domainSingularValues T).filter (0 < ·)

private theorem roots_of_eigenbasis {ι : Type*} [Fintype ι]
    (T : E →ₗ[K] E) (b : Module.Basis ι K E) (values : ι → K)
    (heigen : ∀ i, T (b i) = values i • b i) :
    T.charpoly.roots = (Finset.univ : Finset ι).val.map values := by
  classical
  have hdiag : LinearMap.toMatrix b b T = Matrix.diagonal values := by
    ext i j
    rw [LinearMap.toMatrix_apply, heigen, map_smul, Finsupp.smul_apply, b.repr_self]
    by_cases h : i = j
    · subst i
      simp
    · simp [h]
  rw [← LinearMap.charpoly_toMatrix T b, hdiag, Matrix.charpoly_diagonal]
  change ((Finset.univ : Finset ι).val.map
    (fun i => Polynomial.X - Polynomial.C (values i))).prod.roots = _
  simpa only [Multiset.map_map, Function.comp_def] using
    Polynomial.roots_multiset_prod_X_sub_C ((Finset.univ : Finset ι).val.map values)

private theorem gram_eigenvector (T : E →ₗ[K] F) (i : Fin (finrank K E)) :
    (T.adjoint ∘ₗ T) (T.isSymmetric_adjoint_comp_self.eigenvectorBasis rfl i) =
      (↑(T.singularValues i ^ 2) : K) • T.isSymmetric_adjoint_comp_self.eigenvectorBasis rfl i := by
  rw [T.sq_singularValues_fin rfl i, LinearMap.IsSymmetric.apply_eigenvectorBasis]

/-- An orthonormal eigenbasis for the Gram operator gives the full singular-value
multiset, independently of the basis indexing or the ordering. -/
theorem domainSingularValues_of_gram_basis {ι : Type*} [Fintype ι]
    (T : E →ₗ[K] F) (b : OrthonormalBasis ι K E) (values : ι → ℝ)
    (hnonneg : ∀ i, 0 ≤ values i)
    (heigen : ∀ i, (T.adjoint ∘ₗ T) (b i) = (↑(values i ^ 2) : K) • b i) :
    domainSingularValues T = (Finset.univ : Finset ι).val.map values := by
  let canonical := T.isSymmetric_adjoint_comp_self.eigenvectorBasis rfl
  have h := (roots_of_eigenbasis (T.adjoint ∘ₗ T) canonical.toBasis
    (fun i => (↑(T.singularValues i ^ 2) : K)) (gram_eigenvector T)).symm.trans
      (roots_of_eigenbasis (T.adjoint ∘ₗ T) b.toBasis _ heigen)
  have hs := congrArg (Multiset.map fun x : K => Real.sqrt (RCLike.re x)) h
  simpa only [domainSingularValues, Multiset.map_map, Function.comp_def, RCLike.ofReal_re,
    Real.sqrt_sq (T.singularValues_nonneg _), Real.sqrt_sq (hnonneg _)] using hs

private theorem map_product {ι κ α β γ : Type*} (s : Multiset ι) (t : Multiset κ)
    (f : ι → α) (g : κ → β) (h : α × β → γ) :
    ((s.map f).product (t.map g)).map h =
      (s.product t).map (fun ij => h (f ij.1, g ij.2)) := by
  simp only [Multiset.product, Multiset.map_bind, Multiset.bind_map, Multiset.map_map,
    Function.comp_def]

/-- The tensor Gram operator gives every pairwise product of domain singular
values, retaining all multiplicities and zeros. -/
theorem domainSingularValues_tensor (A : E →ₗ[K] F) (B : G →ₗ[K] H) :
    domainSingularValues (TensorProduct.map A B) =
      ((domainSingularValues A).product (domainSingularValues B)).map
        (fun ij => ij.1 * ij.2) := by
  let a := A.isSymmetric_adjoint_comp_self.eigenvectorBasis rfl
  let b := B.isSymmetric_adjoint_comp_self.eigenvectorBasis rfl
  rw [domainSingularValues_of_gram_basis (TensorProduct.map A B) (a.tensorProduct b)
    (fun ij => A.singularValues ij.1 * B.singularValues ij.2)
    (fun ij => mul_nonneg (A.singularValues_nonneg ij.1) (B.singularValues_nonneg ij.2))]
  · unfold domainSingularValues
    rw [map_product]
    rfl
  · intro ij
    rw [TensorProduct.adjoint_map, ← TensorProduct.map_comp, OrthonormalBasis.tensorProduct_apply',
      TensorProduct.map_tmul, gram_eigenvector A, gram_eigenvector B,
      TensorProduct.tmul_smul, ← TensorProduct.smul_tmul', smul_smul, ← RCLike.ofReal_mul,
      ← mul_pow, mul_comm (B.singularValues ij.2)]

/-- Positive singular values in “核、像与内积” as a multiset product over either field. -/
theorem positiveSingularValues_tensor (A : E →ₗ[K] F) (B : G →ₗ[K] H) :
    positiveSingularValues (TensorProduct.map A B) =
      ((positiveSingularValues A).product (positiveSingularValues B)).map
        (fun ij => ij.1 * ij.2) := by
  unfold positiveSingularValues
  rw [domainSingularValues_tensor]
  unfold domainSingularValues
  simp only [map_product, Multiset.filter_map, Function.comp_def]
  have hpos (ij : Fin (finrank K E) × Fin (finrank K G)) :
      0 < A.singularValues ij.1 * B.singularValues ij.2 ↔
        0 < A.singularValues ij.1 ∧ 0 < B.singularValues ij.2 := by
    rw [mul_pos_iff]
    exact or_iff_left (fun h => (not_lt_of_ge (A.singularValues_nonneg ij.1)) h.1)
  congr 1
  refine (Multiset.filter_congr (fun ij _ => hpos ij)).trans ?_
  exact congrArg Finset.val
    (Finset.filter_product (s := Finset.univ) (t := Finset.univ)
      (fun i : Fin (finrank K E) => 0 < A.singularValues i)
      (fun j : Fin (finrank K G) => 0 < B.singularValues j))

private theorem domainSingularValues_eq_gram_roots (T : E →ₗ[K] F) :
    domainSingularValues T =
      (T.adjoint ∘ₗ T).charpoly.roots.map (fun x : K => Real.sqrt (RCLike.re x)) := by
  rw [roots_of_eigenbasis (T.adjoint ∘ₗ T)
    (T.isSymmetric_adjoint_comp_self.eigenvectorBasis rfl).toBasis
    (fun i => (↑(T.singularValues i ^ 2) : K)) (gram_eigenvector T)]
  simp only [domainSingularValues, Multiset.map_map, Function.comp_def, RCLike.ofReal_re,
    Real.sqrt_sq (T.singularValues_nonneg _)]

private theorem charpoly_gram_toLin {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (b : OrthonormalBasis ι K E)
    (c : OrthonormalBasis κ K F) (A : Matrix κ ι K) :
    ((Matrix.toLin b.toBasis c.toBasis A).adjoint ∘ₗ
      Matrix.toLin b.toBasis c.toBasis A).charpoly = (Aᴴ * A).charpoly := by
  rw [← Matrix.toLin_conjTranspose b c, ← Matrix.toLin_mul,
    ← LinearMap.charpoly_toMatrix _ b.toBasis, LinearMap.toMatrix_toLin]

/-- The singular-value multiset of a rectangular Kronecker matrix in Euclidean coordinates. -/
theorem positiveSingularValues_kronecker {ι ι' κ κ' : Type*}
    [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ'] [DecidableEq ι] [DecidableEq κ]
    (A : Matrix ι' ι K) (B : Matrix κ' κ K) :
    positiveSingularValues (A ⊗ₖ B).toEuclideanLin =
      ((positiveSingularValues A.toEuclideanLin).product
        (positiveSingularValues B.toEuclideanLin)).map (fun ij => ij.1 * ij.2) := by
  classical
  let b := (EuclideanSpace.basisFun ι K).tensorProduct (EuclideanSpace.basisFun κ K)
  let c := (EuclideanSpace.basisFun ι' K).tensorProduct (EuclideanSpace.basisFun κ' K)
  have hmap : Matrix.toLin b.toBasis c.toBasis (A ⊗ₖ B) =
      TensorProduct.map A.toEuclideanLin B.toEuclideanLin := by
    change Matrix.toLin
      ((EuclideanSpace.basisFun ι K).toBasis.tensorProduct (EuclideanSpace.basisFun κ K).toBasis)
      ((EuclideanSpace.basisFun ι' K).toBasis.tensorProduct (EuclideanSpace.basisFun κ' K).toBasis)
      (A ⊗ₖ B) = _
    rw [Matrix.toLin_kronecker]
    rfl
  rw [← positiveSingularValues_tensor, ← hmap]
  unfold positiveSingularValues
  rw [domainSingularValues_eq_gram_roots, domainSingularValues_eq_gram_roots, charpoly_gram_toLin,
    Matrix.toEuclideanLin_eq_toLin_orthonormal, charpoly_gram_toLin]

/-- The domain multiset contains one zero for each kernel dimension. -/
theorem domainSingularValues_count_zero (T : E →ₗ[K] F) :
    (domainSingularValues T).count 0 = finrank K E - finrank K T.range := by
  classical
  let d := finrank K E
  let r := finrank K T.range
  have hle : r ≤ d := T.finrank_range_le
  let e : {i : Fin d // i.val < r} ≃ Fin r :=
    { toFun := fun i => ⟨i.1.val, i.2⟩
      invFun := fun i => ⟨Fin.castLE hle i, i.isLt⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hcard : ((Finset.univ : Finset (Fin d)).filter (fun i => i.val < r)).card = r := by
    rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_fin]
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin d))) (fun i => i.val < r)
  rw [hcard, Finset.card_univ, Fintype.card_fin] at hsplit
  rw [domainSingularValues, Multiset.count_eq_card_filter_eq, Multiset.filter_map,
    Multiset.card_map]
  change ((Finset.univ : Finset (Fin d)).filter
    (fun i : Fin d => 0 = T.singularValues i)).card = d - r
  rw [Finset.filter_congr (q := fun i => ¬i.val < r) (fun i _ => by
    change (0 = T.singularValues i) ↔ ¬i.val < r
    rw [eq_comm, T.singularValues_eq_zero_iff_le_finrank_range, not_lt])]
  omega

/-- Zero multiplicity with domain padding, including a zero-dimensional tensor factor. -/
theorem domainSingularValues_count_zero_tensor (A : E →ₗ[K] F) (B : G →ₗ[K] H) :
    (domainSingularValues (TensorProduct.map A B)).count 0 =
      finrank K E * finrank K G - finrank K A.range * finrank K B.range := by
  rw [domainSingularValues_count_zero, Module.finrank_tensorProduct, finrank_range_map]

private theorem opNorm_eq_singularValue_zero (T : E →ₗ[K] F) (hn : 0 < finrank K E) :
    ‖T.toContinuousLinearMap‖ = T.singularValues 0 := by
  let b := T.isSymmetric_adjoint_comp_self.eigenvectorBasis rfl
  let gram := T.adjoint ∘ₗ T
  have hzero := T.singularValues_nonneg 0
  have hbound (x : E) : ‖gram x‖ ≤ T.singularValues 0 ^ 2 * ‖x‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (sq_nonneg _) (norm_nonneg _))).mp
    calc
      ‖gram x‖ ^ 2 = ∑ i, ‖b.repr (gram x) i‖ ^ 2 := by
        rw [← b.repr.norm_map (gram x), EuclideanSpace.norm_sq_eq]
      _ ≤ ∑ i, ((T.singularValues 0) ^ 2) ^ 2 * ‖b.repr x i‖ ^ 2 := by
        refine Finset.sum_le_sum fun i _ => ?_
        change ‖(T.isSymmetric_adjoint_comp_self.eigenvectorBasis rfl).repr
          ((T.adjoint ∘ₗ T) x) i‖ ^ 2 ≤ _
        rw [LinearMap.IsSymmetric.eigenvectorBasis_apply_self_apply, ← T.sq_singularValues_fin rfl i,
          norm_mul, RCLike.norm_ofReal, abs_of_nonneg (sq_nonneg _), mul_pow]
        have hs := (sq_le_sq₀ (T.singularValues_nonneg i) hzero).mpr
          (T.singularValues_antitone (Nat.zero_le i.val))
        exact mul_le_mul_of_nonneg_right
          ((sq_le_sq₀ (sq_nonneg _) (sq_nonneg _)).mpr hs) (sq_nonneg _)
      _ = (T.singularValues 0 ^ 2 * ‖x‖) ^ 2 := by
        rw [mul_pow, ← b.repr.norm_map x, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
  let first : Fin (finrank K E) := ⟨0, hn⟩
  have hunit : ‖b first‖ = 1 := b.orthonormal.1 first
  have hfirst : ‖gram (b first)‖ = T.singularValues 0 ^ 2 := by
    change ‖(T.adjoint ∘ₗ T) (T.isSymmetric_adjoint_comp_self.eigenvectorBasis rfl first)‖ = _
    rw [gram_eigenvector T, norm_smul, RCLike.norm_ofReal, abs_of_nonneg (sq_nonneg _), hunit,
      mul_one]
  have hop : ‖gram.toContinuousLinearMap‖ = T.singularValues 0 ^ 2 := by
    refine le_antisymm (gram.toContinuousLinearMap.opNorm_le_bound (sq_nonneg _) hbound) ?_
    have h := gram.toContinuousLinearMap.le_opNorm (b first)
    change ‖gram (b first)‖ ≤ ‖gram.toContinuousLinearMap‖ * ‖b first‖ at h
    simpa only [hfirst, hunit, mul_one] using h
  letI := FiniteDimensional.complete K E
  letI := FiniteDimensional.complete K F
  change ‖T.toContinuousLinearMap.adjoint ∘L T.toContinuousLinearMap‖ =
    T.singularValues 0 ^ 2 at hop
  rw [ContinuousLinearMap.norm_adjoint_comp_self, ← sq] at hop
  exact (sq_eq_sq₀ (norm_nonneg _) hzero).mp hop

private theorem opNorm_eq_of_largest_positive (T : E →ₗ[K] F) (z : ℝ)
    (hz : z ∈ positiveSingularValues T) (hmax : ∀ x ∈ positiveSingularValues T, x ≤ z) :
    ‖T.toContinuousLinearMap‖ = z := by
  obtain ⟨hmem, hzpos⟩ := Multiset.mem_filter.mp hz
  obtain ⟨i, _, hi⟩ := Multiset.mem_map.mp hmem
  have hn : 0 < finrank K E := Nat.zero_lt_of_lt i.isLt
  have hlower : z ≤ T.singularValues 0 := hi ▸ T.singularValues_antitone (Nat.zero_le i.val)
  have hfirst : T.singularValues 0 ∈ positiveSingularValues T :=
    Multiset.mem_filter.mpr
      ⟨Multiset.mem_map.mpr ⟨⟨0, hn⟩, by simp, rfl⟩, hzpos.trans_le hlower⟩
  rw [opNorm_eq_singularValue_zero T hn]
  exact le_antisymm (hmax _ hfirst) hlower

/-- The exercise with positive singular values 3, 1 and 4, 2, over either field. -/
theorem tensor_singular_values_three_one_four_two (A : E →ₗ[K] F) (B : G →ₗ[K] H)
    (hA : positiveSingularValues A = {3, 1}) (hB : positiveSingularValues B = {4, 2}) :
    positiveSingularValues (TensorProduct.map A B) = {12, 6, 4, 2} ∧
      ‖(TensorProduct.map A B).toContinuousLinearMap‖ = 12 ∧
      ‖(TensorProduct.map A B).toContinuousLinearMap‖ =
        ‖A.toContinuousLinearMap‖ * ‖B.toContinuousLinearMap‖ := by
  have hT : positiveSingularValues (TensorProduct.map A B) = {12, 6, 4, 2} := by
    rw [positiveSingularValues_tensor, hA, hB]
    norm_num [Multiset.product]
    exact Multiset.cons_swap _ _ _
  have hAT : ‖A.toContinuousLinearMap‖ = 3 := by
    apply opNorm_eq_of_largest_positive
    · simp [hA]
    · intro x hx
      rw [hA] at hx
      change x ∈ (3 ::ₘ {1} : Multiset ℝ) at hx
      simp only [Multiset.mem_cons, Multiset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> norm_num
  have hBT : ‖B.toContinuousLinearMap‖ = 4 := by
    apply opNorm_eq_of_largest_positive
    · simp [hB]
    · intro x hx
      rw [hB] at hx
      change x ∈ (4 ::ₘ {2} : Multiset ℝ) at hx
      simp only [Multiset.mem_cons, Multiset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> norm_num
  have hNT : ‖(TensorProduct.map A B).toContinuousLinearMap‖ = 12 := by
    apply opNorm_eq_of_largest_positive
    · simp [hT]
    · intro x hx
      rw [hT] at hx
      change x ∈ (12 ::ₘ 6 ::ₘ 4 ::ₘ {2} : Multiset ℝ) at hx
      simp only [Multiset.mem_cons, Multiset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> norm_num
  exact ⟨hT, hNT, by norm_num [hNT, hAT, hBT]⟩

end

end MathLibrary.LinearAlgebra.TensorProducts
