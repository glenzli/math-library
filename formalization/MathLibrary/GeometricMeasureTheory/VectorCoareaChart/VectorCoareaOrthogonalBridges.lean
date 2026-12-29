import MathLibrary.GeometricMeasureTheory.VectorCoareaChart.VectorCoareaPivot
import MathLibrary.GeometricMeasureTheory.VectorCoareaChart.VectorCoareaSplitCoordinates
import Mathlib.LinearAlgebra.Basis.Prod

open Function Matrix Module

namespace MathLibrary.GeometricMeasureTheory

open MathLibrary.Analysis

local notation "𝔼[" n "]" => EuclideanSpace ℝ (Fin n)

private theorem coarea_row_matrix_basis_entry {d k : ℕ} (L : 𝔼[d] →L[ℝ] 𝔼[k])
    (i : Fin k) (j : Fin d) :
    coarea_row_matrix L i j = L ((EuclideanSpace.basisFun (Fin d) ℝ) j) i := by
  rw [coarea_row_matrix, LinearMap.toMatrix_apply,
    OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr]
  rfl

private theorem vectorCoarea_split_symm_apply_inl {d m k : ℕ} (σ : (Fin m ⊕ Fin k) ≃ Fin d)
    (p : 𝔼[m] × 𝔼[k]) (i : Fin m) :
    (vectorCoareaSplitCoordinates σ).symm p (σ (Sum.inl i)) = p.1 i := by
  have h := (vectorCoareaSplitCoordinates σ).apply_symm_apply p
  rw [vectorCoareaSplitCoordinates_apply] at h
  exact congrArg (fun q : 𝔼[m] × 𝔼[k] => q.1 i) h

private theorem vectorCoarea_split_symm_apply_inr {d m k : ℕ} (σ : (Fin m ⊕ Fin k) ≃ Fin d)
    (p : 𝔼[m] × 𝔼[k]) (i : Fin k) :
    (vectorCoareaSplitCoordinates σ).symm p (σ (Sum.inr i)) = p.2 i := by
  have h := (vectorCoareaSplitCoordinates σ).apply_symm_apply p
  rw [vectorCoareaSplitCoordinates_apply] at h
  exact congrArg (fun q : 𝔼[m] × 𝔼[k] => q.2 i) h

/-- The horizontal restriction is precisely the horizontal columns in the physical derivative. -/
theorem vectorCoarea_split_inl_matrix {d m k : ℕ} (σ : (Fin m ⊕ Fin k) ≃ Fin d)
    (L : 𝔼[d] →L[ℝ] 𝔼[k]) :
    coarea_row_matrix (L.comp ((vectorCoareaSplitCoordinates σ).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.inl ℝ 𝔼[m] 𝔼[k]))) = (coarea_row_matrix L).submatrix id (σ ∘ Sum.inl) := by
  ext i j
  rw [Matrix.submatrix_apply, coarea_row_matrix_basis_entry, coarea_row_matrix_basis_entry]
  have h : (vectorCoareaSplitCoordinates σ).symm
        ((EuclideanSpace.basisFun (Fin m) ℝ) j, 0) =
      (EuclideanSpace.basisFun (Fin d) ℝ) (σ (Sum.inl j)) := by
    apply (vectorCoareaSplitCoordinates σ).injective
    rw [ContinuousLinearEquiv.apply_symm_apply, vectorCoareaSplitCoordinates_basis]
    simp
  change L ((vectorCoareaSplitCoordinates σ).symm ((EuclideanSpace.basisFun (Fin m) ℝ) j, 0)) i = _
  simp only [h, Function.comp_apply, id_eq]

/-- The transverse restriction is precisely the selected transverse columns in the physical derivative. -/
theorem vectorCoarea_split_inr_matrix {d m k : ℕ} (σ : (Fin m ⊕ Fin k) ≃ Fin d)
    (L : 𝔼[d] →L[ℝ] 𝔼[k]) :
    coarea_row_matrix (L.comp ((vectorCoareaSplitCoordinates σ).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.inr ℝ 𝔼[m] 𝔼[k]))) = (coarea_row_matrix L).submatrix id (σ ∘ Sum.inr) := by
  ext i j
  rw [Matrix.submatrix_apply, coarea_row_matrix_basis_entry, coarea_row_matrix_basis_entry]
  have h : (vectorCoareaSplitCoordinates σ).symm
        (0, (EuclideanSpace.basisFun (Fin k) ℝ) j) =
      (EuclideanSpace.basisFun (Fin d) ℝ) (σ (Sum.inr j)) := by
    apply (vectorCoareaSplitCoordinates σ).injective
    rw [ContinuousLinearEquiv.apply_symm_apply, vectorCoareaSplitCoordinates_basis]
    simp
  change L ((vectorCoareaSplitCoordinates σ).symm (0, (EuclideanSpace.basisFun (Fin k) ℝ) j)) i = _
  simp only [h, Function.comp_apply, id_eq]

/-- The precomposed physical derivative splits as the two genuine coordinate restrictions. -/
theorem vectorCoarea_split_derivative {d m k : ℕ} (σ : (Fin m ⊕ Fin k) ≃ Fin d)
    (L : 𝔼[d] →L[ℝ] 𝔼[k]) :
    let E := (vectorCoareaSplitCoordinates σ).symm.toContinuousLinearMap
    let B := L.comp (E.comp (ContinuousLinearMap.inl ℝ 𝔼[m] 𝔼[k]))
    let A := L.comp (E.comp (ContinuousLinearMap.inr ℝ 𝔼[m] 𝔼[k]))
    L.comp E = B.comp (ContinuousLinearMap.fst ℝ 𝔼[m] 𝔼[k]) +
      A.comp (ContinuousLinearMap.snd ℝ 𝔼[m] 𝔼[k]) := by
  dsimp only
  apply ContinuousLinearMap.ext
  intro p
  change L ((vectorCoareaSplitCoordinates σ).symm p) =
    L ((vectorCoareaSplitCoordinates σ).symm (p.1, 0)) +
      L ((vectorCoareaSplitCoordinates σ).symm (0, p.2))
  have hp : ((p.1, 0) : 𝔼[m] × 𝔼[k]) + (0, p.2) = p := by simp
  rw [← map_add, ← map_add, hp]

/-- For every surjective physical derivative, one genuine transverse restriction is continuously invertible. -/
theorem exists_vectorCoarea_split_invertible_transverse {d k : ℕ} (L : 𝔼[d] →L[ℝ] 𝔼[k])
    (hL : Surjective L) :
    ∃ (σ : (Fin (d - k) ⊕ Fin k) ≃ Fin d) (A : 𝔼[k] ≃L[ℝ] 𝔼[k]),
      A.toContinuousLinearMap = L.comp ((vectorCoareaSplitCoordinates σ).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.inr ℝ 𝔼[d - k] 𝔼[k])) := by
  obtain ⟨pivot, σ, hσ, _, hPivot⟩ := exists_vector_coarea_column_split (coarea_row_matrix L)
    ((coarea_row_matrix_mulVec_surjective_iff L).mpr hL)
  let T := L.comp ((vectorCoareaSplitCoordinates σ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.inr ℝ 𝔼[d - k] 𝔼[k]))
  have hSelected : σ ∘ Sum.inr = (pivot : Fin k → Fin d) := funext hσ
  have hUnit : IsUnit (coarea_row_matrix T) := by
    dsimp only [T]
    rw [vectorCoarea_split_inr_matrix, hSelected]
    exact hPivot
  have hSurj : Surjective T := (coarea_row_matrix_mulVec_surjective_iff T).mp
    (Matrix.mulVec_surjective_iff_isUnit.mpr hUnit)
  let e := LinearEquiv.ofBijective T.toLinearMap
    ⟨LinearMap.injective_iff_surjective.mpr hSurj, hSurj⟩
  exact ⟨σ, e.toContinuousLinearEquiv, rfl⟩

/-- The derivative in the actual product chart has the original Cartesian columns in the chosen order. -/
theorem vectorCoarea_split_product_matrix {d m k : ℕ} (σ : (Fin m ⊕ Fin k) ≃ Fin d)
    (L : 𝔼[d] →L[ℝ] 𝔼[k]) :
    let b := (EuclideanSpace.basisFun (Fin m) ℝ).toBasis
    let c := (EuclideanSpace.basisFun (Fin k) ℝ).toBasis
    let E := (vectorCoareaSplitCoordinates σ).symm.toContinuousLinearMap
    LinearMap.toMatrix (b.prod c) c (L.comp E).toLinearMap =
      (coarea_row_matrix L).submatrix id σ := by
  dsimp only
  ext i j
  rw [Matrix.submatrix_apply, coarea_row_matrix_basis_entry, LinearMap.toMatrix_apply,
    OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr]
  have h := congrArg (vectorCoareaSplitCoordinates σ).symm (vectorCoareaSplitCoordinates_basis σ j)
  rw [ContinuousLinearEquiv.symm_apply_apply] at h
  change L ((vectorCoareaSplitCoordinates σ).symm
    (((EuclideanSpace.basisFun (Fin m) ℝ).toBasis.prod (EuclideanSpace.basisFun (Fin k) ℝ).toBasis) j)) i = _
  simp only [← h, id_eq]

/-- The product-basis derivative matrix is the concatenation of the actual horizontal and transverse restrictions. -/
theorem vectorCoarea_split_product_matrix_fromCols {d m k : ℕ} (σ : (Fin m ⊕ Fin k) ≃ Fin d)
    (L : 𝔼[d] →L[ℝ] 𝔼[k]) :
    let b := (EuclideanSpace.basisFun (Fin m) ℝ).toBasis
    let c := (EuclideanSpace.basisFun (Fin k) ℝ).toBasis
    let E := (vectorCoareaSplitCoordinates σ).symm.toContinuousLinearMap
    let B := coarea_row_matrix (L.comp (E.comp (ContinuousLinearMap.inl ℝ 𝔼[m] 𝔼[k])))
    let A := coarea_row_matrix (L.comp (E.comp (ContinuousLinearMap.inr ℝ 𝔼[m] 𝔼[k])))
    LinearMap.toMatrix (b.prod c) c (L.comp E).toLinearMap = Matrix.fromCols B A := by
  dsimp only
  rw [vectorCoarea_split_product_matrix σ L, vectorCoarea_split_inl_matrix σ L,
    vectorCoarea_split_inr_matrix σ L, vector_coarea_column_split_fromCols]

/-- The exact row Gram matrix is unchanged when the derivative is expressed with its actual split columns. -/
theorem vectorCoarea_split_row_gram {d m k : ℕ} (σ : (Fin m ⊕ Fin k) ≃ Fin d)
    (L : 𝔼[d] →L[ℝ] 𝔼[k]) :
    let E := (vectorCoareaSplitCoordinates σ).symm.toContinuousLinearMap
    let B := coarea_row_matrix (L.comp (E.comp (ContinuousLinearMap.inl ℝ 𝔼[m] 𝔼[k])))
    let A := coarea_row_matrix (L.comp (E.comp (ContinuousLinearMap.inr ℝ 𝔼[m] 𝔼[k])))
    coarea_row_gram L = Matrix.fromCols B A * (Matrix.fromCols B A)ᵀ := by
  dsimp only
  rw [vectorCoarea_split_inl_matrix, vectorCoarea_split_inr_matrix,
    ← vector_coarea_column_split_fromCols]
  exact (vector_coarea_row_gram_reindex_columns (coarea_row_matrix L) σ).symm

/-- The physical map's coarea Jacobian is the row Gram factor computed in the split orthogonal coordinates. -/
theorem vectorCoarea_split_row_gram_jacobian {d m k : ℕ} (σ : (Fin m ⊕ Fin k) ≃ Fin d)
    (L : 𝔼[d] →L[ℝ] 𝔼[k]) :
    let E := (vectorCoareaSplitCoordinates σ).symm.toContinuousLinearMap
    let B := coarea_row_matrix (L.comp (E.comp (ContinuousLinearMap.inl ℝ 𝔼[m] 𝔼[k])))
    let A := coarea_row_matrix (L.comp (E.comp (ContinuousLinearMap.inr ℝ 𝔼[m] 𝔼[k])))
    coarea_gram_jacobian L = Real.sqrt ((Matrix.fromCols B A * (Matrix.fromCols B A)ᵀ).det) := by
  dsimp only
  rw [coarea_gram_jacobian, vectorCoarea_split_row_gram σ L]

/-- The derivative of the actual physical graph, read in the split row order, is an identity above the graph derivative. -/
theorem vectorCoarea_physical_graph_matrix {d m k : ℕ} (σ : (Fin m ⊕ Fin k) ≃ Fin d)
    (C : 𝔼[m] →L[ℝ] 𝔼[k]) :
    let E := (vectorCoareaSplitCoordinates σ).symm.toContinuousLinearMap
    let G := E.comp ((ContinuousLinearMap.id ℝ 𝔼[m]).prod C)
    (coarea_row_matrix G).submatrix σ id =
      Matrix.fromRows (1 : Matrix (Fin m) (Fin m) ℝ) (coarea_row_matrix C) := by
  dsimp only
  ext i j
  cases i with
  | inl i =>
    rw [Matrix.submatrix_apply, Matrix.fromRows_apply_inl, coarea_row_matrix_basis_entry]
    change (vectorCoareaSplitCoordinates σ).symm
      ((EuclideanSpace.basisFun (Fin m) ℝ) j, C ((EuclideanSpace.basisFun (Fin m) ℝ) j))
        (σ (Sum.inl i)) = _
    rw [vectorCoarea_split_symm_apply_inl, EuclideanSpace.basisFun_apply, PiLp.single_apply, Matrix.one_apply]
  | inr i =>
    rw [Matrix.submatrix_apply, Matrix.fromRows_apply_inr, coarea_row_matrix_basis_entry,
      coarea_row_matrix_basis_entry]
    change (vectorCoareaSplitCoordinates σ).symm
      ((EuclideanSpace.basisFun (Fin m) ℝ) j, C ((EuclideanSpace.basisFun (Fin m) ℝ) j))
        (σ (Sum.inr i)) = _
    rw [vectorCoarea_split_symm_apply_inr]

/-- The metric Gram determinant of the true physical graph adds the identity and its transverse Gram term. -/
theorem vectorCoarea_physical_graph_gram_jacobian {d m k : ℕ} (σ : (Fin m ⊕ Fin k) ≃ Fin d)
    (C : 𝔼[m] →L[ℝ] 𝔼[k]) :
    let E := (vectorCoareaSplitCoordinates σ).symm.toContinuousLinearMap
    let G := E.comp ((ContinuousLinearMap.id ℝ 𝔼[m]).prod C)
    let M := coarea_row_matrix C
    rectangular_gram_jacobian G = Real.sqrt ((1 + Mᵀ * M).det) := by
  let G := (vectorCoareaSplitCoordinates σ).symm.toContinuousLinearMap.comp
    ((ContinuousLinearMap.id ℝ 𝔼[m]).prod C)
  let D := coarea_row_matrix G
  change Real.sqrt (Dᵀ * D).det = _
  have hReindex : (D.submatrix σ id)ᵀ * D.submatrix σ id = Dᵀ * D := by
    exact vector_coarea_row_gram_reindex_columns (Dᵀ) σ
  have hGraph : D.submatrix σ id = Matrix.fromRows (1 : Matrix (Fin m) (Fin m) ℝ)
      (coarea_row_matrix C) := vectorCoarea_physical_graph_matrix σ C
  rw [← hReindex, hGraph, Matrix.transpose_fromRows, Matrix.fromCols_mul_fromRows,
    Matrix.transpose_one, Matrix.one_mul]

end MathLibrary.GeometricMeasureTheory
