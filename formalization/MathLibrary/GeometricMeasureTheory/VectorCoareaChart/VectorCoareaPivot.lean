import MathLibrary.GeometricMeasureTheory.LipschitzCurveArea.CurveAreaLineCoordinates
import MathLibrary.GeometricMeasureTheory.VectorCoareaTargetChange.CoareaTargetJacobian
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Logic.Equiv.Fin.Basic

open Function Matrix Module Set WithLp

namespace MathLibrary.GeometricMeasureTheory

local notation "𝔼[" n "]" => EuclideanSpace ℝ (Fin n)

/-- A surjective rectangular matrix has a square invertible submatrix formed by actual distinct columns. -/
theorem exists_vector_coarea_pivot_columns {d k : ℕ} (D : Matrix (Fin k) (Fin d) ℝ)
    (hD : Surjective D.mulVecLin) :
    ∃ pivot : Fin k ↪ Fin d, IsUnit (D.submatrix id pivot) := by
  classical
  have hSpan : Submodule.span ℝ (range D.col) = ⊤ := by
    rw [← Matrix.range_mulVecLin, LinearMap.range_eq_top.mpr hD]
  obtain ⟨ι, a, ha, hSpan', hIndep⟩ := exists_linearIndependent' ℝ D.col
  letI : Fintype ι := Fintype.ofInjective a ha
  have hCard : Fintype.card ι = k := by
    calc
      _ = finrank ℝ (Submodule.span ℝ (range (D.col ∘ a))) := (finrank_span_eq_card hIndep).symm
      _ = _ := by rw [hSpan', hSpan, finrank_top, finrank_pi, Fintype.card_fin]
  let e : Fin k ≃ ι := (Fintype.equivFinOfCardEq hCard).symm
  let pivot : Fin k ↪ Fin d := ⟨a ∘ e, ha.comp e.injective⟩
  exact ⟨pivot, Matrix.linearIndependent_cols_iff_isUnit.mp (hIndep.comp e e.injective)⟩

/-- The complementary coordinates form the horizontal block and the chosen pivots form the last block. -/
theorem exists_vector_coarea_column_split {d k : ℕ} (D : Matrix (Fin k) (Fin d) ℝ)
    (hD : Surjective D.mulVecLin) :
    ∃ (pivot : Fin k ↪ Fin d) (σ : (Fin (d - k) ⊕ Fin k) ≃ Fin d),
      (∀ i : Fin k, σ (Sum.inr i) = pivot i) ∧
      range (σ ∘ Sum.inl) = (range pivot)ᶜ ∧
      IsUnit (D.submatrix id pivot) := by
  classical
  obtain ⟨pivot, hPivot⟩ := exists_vector_coarea_pivot_columns D hD
  let S : Set (Fin d) := range pivot
  let eSelected : Fin k ≃ S := Equiv.ofInjective pivot pivot.injective
  have hComp : Fintype.card (Sᶜ : Set (Fin d)) = d - k := by
    rw [Fintype.card_compl_set, ← Fintype.card_congr eSelected, Fintype.card_fin, Fintype.card_fin]
  let eOther : Fin (d - k) ≃ (Sᶜ : Set (Fin d)) := (Fintype.equivFinOfCardEq hComp).symm
  let σ : (Fin (d - k) ⊕ Fin k) ≃ Fin d :=
    ((Equiv.sumCongr eOther eSelected).trans (Equiv.sumComm _ _)).trans (Equiv.Set.sumCompl S)
  refine ⟨pivot, σ, ?_, ?_, hPivot⟩
  · intro i
    rfl
  · ext j
    constructor
    · rintro ⟨i, rfl⟩
      exact (eOther i).property
    · intro hj
      obtain ⟨i, hi⟩ := eOther.surjective ⟨j, hj⟩
      exact ⟨i, congrArg Subtype.val hi⟩

/-- The disjoint blocks are genuinely the first and last segments of a coordinate permutation. -/
theorem vector_coarea_column_split_as_perm {m k d : ℕ} (σ : (Fin m ⊕ Fin k) ≃ Fin d) :
    ∃ (h : m + k = d) (p : Equiv.Perm (Fin d)),
      (∀ i : Fin m, p (Fin.cast h (Fin.castAdd k i)) = σ (Sum.inl i)) ∧
      (∀ i : Fin k, p (Fin.cast h (Fin.natAdd m i)) = σ (Sum.inr i)) := by
  have h : m + k = d := by simpa only [Fintype.card_sum, Fintype.card_fin] using Fintype.card_congr σ
  let e : (Fin m ⊕ Fin k) ≃ Fin d := finSumFinEquiv.trans (finCongr h)
  refine ⟨h, e.symm.trans σ, ?_, ?_⟩
  · intro i
    change σ (e.symm (e (Sum.inl i))) = _
    rw [Equiv.symm_apply_apply]
  · intro i
    change σ (e.symm (e (Sum.inr i))) = _
    rw [Equiv.symm_apply_apply]

/-- In the horizontal/transverse indexing, the original matrix really is the concatenation of the two submatrices. -/
theorem vector_coarea_column_split_fromCols {m k d : ℕ} (D : Matrix (Fin k) (Fin d) ℝ)
    (σ : (Fin m ⊕ Fin k) ≃ Fin d) :
    D.submatrix id σ =
      Matrix.fromCols (D.submatrix id (σ ∘ Sum.inl)) (D.submatrix id (σ ∘ Sum.inr)) := by
  ext i j
  cases j <;> rfl

/-- A bijective column permutation preserves the entire row Gram matrix, not only its determinant. -/
theorem vector_coarea_row_gram_reindex_columns {k : ℕ} {ι κ : Type*} [Fintype ι] [Fintype κ]
    (D : Matrix (Fin k) ι ℝ) (σ : κ ≃ ι) :
    D.submatrix id σ * (D.submatrix id σ)ᵀ = D * Dᵀ := by
  ext i j
  simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq] using
    σ.sum_comp (fun a => D i a * D j a)

theorem vector_coarea_mulVecLin_surjective_iff_rank {d k : ℕ} (D : Matrix (Fin k) (Fin d) ℝ) :
    Surjective D.mulVecLin ↔ D.rank = k := by
  rw [← LinearMap.range_eq_top]
  constructor
  · intro h
    rw [Matrix.rank, h, finrank_top, finrank_pi, Fintype.card_fin]
  · intro h
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_pi, Fintype.card_fin]
    exact h

/-- The square root of the actual row Gram determinant is positive exactly at full row rank. -/
theorem vector_coarea_row_gram_sqrt_pos_iff {d k : ℕ} (D : Matrix (Fin k) (Fin d) ℝ) :
    0 < Real.sqrt (D * Dᵀ).det ↔ Surjective D.mulVecLin := by
  have hGram := Matrix.posSemidef_self_mul_conjTranspose D
  rw [Matrix.conjTranspose_eq_transpose_of_trivial] at hGram
  rw [Real.sqrt_pos, lt_iff_le_and_ne, and_iff_right hGram.det_nonneg, ne_comm,
    ← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_surjective_iff_isUnit]
  change Surjective (D * Dᵀ).mulVecLin ↔ _
  rw [vector_coarea_mulVecLin_surjective_iff_rank, vector_coarea_mulVecLin_surjective_iff_rank,
    Matrix.rank_self_mul_transpose]

/-- Matrix multiplication in the Cartesian coordinates is exactly the Euclidean linear map. -/
theorem coarea_row_matrix_mulVec_apply {d k : ℕ} (A : 𝔼[d] →L[ℝ] 𝔼[k]) (x : 𝔼[d]) :
    (coarea_row_matrix A).mulVecLin (ofLp x) = ofLp (A x) := by
  exact LinearMap.toMatrix_mulVec_repr (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
    (EuclideanSpace.basisFun (Fin k) ℝ).toBasis A.toLinearMap x

theorem coarea_row_matrix_mulVec_surjective_iff {d k : ℕ} (A : 𝔼[d] →L[ℝ] 𝔼[k]) :
    Surjective (coarea_row_matrix A).mulVecLin ↔ Surjective A := by
  constructor
  · intro h y
    obtain ⟨x, hx⟩ := h (ofLp y)
    refine ⟨toLp 2 x, ?_⟩
    apply ofLp_injective
    exact (coarea_row_matrix_mulVec_apply A (toLp 2 x)).symm.trans hx
  · intro h y
    obtain ⟨x, hx⟩ := h (toLp 2 y)
    exact ⟨ofLp x, by rw [coarea_row_matrix_mulVec_apply, hx]⟩

theorem coarea_gram_jacobian_nonneg {d k : ℕ} (A : 𝔼[d] →L[ℝ] 𝔼[k]) :
    0 ≤ coarea_gram_jacobian A := Real.sqrt_nonneg _

/-- The actual Euclidean row Gram Jacobian is positive precisely when the derivative is onto. -/
theorem coarea_gram_jacobian_pos_iff_surjective {d k : ℕ} (A : 𝔼[d] →L[ℝ] 𝔼[k]) :
    0 < coarea_gram_jacobian A ↔ Surjective A := by
  rw [coarea_gram_jacobian, coarea_row_gram, vector_coarea_row_gram_sqrt_pos_iff,
    coarea_row_matrix_mulVec_surjective_iff]

theorem coarea_gram_jacobian_eq_zero_iff_not_surjective {d k : ℕ} (A : 𝔼[d] →L[ℝ] 𝔼[k]) :
    coarea_gram_jacobian A = 0 ↔ ¬ Surjective A := by
  rw [← coarea_gram_jacobian_pos_iff_surjective, not_lt]
  exact ⟨fun h => h.le, fun h => h.antisymm (coarea_gram_jacobian_nonneg A)⟩

/-- With equal domain and target dimensions, the Gram Jacobian gives the absolute determinant. -/
theorem coarea_gram_jacobian_eq_abs_det {k : ℕ} (A : 𝔼[k] →L[ℝ] 𝔼[k]) :
    coarea_gram_jacobian A = |A.det| := by
  rw [coarea_gram_jacobian, coarea_row_gram, Matrix.det_mul, Matrix.det_transpose,
    coarea_row_matrix, LinearMap.det_toMatrix, ← sq, Real.sqrt_sq_eq_abs]

/-- For one output coordinate, the Jacobian is the norm of the gradient vector. -/
theorem coarea_gram_jacobian_eq_gradient_norm {d : ℕ} (A : 𝔼[d] →L[ℝ] 𝔼[1]) :
    coarea_gram_jacobian A = ‖A.adjoint (EuclideanSpace.single 0 1)‖ := by
  rw [coarea_gram_jacobian_eq_rectangular_gram_jacobian_adjoint, rectangular_gram_jacobian_euclidean_line]

end MathLibrary.GeometricMeasureTheory
