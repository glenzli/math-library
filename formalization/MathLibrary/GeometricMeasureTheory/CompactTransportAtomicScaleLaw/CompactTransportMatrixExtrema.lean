import MathLibrary.GeometricMeasureTheory.CompactTransportAtomicScaleLaw.CompactTransportPolytopeVertices
import MathLibrary.GeometricMeasureTheory.CompactTransportAtomicFlatTheorem.CompactTransportAtomicFlatTheorem

/-! # Extreme matrices for finite partial transport -/

open Set
open scoped BigOperators NNReal

noncomputable section

namespace MathLibrary.GeometricMeasureTheory

variable {I J : Type*}

private def matrixEntryForm (i : I) (j : J) : (I → J → ℝ) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj j : (J → ℝ) →L[ℝ] ℝ).comp
    (ContinuousLinearMap.proj i : (I → J → ℝ) →L[ℝ] (J → ℝ))

variable [Fintype I] [Fintype J]

private def transportConstraintForm : (I × J) ⊕ (I ⊕ J) → (I → J → ℝ) →L[ℝ] ℝ
  | .inl (i, j) => -matrixEntryForm i j
  | .inr (.inl i) => ∑ j, matrixEntryForm i j
  | .inr (.inr j) => ∑ i, matrixEntryForm i j

private def transportConstraintBound (a : I → ℝ) (b : J → ℝ) : (I × J) ⊕ (I ⊕ J) → ℝ
  | .inl _ => 0
  | .inr (.inl i) => a i
  | .inr (.inr j) => b j

/-- The nonnegative entries, row capacities and column capacities are exactly the three families
of continuous linear inequalities. -/
private theorem finite_partial_transport_feasible_eq_inequalities (a : I → ℝ) (b : J → ℝ) :
    {z | FinitePartialTransportFeasible a b z} =
      {z | ∀ k, transportConstraintForm k z ≤ transportConstraintBound a b k} := by
  ext z
  constructor
  · intro hz k
    rcases k with ⟨i, j⟩ | (i | j)
    · simpa [transportConstraintForm, transportConstraintBound, matrixEntryForm] using hz.1 i j
    · simpa [transportConstraintForm, transportConstraintBound, matrixEntryForm] using hz.2.1 i
    · simpa [transportConstraintForm, transportConstraintBound, matrixEntryForm] using hz.2.2 j
  · intro hz
    refine ⟨fun i j => ?_, fun i => ?_, fun j => ?_⟩
    · simpa [transportConstraintForm, transportConstraintBound, matrixEntryForm] using hz (.inl (i, j))
    · simpa [transportConstraintForm, transportConstraintBound, matrixEntryForm] using hz (.inr (.inl i))
    · simpa [transportConstraintForm, transportConstraintBound, matrixEntryForm] using hz (.inr (.inr j))

/-- The feasible matrix set is compact: a closed system in the interval of matrices
between zero and the row capacities. -/
theorem isCompact_finite_partial_transport_feasible (a : I → ℝ) (b : J → ℝ) :
    IsCompact {z | FinitePartialTransportFeasible a b z} := by
  have hClosed : IsClosed {z | FinitePartialTransportFeasible a b z} := by
    rw [finite_partial_transport_feasible_eq_inequalities, setOf_forall]
    exact isClosed_iInter fun k =>
      isClosed_le (transportConstraintForm k).continuous continuous_const
  have hBox : IsCompact (Icc (0 : I → J → ℝ) (fun i _ => a i)) := isCompact_Icc
  refine hBox.of_isClosed_subset hClosed ?_
  intro z hz
  refine ⟨hz.1, fun i j => ?_⟩
  exact (Finset.single_le_sum (fun j _ => hz.1 i j) (Finset.mem_univ j)).trans (hz.2.1 i)

/-- The zero matrix is feasible whenever all row and column capacities are nonnegative. -/
theorem finite_partial_transport_feasible_nonempty {a : I → ℝ} {b : J → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j) :
    {z | FinitePartialTransportFeasible a b z}.Nonempty := by
  refine ⟨0, fun _ _ => le_rfl, ?_, ?_⟩
  · simpa using ha
  · simpa using hb

/-- There are finitely many extreme feasible matrices, including with zero capacities. -/
theorem finite_partial_transport_extreme_points (a : I → ℝ) (b : J → ℝ) :
    (({z | FinitePartialTransportFeasible a b z} : Set (I → J → ℝ)).extremePoints ℝ).Finite := by
  rw [finite_partial_transport_feasible_eq_inequalities]
  exact finite_inequality_extreme_points transportConstraintForm (transportConstraintBound a b)

variable {E : Type*} [NormedAddCommGroup E]

private def atomicMatrixCostForm (scale : ℝ) (p : I → E) (q : J → E) :
    (I → J → ℝ) →L[ℝ] ℝ :=
  ∑ i, ∑ j, (scale * dist (p i) (q j) - 2) • matrixEntryForm i j

private theorem atomic_matrix_cost_eq_const_add_form (scale : ℝ) (p : I → E) (q : J → E)
    (a : I → ℝ≥0) (b : J → ℝ≥0) (z : I → J → ℝ) :
    compactTransportAtomicMatrixCost scale p q a b z =
      (∑ i, (a i : ℝ)) + (∑ j, (b j : ℝ)) + atomicMatrixCostForm scale p q z := by
  simp only [compactTransportAtomicMatrixCost, atomicMatrixCostForm, matrixEntryForm,
    ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, sub_mul,
    mul_assoc, Finset.sum_sub_distrib, Finset.mul_sum]
  ring

/-- For every real scale, the original matrix cost has a minimizer that is an extreme feasible
matrix. The same feasible set works at every scale. -/
theorem exists_compact_transport_atomic_matrix_extreme_minimizer (scale : ℝ)
    (p : I → E) (q : J → E) (a : I → ℝ≥0) (b : J → ℝ≥0) :
    ∃ z ∈ ({z | FinitePartialTransportFeasible
        (fun i => (a i : ℝ)) (fun j => (b j : ℝ)) z} : Set (I → J → ℝ)).extremePoints ℝ,
      ∀ w, FinitePartialTransportFeasible (fun i => (a i : ℝ)) (fun j => (b j : ℝ)) w →
        compactTransportAtomicMatrixCost scale p q a b z ≤
          compactTransportAtomicMatrixCost scale p q a b w := by
  obtain ⟨z, hz, hMin⟩ := exists_extreme_point_minimizing_continuousLinearMap
    (isCompact_finite_partial_transport_feasible (fun i => (a i : ℝ)) (fun j => (b j : ℝ)))
    (finite_partial_transport_feasible_nonempty (fun i => (a i).coe_nonneg) (fun j => (b j).coe_nonneg))
    (atomicMatrixCostForm scale p q)
  refine ⟨z, hz, fun w hw => ?_⟩
  rw [atomic_matrix_cost_eq_const_add_form, atomic_matrix_cost_eq_const_add_form]
  exact add_le_add le_rfl (hMin w hw)

end MathLibrary.GeometricMeasureTheory
