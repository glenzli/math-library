import MathLibrary.GeometricMeasureTheory.CompactTransportAtomicScaleLaw.CompactTransportAtomicScaleBehavior
import MathLibrary.GeometricMeasureTheory.CompactTransportAtomicScaleLaw.CompactTransportMatrixExtrema
import MathLibrary.GeometricMeasureTheory.CompactTransportAtomicScaleLaw.FiniteAffineEnvelopeIntervals

/-! # The finite affine lower envelope for atomic flat norms -/

open Set
open scoped NNReal ENNReal

noncomputable section

namespace MathLibrary.GeometricMeasureTheory

variable {I J E : Type*} [Fintype I] [Fintype J]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private def transportLength (p : I → E) (q : J → E) (z : I → J → ℝ) : ℝ :=
  ∑ i, ∑ j, dist (p i) (q j) * z i j

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem cost_affine_scale (p : I → E) (q : J → E) (a : I → ℝ≥0) (b : J → ℝ≥0)
    (z : I → J → ℝ) (scale : ℝ) :
    compactTransportAtomicMatrixCost scale p q a b z =
      compactTransportAtomicMatrixCost 0 p q a b z + transportLength p q z * scale := by
  simp only [compactTransportAtomicMatrixCost, transportLength, zero_mul, add_zero, mul_comm scale]

/-- The original flat norm on positive scales is the lower envelope of the
affine matrix costs of the actual finite feasible vertex set.

Math Workspace anchor: h-17582659c8f19af9
-/
theorem compact_transport_atomic_flat_scale_piecewise
    (p : I → E) (q : J → E) (a : I → ℝ≥0) (b : J → ℝ≥0) :
    let flat := fun scale : ℝ => (euclideanScaledFlatNorm scale (compactTransportAtomicDifference p q a b)).toReal
    let vertices := ({z | FinitePartialTransportFeasible (fun i => (a i : ℝ))
      (fun j => (b j : ℝ)) z} : Set (I → J → ℝ)).extremePoints ℝ
    ContinuousOn flat (Ioi 0) ∧ ∃ knots : Finset ℝ,
      (∀ x > 0, x ∉ knots → ∃ z ∈ vertices, ∃ l r : ℝ, 0 < l ∧ l < x ∧ x < r ∧
        EqOn flat (fun t => compactTransportAtomicMatrixCost t p q a b z) (Ioo l r)) ∧
      ∀ U : Set ℝ, U.OrdConnected → U.Nonempty → U ⊆ Ioi 0 → (∀ x ∈ U, x ∉ knots) →
        ∃ z ∈ vertices, EqOn flat (fun t => compactTransportAtomicMatrixCost t p q a b z)
          (closure U ∩ Ioi 0) := by
  classical
  dsimp only
  let V := ({z | FinitePartialTransportFeasible
    (fun i => (a i : ℝ)) (fun j => (b j : ℝ)) z} : Set (I → J → ℝ)).extremePoints ℝ
  letI : Fintype ↥V := (finite_partial_transport_extreme_points (fun i => (a i : ℝ))
    (fun j => (b j : ℝ))).fintype
  have hV : V.Nonempty := by
    obtain ⟨z, hz, _⟩ := exists_compact_transport_atomic_matrix_extreme_minimizer 1 p q a b
    exact ⟨z, hz⟩
  letI : Nonempty ↥V := hV.to_subtype
  let flat (r : ℝ) := (euclideanScaledFlatNorm r (compactTransportAtomicDifference p q a b)).toReal
  let c (z : V) := compactTransportAtomicMatrixCost 0 p q a b z.val
  let d (z : V) := transportLength p q z.val
  have hEnv : ∀ x > 0, ∃ i : V, flat x = c i + d i * x ∧ ∀ j : V, flat x ≤ c j + d j * x := by
    intro x hx
    obtain ⟨z, hz, hMin⟩ := exists_compact_transport_atomic_matrix_extreme_minimizer x p q a b
    obtain ⟨w, hw, _, hFlat, hW⟩ := exists_min_atomic_matrix_cost_of_positive_scale p q a b hx
    have hF : FinitePartialTransportFeasible (fun i => (a i : ℝ)) (fun j => (b j : ℝ)) z :=
      hz.1
    have hEq : flat x = compactTransportAtomicMatrixCost x p q a b z := by
      change (euclideanScaledFlatNorm x (compactTransportAtomicDifference p q a b)).toReal = _
      rw [hFlat]
      exact (hW z hF).antisymm (hMin w hw)
    refine ⟨⟨z, hz⟩, hEq.trans (cost_affine_scale p q a b z x), fun j => ?_⟩
    exact hEq.le.trans ((hMin j.val j.property.1).trans_eq
      (cost_affine_scale p q a b j.val x))
  have hContinuous := continuousOn_finite_affine_lower_envelope hEnv
  refine ⟨hContinuous, finiteAffineEnvelopeBreakpoints c d, ?_, ?_⟩
  · intro x hx hNot
    obtain ⟨z, l, r, hl, hlx, hxr, hEq⟩ := exists_affine_eqOn_near_finite_affine_envelope hEnv hx hNot
    exact ⟨z.val, z.property, l, r, hl, hlx, hxr,
      fun t ht => (hEq ht).trans (cost_affine_scale p q a b z.val t).symm⟩
  · intro U hU hNonempty hPositive hNo
    obtain ⟨z, hEq⟩ := exists_affine_eqOn_ordConnected_finite_affine_envelope hEnv hU hNonempty hPositive hNo
    refine ⟨z.val, z.property, ?_⟩
    have hAffine : Continuous (fun t : ℝ => c z + d z * t) :=
      continuous_const.add (continuous_const.mul continuous_id)
    have hClosed : EqOn flat (fun t => c z + d z * t) (closure U ∩ Ioi 0) :=
      hEq.of_subset_closure (hContinuous.mono inter_subset_right) hAffine.continuousOn
        (fun _ ht => ⟨subset_closure ht, hPositive ht⟩) inter_subset_left
    exact fun t ht => (hClosed ht).trans (cost_affine_scale p q a b z.val t).symm

/-- The atomic flat norm is nondecreasing, concave and piecewise affine on
positive scales. Dilation acts by rescaling the positive scale.

Math Workspace anchor: h-250e283e495e35ed
-/
theorem compact_transport_atomic_flat_scale_properties
    (p : I → E) (q : J → E) (a : I → ℝ≥0) (b : J → ℝ≥0) :
    let flat := fun scale : ℝ => (euclideanScaledFlatNorm scale (compactTransportAtomicDifference p q a b)).toReal
    MonotoneOn flat (Ioi 0) ∧ ConcaveOn ℝ (Ioi 0) flat ∧ ContinuousOn flat (Ioi 0) ∧
      (∃ knots : Finset ℝ, ∀ x > 0, x ∉ knots →
        ∃ z ∈ ({z | FinitePartialTransportFeasible
          (fun i => (a i : ℝ)) (fun j => (b j : ℝ)) z} : Set (I → J → ℝ)).extremePoints ℝ,
          ∃ l r : ℝ, 0 < l ∧ l < x ∧ x < r ∧
            EqOn flat (fun t => compactTransportAtomicMatrixCost t p q a b z) (Ioo l r)) ∧
      ∀ scale > 0, ∀ t > 0,
        euclideanScaledFlatNorm scale
          (compactTransportAtomicDifference (fun i => t • p i) (fun j => t • q j) a b) =
          euclideanScaledFlatNorm (scale * t) (compactTransportAtomicDifference p q a b) := by
  obtain ⟨hCont, knots, hLocal, _⟩ := compact_transport_atomic_flat_scale_piecewise p q a b
  exact ⟨monotoneOn_compact_transport_atomic_flat_scale p q a b,
    concaveOn_compact_transport_atomic_flat_scale p q a b, hCont, ⟨knots, hLocal⟩,
    fun _ hScale _ hT => compact_transport_atomic_scaled_flat_norm_dilation p q a b hScale hT⟩

end MathLibrary.GeometricMeasureTheory
