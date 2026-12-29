import MathLibrary.GeometricMeasureTheory.FiniteTransportDuality.CompactTransportFiniteStrongDuality
import MathLibrary.GeometricMeasureTheory.FiniteTransportDuality.CompactTransportDualPotential
import MathLibrary.GeometricMeasureTheory.CompactTransportCompactDuality.CompactTransportFiniteMatrixPlan
import MathLibrary.GeometricMeasureTheory.CompactTransportPlanFlatBounds.CompactTransportWeakDuality
import Mathlib.MeasureTheory.Measure.FiniteMeasure

/-! # Strong duality for actual finite atomic measures on a compact carrier -/

open MeasureTheory
open scoped BigOperators BoundedContinuousFunction NNReal

noncomputable section

namespace MathLibrary.GeometricMeasureTheory

variable {I J K : Type*} [Fintype I] [Fintype J]
  [MetricSpace K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]

/-- The real cost of a feasible finite atomic plan is read exactly by a bounded
Lipschitz test. The endpoint labels are arbitrary, including repeated and shared
points, and either index type may be empty. -/
theorem exists_compact_transport_atomic_plan_and_test (L : ℝ≥0)
    (p : I → K) (q : J → K) (a : I → ℝ≥0) (b : J → ℝ≥0) :
    ∃ (π : FiniteMeasure (K × K)) (f : K →ᵇ ℝ),
      IsPartialTransportCoupling (compactTransportAtomicMeasure p a)
        (compactTransportAtomicMeasure q b) (π : Measure (K × K)) ∧
      LipschitzWith L f ∧ (∀ x, |f x| ≤ 1) ∧
      partialTransportCouplingCost (L : ℝ) (compactTransportAtomicMeasure p a)
        (compactTransportAtomicMeasure q b) (π : Measure (K × K)) =
        (∫ x, f x ∂compactTransportAtomicMeasure p a) -
          (∫ x, f x ∂compactTransportAtomicMeasure q b) := by
  let w (i : I) (j : J) : ℝ := 2 - (L : ℝ) * dist (p i) (q j)
  have hw (i : I) (j : J) : w i j ≤ 2 := sub_le_self _ (mul_nonneg L.coe_nonneg dist_nonneg)
  obtain ⟨z, u, v, hz, huv, _, _, _, _, hEq⟩ := exists_finite_partial_transport_strong_duality
    (fun i => (a i : ℝ)) (fun j => (b j : ℝ)) w (fun i => (a i).coe_nonneg) (fun j => (b j).coe_nonneg) hw
  let π : FiniteMeasure (K × K) := ⟨compactTransportMatrixPlan p q z, inferInstance⟩
  have hπ : IsPartialTransportCoupling (compactTransportAtomicMeasure p a)
      (compactTransportAtomicMeasure q b) (π : Measure (K × K)) :=
    compact_transport_matrix_plan_is_partial_coupling p q a b z hz.1 hz.2.1 hz.2.2
  let φ := compactTransportDualPotential L p u
  have hφLip : LipschitzWith L φ := compact_transport_dual_potential_lipschitz L p u
  let f : K →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact ⟨φ, hφLip.continuous⟩
  have hfLip : LipschitzWith L f := hφLip
  have hfBound : ∀ x, |f x| ≤ 1 := abs_compact_transport_dual_potential_le_one L p u
  refine ⟨π, f, hπ, hfLip, hfBound, le_antisymm ?_
    (partial_transport_test_le_coupling_cost hπ f hfLip hfBound)⟩
  calc
    _ = (∑ i, (a i : ℝ)) + (∑ j, (b j : ℝ)) - finitePartialTransportReward w z :=
      partial_transport_coupling_cost_matrix_plan p q a b z hz.1 L
    _ = (∑ i, (a i : ℝ)) + (∑ j, (b j : ℝ)) - (∑ i, (a i : ℝ) * u i) - ∑ j, (b j : ℝ) * v j := by
      rw [hEq, finitePartialTransportPriceCost]
      ring
    _ ≤ (∑ i, (a i : ℝ) * φ (p i)) - ∑ j, (b j : ℝ) * φ (q j) :=
      compact_transport_dual_potential_weighted_bound L p q u v (fun i => (a i : ℝ)) (fun j => (b j : ℝ))
        huv.1 huv.2.1 huv.2.2 (fun i => (a i).coe_nonneg) (fun j => (b j).coe_nonneg)
    _ = _ := by
      simp only [compact_transport_atomic_measure_integral, smul_eq_mul]
      rfl

end MathLibrary.GeometricMeasureTheory
