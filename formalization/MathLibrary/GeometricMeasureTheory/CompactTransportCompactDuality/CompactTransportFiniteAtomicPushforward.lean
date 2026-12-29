import MathLibrary.GeometricMeasureTheory.CompactTransportWeakFlatConvergence.CompactTransportAtomicResidual
import Mathlib.MeasureTheory.Measure.FiniteMeasure

/-! # Atomic representations of finite-range pushforwards -/

open Filter MeasureTheory Set
open scoped BigOperators ENNReal NNReal

noncomputable section

namespace MathLibrary.GeometricMeasureTheory

variable {X K : Type*} [MeasurableSpace X] [MeasurableSpace K] [MeasurableSingletonClass K]

/-- The pushforward by a measurable finite-range map is the finite atomic
measure indexed by its actual range, with each weight the mass of the
corresponding singleton in the pushforward. -/
theorem finite_measure_map_eq_compact_transport_atomic_measure (μ : FiniteMeasure X)
    {q : X → K} (hq : Measurable q) (hFinite : (range q).Finite) :
    letI : Fintype ↥(range q) := hFinite.fintype
    (μ.map q : Measure K) =
      compactTransportAtomicMeasure (Subtype.val : range q → K) (fun i => μ.map q {(i : K)}) := by
  letI : Fintype ↥(range q) := hFinite.fintype
  let a (y : K) := μ.map q {y}
  change (μ.map q : Measure K) =
    compactTransportAtomicMeasure (Subtype.val : range q → K) (fun i => a (i : K))
  have hRange : ∀ᵐ x ∂(μ : Measure X), q x ∈ (range q).toFinset :=
    Eventually.of_forall fun x => mem_toFinset.mpr (mem_range_self x)
  calc
    _ = ∑ y ∈ (range q).toFinset, (μ : Measure X) (q ⁻¹' {y}) • Measure.dirac y :=
      (Measure.ae_mem_finset_iff_map_eq_sum_dirac hq.aemeasurable).mp hRange
    _ = ∑ y ∈ (range q).toFinset, a y • Measure.dirac y := by
      refine Finset.sum_congr rfl fun y _ => ?_
      change (μ : Measure X) (q ⁻¹' {y}) • Measure.dirac y = (a y : ℝ≥0∞) • Measure.dirac y
      rw [show (a y : ℝ≥0∞) = (μ.map q : Measure K) {y} from
        FiniteMeasure.ennreal_coeFn_eq_coeFn_toMeasure _ _,
        FiniteMeasure.toMeasure_map, Measure.map_apply hq (measurableSet_singleton y)]
    _ = _ := by
      unfold compactTransportAtomicMeasure
      exact Finset.sum_subtype (range q).toFinset (fun _ => mem_toFinset) _

end MathLibrary.GeometricMeasureTheory
