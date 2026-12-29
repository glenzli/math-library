import MathLibrary.GeometricMeasureTheory.CompactTransportAtomicFlatTheorem.CompactTransportAtomicFlatTheorem
import Mathlib.MeasureTheory.VectorMeasure.Basic

/-! # Dilation of an atomic configuration as a signed-measure pushforward -/

open MeasureTheory
open scoped BigOperators NNReal

namespace MathLibrary.GeometricMeasureTheory

variable {I J E : Type*} [Fintype I] [Fintype J]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]

private theorem atomic_measure_map_dilation (p : I → E) (a : I → ℝ≥0) (t : ℝ) :
    (compactTransportAtomicMeasure p a).map (fun x : E => t • x) =
      compactTransportAtomicMeasure (fun i => t • p i) a := by
  have h : Measurable (fun x : E => t • x) := (continuous_const.smul continuous_id).measurable
  unfold compactTransportAtomicMeasure
  rw [← Measure.mapₗ_apply_of_measurable h, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Measure.mapₗ_apply_of_measurable h, Measure.map_smul, Measure.map_dirac' h]

/-- The true signed pushforward of the atomic difference under dilation
is the signed difference formed from the scaled labels, with the original
weights. The labels need not be distinct. -/
theorem compact_transport_atomic_signed_measure_map_dilation
    (p : I → E) (q : J → E) (a : I → ℝ≥0) (b : J → ℝ≥0) (t : ℝ) :
    ((compactTransportAtomicMeasure p a).toSignedMeasure -
      (compactTransportAtomicMeasure q b).toSignedMeasure).map (fun x : E => t • x) =
      (compactTransportAtomicMeasure (fun i => t • p i) a).toSignedMeasure -
        (compactTransportAtomicMeasure (fun j => t • q j) b).toSignedMeasure := by
  have h : Measurable (fun x : E => t • x) := (continuous_const.smul continuous_id).measurable
  apply VectorMeasure.ext
  intro A hA
  rw [VectorMeasure.map_apply _ h hA, VectorMeasure.sub_apply, VectorMeasure.sub_apply,
    Measure.toSignedMeasure_apply_measurable (h hA), Measure.toSignedMeasure_apply_measurable (h hA),
    Measure.toSignedMeasure_apply_measurable hA, Measure.toSignedMeasure_apply_measurable hA]
  simp only [measureReal_def, ← Measure.map_apply h hA, atomic_measure_map_dilation]

/-- The current used in the dilation theorem acts by integration against
the actual pushed positive and negative input measures. -/
theorem compact_transport_atomic_difference_dilation_pushforward_apply
    (p : I → E) (q : J → E) (a : I → ℝ≥0) (b : J → ℝ≥0) (t : ℝ) (φ : EuclideanZeroTest E) :
    compactTransportAtomicDifference (fun i => t • p i) (fun j => t • q j) a b φ =
      ((∫ x, φ x ∂(compactTransportAtomicMeasure p a).map (fun x : E => t • x)) -
        ∫ x, φ x ∂(compactTransportAtomicMeasure q b).map (fun x : E => t • x)) := by
  rw [atomic_measure_map_dilation, atomic_measure_map_dilation,
    compact_transport_atomic_difference_apply, compactTransportAtomicContrast]
  simp only [compact_transport_atomic_measure_integral, smul_eq_mul]

end MathLibrary.GeometricMeasureTheory
