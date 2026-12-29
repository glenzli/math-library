import MathLibrary.GeometricMeasureTheory.RegularVectorCoarea.CountableRegularVectorCoarea
import MathLibrary.GeometricMeasureTheory.RegularVectorCoarea.VectorCoareaZeroDimension
import MathLibrary.GeometricMeasureTheory.VectorCoareaChart.VectorCoareaActualChart

namespace MathLibrary.GeometricMeasureTheory

open MeasureTheory Set
open scoped ENNReal

local notation "𝔼[" n "]" => EuclideanSpace ℝ (Fin n)

theorem exists_regularVectorCoareaChart {d k : ℕ} {f : 𝔼[d] → 𝔼[k]} {U : Set 𝔼[d]}
    (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U) {x : 𝔼[d]} (hx : x ∈ vectorCoareaRegularPoints f U) :
    ∃ C : RegularVectorCoareaChart (d-k) f U, x ∈ C.chart.source := by
  obtain ⟨σ, C, hSource, hSub, hForward, hSmooth, hRatio⟩ :=
    exists_vectorCoarea_actual_chart hU hf hx.1 hx.2
  exact ⟨{ coordinates := vectorCoareaSplitCoordinates σ, chart := C,
           preserves_volume := vectorCoareaSplitCoordinates_preserves_volume σ,
           source_subset := hSub, forward_coordinates := fun u _ => congrFun hForward u,
           smooth_inverse := hSmooth, derivative_ratio := hRatio }, hSource⟩

/-- The regular vector coarea formula for a genuine C¹ map on an open Euclidean domain.
The fibres carry the prescribed normalized Hausdorff measure, including dimension zero.

Math Workspace anchor: h-b68fd9ede9ceb271
-/
theorem regular_vector_coarea {d k : ℕ} {f : 𝔼[d] → 𝔼[k]} {U : Set 𝔼[d]}
    (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U) {g : 𝔼[d] → ℝ≥0∞} (hg : Measurable g) :
    Measurable (fun t : 𝔼[k] => ∫⁻ x in vectorCoareaRegularPoints f U ∩ f ⁻¹' {t}, g x
      ∂(normalizedHausdorffMeasure (d-k) : Measure 𝔼[d])) ∧
    (∫⁻ x in vectorCoareaRegularPoints f U, g x * ENNReal.ofReal (coarea_gram_jacobian (fderiv ℝ f x))) =
      ∫⁻ t : 𝔼[k], ∫⁻ x in vectorCoareaRegularPoints f U ∩ f ⁻¹' {t}, g x
        ∂(normalizedHausdorffMeasure (d-k) : Measure 𝔼[d]) :=
  regular_vector_coarea_of_chart_cover hU hf (fun _ hx => exists_regularVectorCoareaChart hU hf hx) hg

end MathLibrary.GeometricMeasureTheory
