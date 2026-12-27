import MathLibrary.Analysis.CoareaFormula.ScalarChartJacobianChange
import MathLibrary.Analysis.CoareaFormula.ScalarChartSliceTransport
import MathLibrary.Analysis.CoareaFormula.ScalarCoareaChartFactors

namespace MathLibrary.Analysis.ScalarCoareaChart

open Filter MeasureTheory
open scoped ENNReal

local notation "𝔼[" n "]" => EuclideanSpace ℝ (Fin n)

variable {m : ℕ} {u : 𝔼[m + 1] → ℝ} (C : ScalarCoareaChart u)

/-- Almost every fixed-height slice uses the actual gradient-to-partial density
of the chart. The identity is with the genuine derivative of the inverse slice. -/
theorem ae_areaDensity_hasSliceGramDensity :
    ∀ᵐ t : ℝ ∂volume, C.HasSliceGramDensity t C.areaDensity :=
  C.ae_height_slice_factors.mono fun _ h => h.mono fun _ hv =>
    (congrArg ENNReal.ofReal hv.1).symm

/-- The coarea equality on one verified chart, with its actual source-level
Hausdorff integrals measurable for the completion of the height measure. -/
theorem lintegral_gradient_eq_lintegral_sourceLevels {w : 𝔼[m + 1] → ℝ≥0∞}
    (hw : Measurable w) :
    AEMeasurable (fun t : ℝ => ∫⁻ x in C.sourceLevel t, w x ∂μHE[m]) volume ∧
      (∫⁻ x in C.source, w x * ENNReal.ofReal ‖gradient u x‖) =
        ∫⁻ t : ℝ, ∫⁻ x in C.sourceLevel t, w x ∂μHE[m] := by
  have hLevels := C.lintegral_sourceLevels_eq_target C.measurable_areaDensity hw
    C.ae_areaDensity_hasSliceGramDensity
  exact ⟨hLevels.1, (C.lintegral_gradient_eq_lintegral_areaDensity w).trans hLevels.2⟩

end MathLibrary.Analysis.ScalarCoareaChart
