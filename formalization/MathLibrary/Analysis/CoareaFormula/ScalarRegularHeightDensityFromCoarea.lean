import MathLibrary.Analysis.CoareaFormula.LipschitzScalarCoarea
import MathLibrary.Analysis.CoareaFormula.ScalarRegularHeightDensity

namespace MathLibrary.Analysis

open MeasureTheory Set
open scoped ENNReal NNReal

local notation "Space[" n "]" => EuclideanSpace ℝ (Fin n)

/-- A differentiable point has positive gradient norm exactly when its
gradient is nonzero. -/
theorem scalar_coarea_regular_set_eq_scalarRegularPoints {d : ℕ}
    (u : Space[d + 1] → ℝ) (U : Set Space[d + 1]) :
    scalar_coarea_regular_set u U = scalarRegularPoints u U := by
  ext x
  simp [scalar_coarea_regular_set, scalarRegularPoints, norm_pos_iff]

/-- The unweighted regular-domain volume of a Lipschitz height has the
reciprocal-gradient slice integral as its Lebesgue density.

Math Workspace anchor: h-0df2d58f455ed1a6
-/
theorem lipschitz_scalar_regular_height_density {d : ℕ} {u : Space[d + 1] → ℝ}
    {U : Set Space[d + 1]} {K : ℝ≥0} (hU : IsOpen U) (hu : LipschitzOnWith K u U) :
    let ν := Measure.map u (volume.restrict (scalarRegularPoints u U))
    AEMeasurable (scalar_regular_height_density u U) volume ∧
      ν = volume.withDensity (scalar_regular_height_density u U) ∧
      ν ≪ (volume : Measure ℝ) := by
  obtain ⟨hMeas, hDensity⟩ := scalar_regular_height_density_of_coarea hU.measurableSet
    hu.continuousOn (fun _ hw => lipschitz_scalar_coarea hU hu hw)
  rw [scalar_coarea_regular_set_eq_scalarRegularPoints] at hDensity
  refine ⟨hMeas, hDensity, ?_⟩
  rw [hDensity]
  exact withDensity_absolutelyContinuous _ _

end MathLibrary.Analysis
