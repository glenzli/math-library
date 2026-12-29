import MathLibrary.GeometricMeasureTheory.FourCornerCantor.FourCornerCantorCode
import MathLibrary.GeometricMeasureTheory.FourCornerCantor.FourCornerCantorMeasureLower
import MathLibrary.GeometricMeasureTheory.NullProjectionCurves.NullProjectionsUnrectifiability

/-! # Pure unrectifiability of the actual four-corner Cantor dust -/

open MeasureTheory Set
open scoped ENNReal NNReal

namespace MathLibrary.GeometricMeasureTheory

/-- The Cartesian product of the literal base-four Cantor set in the
two orthogonal coordinate directions of the Euclidean plane. -/
def fourCornerCantorDust : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | p 0 ∈ fourCornerCantorSet ∧ p 1 ∈ fourCornerCantorSet}

/-- The specific coordinate Cantor set is Lebesgue null. -/
theorem four_corner_cantor_volume_zero : (volume : Measure ℝ) fourCornerCantorSet = 0 := by
  rw [four_corner_cantor_set_eq_retention, ← hausdorffMeasure_real]
  exact retentionCantor_hausdorffMeasure_zero (by norm_num) (by norm_num)
    (by rw [quarter_retention_exponent]; norm_num)

/-- Every Lipschitz curve meets the four-corner Cantor dust in a set
of zero actual one-dimensional Hausdorff measure.

Math Workspace anchor: h-10e5871ea21739ac
-/
theorem four_corner_cantor_dust_purely_unrectifiable {T : Set ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {L : ℝ≥0} (hγ : LipschitzOnWith L γ T) :
    (Measure.hausdorffMeasure 1 : Measure (EuclideanSpace ℝ (Fin 2))) (fourCornerCantorDust ∩ γ '' T) = 0 :=
  hausdorffMeasure_one_null_product_inter_lipschitzOn_image four_corner_cantor_volume_zero
    four_corner_cantor_volume_zero hγ

/-- The curve may also be defined directly on its parameter set. -/
theorem four_corner_cantor_dust_inter_lipschitz_curve {T : Set ℝ}
    {γ : T → EuclideanSpace ℝ (Fin 2)} {L : ℝ≥0} (hγ : LipschitzWith L γ) :
    (Measure.hausdorffMeasure 1 : Measure (EuclideanSpace ℝ (Fin 2))) (fourCornerCantorDust ∩ range γ) = 0 :=
  hausdorffMeasure_one_null_product_inter_lipschitz_curve four_corner_cantor_volume_zero
    four_corner_cantor_volume_zero hγ

end MathLibrary.GeometricMeasureTheory
