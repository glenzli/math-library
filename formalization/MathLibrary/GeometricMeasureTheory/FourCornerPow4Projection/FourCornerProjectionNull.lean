import MathLibrary.GeometricMeasureTheory.FourCornerCantorDust.FourCornerCantorDust
import MathLibrary.GeometricMeasureTheory.RieszProjection.PlanarScalarProjection
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! # Nullity transfers to the corresponding unit orthogonal projection -/

open MeasureTheory Set
open scoped Pointwise

namespace MathLibrary.GeometricMeasureTheory

/-- Lebesgue nullity of the unnormalized coordinate sum is preserved under
the true normalization for the angle with that slope. -/
theorem four_corner_projection_volume_zero_of_weighted_sum {slope : ℝ}
    (hSum : (volume : Measure ℝ) (fourCornerCantorSet + slope • fourCornerCantorSet) = 0) :
    (volume : Measure ℝ) (planeScalarProjection (Real.arctan slope) '' fourCornerCantorDust) = 0 := by
  let factor := 1 / Real.sqrt (1 + slope ^ 2)
  have hfactor : 0 ≤ factor := by dsimp [factor]; positivity
  have hSub : planeScalarProjection (Real.arctan slope) '' fourCornerCantorDust ⊆
      factor • (fourCornerCantorSet + slope • fourCornerCantorSet) := by
    rintro _ ⟨w, hw, rfl⟩
    have hCoordinate : planeScalarProjection (Real.arctan slope) w =
        factor * (w 0 + slope * w 1) := by
      rw [planeScalarProjection_eq_coordinates, Real.cos_arctan, Real.sin_arctan]
      simp only [factor, div_eq_mul_inv]
      ring
    rw [hCoordinate]
    exact smul_mem_smul_set (add_mem_add hw.1 (smul_mem_smul_set hw.2))
  refine measure_mono_null hSub ?_
  rw [(volume : Measure ℝ).addHaar_smul_of_nonneg hfactor, hSum, mul_zero]

end MathLibrary.GeometricMeasureTheory
