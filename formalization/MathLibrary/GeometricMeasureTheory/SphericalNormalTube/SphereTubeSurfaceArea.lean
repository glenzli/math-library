import MathLibrary.GeometricMeasureTheory.SquaredRadiusBallLaw.SquaredRadiusBallPushforward
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-! # The actual normalized surface area of a sphere in three dimensions -/

open MeasureTheory Metric
open scoped ENNReal

namespace MathLibrary.GeometricMeasureTheory

local notation "Space" => EuclideanSpace ℝ (Fin 3)

/-- The normalized Hausdorff area of the physical sphere, obtained from the
unit sphere, exact similarity scaling, and the three-dimensional ball volume. -/
theorem sphere_tube_surface_area {R : ℝ} (hR : 0 < R) :
    normalizedHausdorffMeasure 2 (sphere (0 : Space) R) = ENNReal.ofReal (4 * Real.pi * R ^ 2) := by
  have hUnit : normalizedHausdorffMeasure 2 (sphere (0 : Space) 1) = ENNReal.ofReal (4 * Real.pi) := by
    calc
      _ = (3 : ℝ≥0∞) * ENNReal.ofReal (Real.pi * 4 / 3) := by
        simpa only [EuclideanSpace.volume_ball_fin_three, ENNReal.ofReal_one, one_pow, one_mul,
          Nat.reduceAdd, Nat.cast_ofNat] using normalizedHausdorffMeasure_unitSphere_eq_volume 2
      _ = _ := by
        rw [← ENNReal.ofReal_ofNat 3, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3)]
        congr 1
        ring
  rw [normalizedHausdorffMeasure_sphere_scale 2 hR, hUnit,
    ← ENNReal.ofReal_pow hR.le, ← ENNReal.ofReal_mul (sq_nonneg R)]
  congr 1
  ring

/-- The same actual area as a finite real measure value. -/
theorem sphere_tube_surface_area_real {R : ℝ} (hR : 0 < R) :
    (normalizedHausdorffMeasure 2 : Measure Space).real (sphere 0 R) = 4 * Real.pi * R ^ 2 := by
  rw [Measure.real, sphere_tube_surface_area hR, ENNReal.toReal_ofReal (by positivity)]

end MathLibrary.GeometricMeasureTheory
