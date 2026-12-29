import MathLibrary.GeometricMeasureTheory.SphericalNormalTube.SphereTubeDistance
import MathLibrary.GeometricMeasureTheory.SphericalNormalTube.SphereTubeBallVolume

/-! # The exact Lebesgue volume of the metric tube around a sphere -/

open MeasureTheory Metric Set

namespace MathLibrary.GeometricMeasureTheory

local notation "E" => EuclideanSpace ℝ (Fin 3)

/-- The metric tube around a sphere of radius R is the difference of the two concentric balls. -/
theorem sphere_normal_tube_volume_real_eq_ball_difference {R ε : ℝ}
    (hε : 0 < ε) (hεR : ε < R) :
    (volume : Measure E).real {y | infDist y (sphere (0 : E) R) < ε} =
      (volume : Measure E).real (ball 0 (R + ε)) -
        (volume : Measure E).real (ball 0 (R - ε)) := by
  rw [sphere_normal_tube_eq_shell (hε.trans hεR)]
  rw [sphere_normal_shell_volume_real_eq_ball_difference (R := R) hε]
  simp only [measureReal_def, EuclideanSpace.volume_ball_fin_three, EuclideanSpace.volume_closedBall_fin_three]

/-- The linear and cubic coefficients are read from the actual volume of the metric tube.

Math Workspace anchor: h-960de5aefc1a4711
-/
theorem sphere_normal_tube_volume_real_eq_polynomial {R ε : ℝ}
    (hε : 0 < ε) (hεR : ε < R) :
    (volume : Measure E).real {y | infDist y (sphere (0 : E) R) < ε} =
      8 * Real.pi * R ^ 2 * ε + (8 * Real.pi / 3) * ε ^ 3 := by
  rw [sphere_normal_tube_eq_shell (hε.trans hεR)]
  exact sphere_normal_shell_volume_real_eq_polynomial hε hεR

end MathLibrary.GeometricMeasureTheory
