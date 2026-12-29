import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Real

/-! # The actual three-dimensional shell in exercise 36.2 -/

noncomputable section

open MeasureTheory Metric Set

namespace MathLibrary.GeometricMeasureTheory

local notation "𝔼₃" => EuclideanSpace ℝ (Fin 3)

/-- The open outer ball minus the closed inner ball has real Lebesgue volume
given by the difference of the two actual ball volumes. -/
theorem sphere_normal_shell_volume_real_eq_ball_difference {R ε : ℝ} (hε : 0 < ε) :
    volume.real (ball (0 : 𝔼₃) (R + ε) \ closedBall (0 : 𝔼₃) (R - ε)) =
      volume.real (ball (0 : 𝔼₃) (R + ε)) - volume.real (closedBall (0 : 𝔼₃) (R - ε)) := by
  have hSubset : closedBall (0 : 𝔼₃) (R - ε) ⊆ ball (0 : 𝔼₃) (R + ε) :=
    closedBall_subset_ball (by linarith)
  have hFinite : volume (ball (0 : 𝔼₃) (R + ε)) ≠ ⊤ := by
    rw [EuclideanSpace.volume_ball_fin_three]
    finiteness
  exact measureReal_diff hSubset measurableSet_closedBall hFinite

/-- The spherical shell of thickness ε on both sides has the exact linear
and cubic coefficients of exercise 36.2. -/
theorem sphere_normal_shell_volume_real_eq_polynomial {R ε : ℝ}
    (hε : 0 < ε) (hεR : ε < R) :
    volume.real (ball (0 : 𝔼₃) (R + ε) \ closedBall (0 : 𝔼₃) (R - ε)) =
      8 * Real.pi * R ^ 2 * ε + (8 * Real.pi / 3) * ε ^ 3 := by
  have hOuter : 0 ≤ R + ε := by linarith
  have hInner : 0 ≤ R - ε := by linarith
  have hUnit : 0 ≤ Real.pi * 4 / 3 := by positivity
  rw [sphere_normal_shell_volume_real_eq_ball_difference hε]
  simp only [measureReal_def, EuclideanSpace.volume_ball_fin_three,
    EuclideanSpace.volume_closedBall_fin_three, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hOuter, ENNReal.toReal_ofReal hInner, ENNReal.toReal_ofReal hUnit]
  ring

end MathLibrary.GeometricMeasureTheory
