import MathLibrary.GeometricMeasureTheory.SphericalNormalTube.SphereTubeDistance
import MathLibrary.GeometricMeasureTheory.SphericalNormalTube.SphereTubeVolume

/-! # Single-sphere tube volumes at arbitrary centers in exercise 37.5 -/

noncomputable section

open MeasureTheory Metric Set

namespace MathLibrary.GeometricMeasureTheory

local notation "𝔼₃" => EuclideanSpace ℝ (Fin 3)

/-- Translating the sphere does not change the true volume of its metric tube. -/
theorem sphere_normal_tube_measure_eq_center_zero {R ε : ℝ} (hR : 0 < R) (c : 𝔼₃) :
    volume {y : 𝔼₃ | infDist y (sphere c R) < ε} =
      volume {y : 𝔼₃ | infDist y (sphere (0 : 𝔼₃) R) < ε} := by
  rw [sphere_normal_tube_eq_shell hR c, sphere_normal_tube_eq_shell hR (0 : 𝔼₃)]
  have hPreimage :
      (fun x : 𝔼₃ => x + c) ⁻¹' (ball c (R + ε) \ closedBall c (R - ε)) =
        ball (0 : 𝔼₃) (R + ε) \ closedBall (0 : 𝔼₃) (R - ε) := by
    ext x
    simp only [mem_preimage, mem_diff, mem_ball, mem_closedBall, dist_eq_norm,
      add_sub_cancel_right, sub_zero]
  rw [← hPreimage, measure_preimage_add_right]

/-- A metric tube about a positive-radius sphere is measurable and of finite
Lebesgue volume. -/
theorem sphere_normal_tube_measurable_finite_at_center {R ε : ℝ} (hR : 0 < R) (c : 𝔼₃) :
    MeasurableSet {y : 𝔼₃ | infDist y (sphere c R) < ε} ∧
      volume {y : 𝔼₃ | infDist y (sphere c R) < ε} ≠ ⊤ := by
  rw [sphere_normal_tube_eq_shell hR c]
  exact ⟨measurableSet_ball.diff measurableSet_closedBall,
    measure_ne_top_of_subset diff_subset measure_ball_ne_top⟩

/-- For every center the tube has the same linear and cubic volume terms as
the tube at the origin. -/
theorem sphere_normal_tube_volume_real_eq_polynomial_at_center (c : 𝔼₃) {R ε : ℝ}
    (hε : 0 < ε) (hεR : ε < R) :
    volume.real {y : 𝔼₃ | infDist y (sphere c R) < ε} =
      8 * Real.pi * R ^ 2 * ε + (8 * Real.pi / 3) * ε ^ 3 := by
  rw [measureReal_def, sphere_normal_tube_measure_eq_center_zero (hε.trans hεR) c]
  exact sphere_normal_tube_volume_real_eq_polynomial hε hεR

end MathLibrary.GeometricMeasureTheory
