import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-! # The metric normal tube of a three-dimensional sphere -/

open Metric Set

namespace MathLibrary.GeometricMeasureTheory

local notation "E" => EuclideanSpace ℝ (Fin 3)

private theorem sphere_radial_nearest_point_at_zero {R : ℝ} (hR : 0 < R) (y : E) :
    ∃ z ∈ sphere (0 : E) R, dist y z = |‖y‖ - R| := by
  by_cases hy : y = 0
  · let e : E := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
    have he : ‖e‖ = 1 := by simp [e]
    have hNorm : ‖R • e‖ = R := by simp [norm_smul, he, Real.norm_eq_abs, abs_of_pos hR]
    refine ⟨R • e, by simpa only [mem_sphere, dist_zero_right] using hNorm, ?_⟩
    rw [hy, dist_zero_left, hNorm, norm_zero, zero_sub, abs_neg, abs_of_pos hR]
  · have hNormPos : 0 < ‖y‖ := norm_pos_iff.mpr hy
    let z := (R / ‖y‖) • y
    have hNorm : ‖z‖ = R := by
      change ‖(R / ‖y‖) • y‖ = R
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hR hNormPos),
        div_mul_cancel₀ _ hNormPos.ne']
    refine ⟨z, by simpa only [mem_sphere, dist_zero_right] using hNorm, ?_⟩
    calc
      dist y z = ‖(1 - R / ‖y‖) • y‖ := by
        rw [dist_eq_norm, sub_smul, one_smul]
      _ = |(1 - R / ‖y‖) * ‖y‖| := by
        rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (norm_nonneg _)]
      _ = |‖y‖ - R| := by
        congr 1
        rw [sub_mul, one_mul, div_mul_cancel₀ _ hNormPos.ne']

/-- Radial projection realizes the distance from a point to a positive-radius sphere. -/
theorem sphere_tube_infDist_eq_abs {R : ℝ} (hR : 0 < R) (c y : E) :
    infDist y (sphere c R) = |dist y c - R| := by
  obtain ⟨z, hz, hDist⟩ := sphere_radial_nearest_point_at_zero hR (y - c)
  have hMember : z + c ∈ sphere c R := by
    simpa only [mem_sphere, dist_eq_norm, add_sub_cancel_right, sub_zero] using hz
  have hNearest : dist y (z + c) = |dist y c - R| := by
    calc
      _ = dist (y - c + c) (z + c) := by rw [sub_add_cancel]
      _ = dist (y - c) z := dist_add_right _ _ _
      _ = _ := by simpa only [dist_eq_norm] using hDist
  refine le_antisymm ((infDist_le_dist_of_mem hMember).trans_eq hNearest) ?_
  refine (le_infDist ⟨z + c, hMember⟩).mpr fun x hx => ?_
  have hxR : dist x c = R := hx
  rw [← hxR, abs_le]
  have hFirst := dist_triangle y x c
  have hSecond := dist_triangle x y c
  rw [dist_comm x y] at hSecond
  exact ⟨by linarith, by linarith⟩

/-- The actual metric tube is the annular shell between the two concentric balls. -/
theorem sphere_normal_tube_eq_shell {R ε : ℝ} (hR : 0 < R) (c : E) :
    {y : E | infDist y (sphere c R) < ε} = ball c (R + ε) \ closedBall c (R - ε) := by
  ext y
  simp only [mem_setOf_eq, sphere_tube_infDist_eq_abs hR, abs_lt, mem_diff, mem_ball,
    mem_closedBall, not_le]
  constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]

end MathLibrary.GeometricMeasureTheory
