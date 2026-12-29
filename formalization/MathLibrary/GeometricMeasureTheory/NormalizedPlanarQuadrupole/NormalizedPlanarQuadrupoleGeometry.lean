import MathLibrary.GeometricMeasureTheory.NormalizedPlanarQuadrupole.PlanarQuadrupoleHausdorffPerimeter
import MathLibrary.GeometricMeasureTheory.NormalizedPlanarQuadrupole.PlanarQuadrupoleSymmetricDifference
import MathLibrary.GeometricMeasureTheory.NormalizedPlanarQuadrupole.PlanarQuadrupoleAreaCentroid

/-! # Geometric estimates for the area-normalized planar quadrupole -/

open Asymptotics MeasureTheory Metric Set
open scoped Asymptotics symmDiff Topology

noncomputable section

namespace MathLibrary.GeometricMeasureTheory

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "domain" t => radial_graph_domain (normalizedPlanarQuadrupoleRadius t)

theorem hausdorff_real_planar_quadrupole_boundary_error {t : ℝ} (ht : |t| < 1 / 2) :
    abs ((Measure.hausdorffMeasure 1).real (frontier (domain t)) -
      (2 * Real.pi + (3 * Real.pi / 2) * t ^ 2)) ≤ 20 * Real.pi * |t| ^ 3 := by
  rw [hausdorff_real_planar_quadrupole_boundary_eq_angular_speed (ht.trans (by norm_num))]
  exact abs_planar_quadrupole_angular_speed_integral_sub_quadratic_le ht

theorem hausdorff_real_planar_quadrupole_boundary_sub_quadratic_isBigO :
    (fun t : ℝ => (Measure.hausdorffMeasure 1).real (frontier (domain t)) -
      (2 * Real.pi + (3 * Real.pi / 2) * t ^ 2)) =O[𝓝 0] (fun t : ℝ => |t| ^ 3) := by
  apply IsBigO.of_bound (20 * Real.pi)
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (by norm_num : 0 < (1 / 2 : ℝ))] with t ht
  have hSmall : |t| < 1 / 2 := by simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using ht
  simpa only [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (abs_nonneg t) _)] using
    hausdorff_real_planar_quadrupole_boundary_error hSmall

theorem normalized_planar_quadrupole_symmetric_difference_sub_linear_isBigO :
    (fun t : ℝ => (volume : Measure Plane).real ((domain t) ∆ ball 0 1) - 4 * |t|) =O[𝓝 0]
        (fun t : ℝ => t ^ 2) := by
  apply IsBigO.of_bound (2 * Real.pi)
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with t ht
  have hSmall : |t| < 1 := by simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using ht
  simpa only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg t)] using
    normalized_planar_quadrupole_symmetric_difference_error hSmall

end MathLibrary.GeometricMeasureTheory
