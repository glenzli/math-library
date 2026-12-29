import MathLibrary.GeometricMeasureTheory.PlanarTentSharpLayerComparison.PlanarRadialTent
import MathLibrary.GeometricMeasureTheory.NestedDisksVariation.NestedDisksVariation
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # Integration of the actual perimeters of the planar tent's layers -/

open MeasureTheory Metric Set
open scoped ENNReal Interval

noncomputable section

namespace MathLibrary.GeometricMeasureTheory

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
private abbrev tentLayer (R t : ℝ) : Set Plane := {x | t < planarRadialTent R x}

/-- The actual layer perimeter integrates to the stated radial expression,
using the proved disk variation and all positive thresholds. -/
theorem planar_radial_tent_integral_layer_perimeter {R : ℝ} (hR : 0 < R) :
    (∫ t in Ioi (0 : ℝ), (bvEuclideanPerimeter (tentLayer R t)).toReal) = Real.pi * R := by
  let h (t : ℝ) := (2 * Real.pi * R) * (1 - t)
  have hEq (t : ℝ) (ht : t ∈ Ioi (0 : ℝ)) :
      (bvEuclideanPerimeter (tentLayer R t)).toReal = (Ioo (0 : ℝ) 1).indicator h t := by
    unfold tentLayer
    by_cases hSmall : t < 1
    · rw [indicator_of_mem (show t ∈ Ioo (0 : ℝ) 1 from ⟨ht, hSmall⟩), planar_radial_tent_superlevel hR ht,
        bv_euclidean_perimeter_centered_disk (mul_pos hR (sub_pos.mpr hSmall)),
        ENNReal.toReal_ofReal (mul_nonneg (by positivity : 0 ≤ 2 * Real.pi)
          (mul_nonneg hR.le (sub_nonneg.mpr hSmall.le)))]
      dsimp [h]
      ring
    · rw [indicator_of_notMem (show t ∉ Ioo (0 : ℝ) 1 from fun h => hSmall h.2),
        planar_radial_tent_superlevel_eq_empty_of_one_le hR (le_of_not_gt hSmall)]
      simp [bvEuclideanPerimeter]
  rw [setIntegral_congr_fun measurableSet_Ioi hEq, setIntegral_indicator measurableSet_Ioo,
    inter_eq_right.mpr Ioo_subset_Ioi_self, setIntegral_congr_set Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one]
  dsimp [h]
  have hI : IntervalIntegrable (fun t : ℝ => t) volume 0 1 := continuous_id.intervalIntegrable 0 1
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub intervalIntegrable_const hI,
    intervalIntegral.integral_const, integral_id]
  norm_num [smul_eq_mul]
  ring

end MathLibrary.GeometricMeasureTheory
