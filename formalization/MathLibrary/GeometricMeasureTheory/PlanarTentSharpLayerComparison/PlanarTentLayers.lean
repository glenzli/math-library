import MathLibrary.GeometricMeasureTheory.PlanarTentSharpLayerComparison.PlanarRadialTent
import MathLibrary.GeometricMeasureTheory.NestedDisksVariation.NestedDisksVariation

/-! # Actual areas and ordinary perimeters of the radial tent's layers -/

open MeasureTheory Metric Set
open scoped ENNReal Interval

noncomputable section

namespace MathLibrary.GeometricMeasureTheory

private abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- The actual Lebesgue area of the positive-threshold superlevel disk, with zero at and
above the maximum height. -/
theorem planar_radial_tent_superlevel_real_area {R t : ℝ} (hR : 0 < R) (ht : 0 < t) :
    (volume : Measure Plane).real {x | t < planarRadialTent R x} =
      Real.pi * (max (R * (1 - t)) 0) ^ 2 := by
  rw [planar_radial_tent_superlevel hR ht, Measure.real, EuclideanSpace.volume_ball_fin_two,
    ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal', ENNReal.toReal_ofReal Real.pi_pos.le]
  exact mul_comm _ _

theorem sqrt_planar_radial_tent_superlevel_real_area {R t : ℝ} (hR : 0 < R) (ht : 0 < t) :
    Real.sqrt ((volume : Measure Plane).real {x | t < planarRadialTent R x}) =
      R * Real.sqrt Real.pi * max (1 - t) 0 := by
  rw [planar_radial_tent_superlevel_real_area hR ht, Real.sqrt_mul Real.pi_pos.le,
    Real.sqrt_sq (le_max_right _ _)]
  by_cases h : t ≤ 1
  · rw [max_eq_left (mul_nonneg hR.le (sub_nonneg.mpr h)), max_eq_left (sub_nonneg.mpr h)]
    ring
  · have ht' : 1 ≤ t := le_of_not_ge h
    rw [max_eq_right (mul_nonpos_of_nonneg_of_nonpos hR.le (sub_nonpos.mpr ht')),
      max_eq_right (sub_nonpos.mpr ht'), mul_zero, mul_zero]

/-- Every nonempty positive-threshold layer attains the planar isoperimetric equality
with the actual distributional perimeter. -/
theorem planar_radial_tent_nonempty_layer_isoperimetric_equality {R t : ℝ}
    (hR : 0 < R) (ht : 0 < t) (hNonempty : {x : Plane | t < planarRadialTent R x}.Nonempty) :
    (bvEuclideanPerimeter {x : Plane | t < planarRadialTent R x}).toReal =
      (2 * Real.sqrt Real.pi) * Real.sqrt ((volume : Measure Plane).real {x | t < planarRadialTent R x}) := by
  have htOne : t < 1 := by
    by_contra! h
    exact hNonempty.ne_empty (planar_radial_tent_superlevel_eq_empty_of_one_le hR h)
  have hr : 0 < R * (1 - t) := mul_pos hR (sub_pos.mpr htOne)
  have hPerim : bvEuclideanPerimeter (ball (0 : Plane) (R * (1 - t))) =
      ENNReal.ofReal (2 * Real.pi * (R * (1 - t))) :=
    bv_euclidean_perimeter_centered_disk hr
  rw [sqrt_planar_radial_tent_superlevel_real_area hR ht, planar_radial_tent_superlevel hR ht, hPerim,
    ENNReal.toReal_ofReal (by positivity), max_eq_left (sub_nonneg.mpr htOne.le)]
  have hPi := Real.sq_sqrt Real.pi_pos.le
  linear_combination -(2 * R * (1 - t)) * hPi

/-- The root-area integral of the real layers over the entire positive threshold axis. -/
theorem integral_planar_radial_tent_layer_root {R : ℝ} (hR : 0 < R) :
    (∫ t in Ioi (0 : ℝ), Real.sqrt ((volume : Measure Plane).real {x | t < planarRadialTent R x})) =
      R * Real.sqrt Real.pi / 2 := by
  let f (t : ℝ) := Real.sqrt ((volume : Measure Plane).real {x | t < planarRadialTent R x})
  let b (t : ℝ) := (R * Real.sqrt Real.pi) * (1 - t)
  have hCut : (∫ t in Ioi (0 : ℝ), f t) =
      ∫ t in Ioi (0 : ℝ), (Ioc (0 : ℝ) 1).indicator b t := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    change 0 < t at ht
    change Real.sqrt ((volume : Measure Plane).real {x | t < planarRadialTent R x}) =
      (Ioc (0 : ℝ) 1).indicator b t
    rw [sqrt_planar_radial_tent_superlevel_real_area hR ht]
    by_cases ht' : t ≤ 1
    · rw [indicator_of_mem (show t ∈ Ioc (0 : ℝ) 1 from ⟨ht, ht'⟩),
        max_eq_left (sub_nonneg.mpr ht')]
    · rw [indicator_of_notMem (fun h : t ∈ Ioc (0 : ℝ) 1 => ht' h.2),
        max_eq_right (sub_nonpos.mpr (le_of_not_ge ht')), mul_zero]
  change (∫ t in Ioi (0 : ℝ), f t) = _
  rw [hCut, integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
    inter_eq_left.mpr Ioc_subset_Ioi_self, ← intervalIntegral.integral_of_le zero_le_one]
  unfold b
  have hI : (∫ t in (0 : ℝ)..1, 1 - t) = 1 / 2 := by
    have h₀ : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume 0 1 := intervalIntegrable_const
    have h₁ : IntervalIntegrable (fun x : ℝ => x) volume 0 1 :=
      continuous_id.intervalIntegrable _ _
    rw [intervalIntegral.integral_sub h₀ h₁, integral_id]
    norm_num [intervalIntegral.integral_const, smul_eq_mul]
  rw [intervalIntegral.integral_const_mul, hI]
  ring

end MathLibrary.GeometricMeasureTheory
