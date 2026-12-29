import MathLibrary.GeometricMeasureTheory.CroftonConcentricCircles.CroftonConcentricCounts
import MathLibrary.GeometricMeasureTheory.ThreeHalfCircle.ThreeHalfCircleArcLengths
import MathLibrary.GeometricMeasureTheory.RectifiableCurveDensityTangent.RectifiableIntervalCover
import MathLibrary.GeometricMeasureTheory.SquaredRadiusBallLaw.SquaredRadiusFibers
import Mathlib.Analysis.Normed.Module.Ball.Pointwise

namespace MathLibrary.GeometricMeasureTheory

open MathLibrary.Analysis MeasureTheory MeasureTheory.Measure Metric Set
open scoped ENNReal NNReal Pointwise

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- A full-turn parametrization of the physical circle with center `c` and radius `a`. -/
noncomputable def crofton_circle_parameter (c : Plane) (a t : ℝ) : Plane :=
  c + a • unit_circle_parametrization t

theorem crofton_circle_parameter_lipschitz (c : Plane) (a : ℝ) :
    LipschitzWith ‖a‖₊ (crofton_circle_parameter c a) := by
  have hUnit : LipschitzWith 1 unit_circle_parametrization :=
    lipschitzWith_of_nnnorm_deriv_le (fun t => (threeHalfCircle_hasDerivAt t).differentiableAt)
      (fun t => by exact_mod_cast (threeHalfCircle_speed t).le)
  have hAffine := (isometry_add_left c).lipschitz.comp ((lipschitzWith_smul a).comp hUnit)
  simpa only [crofton_circle_parameter, Function.comp_apply, mul_one, one_mul] using hAffine

private theorem crofton_translate_circle (c : Plane) (a : ℝ) :
    (fun x : Plane => c + x) '' sphere (0 : Plane) a = sphere c a := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    simpa only [mem_sphere, dist_zero_right, dist_eq_norm, sub_zero, add_sub_cancel_left] using hy
  · intro hx
    refine ⟨x - c, ?_, ?_⟩
    · simpa only [mem_sphere, dist_zero_right, dist_eq_norm, sub_zero] using hx
    · change c + (x - c) = x
      rw [add_comm c (x - c), sub_add_cancel]

theorem crofton_circle_parameter_image (c : Plane) {a : ℝ} (ha : 0 < a) :
    crofton_circle_parameter c a '' Icc 0 (2 * Real.pi) = sphere c a := by
  have hUnit : unit_circle_parametrization '' Icc 0 (2 * Real.pi) = sphere (0 : Plane) 1 := by
    rw [unit_circle_one_turn_image]
    ext x
    simp only [mem_setOf_eq, mem_sphere, dist_zero_right]
  have hScale : a • sphere (0 : Plane) 1 = sphere 0 a := by
    rw [smul_sphere' ha.ne', smul_zero, Real.norm_of_nonneg ha.le, mul_one]
  calc
    _ = (fun x : Plane => c + x) '' (a • (unit_circle_parametrization '' Icc 0 (2 * Real.pi))) := by
      change _ = (fun x : Plane => c + x) '' ((fun x : Plane => a • x) ''
        (unit_circle_parametrization '' Icc 0 (2 * Real.pi)))
      simp only [image_image]
      rfl
    _ = _ := by rw [hUnit, hScale, crofton_translate_circle]

theorem crofton_concentric_measurable (c : Plane) (R r : ℝ) :
    MeasurableSet (crofton_concentric_circles c R r) :=
  isClosed_sphere.measurableSet.union isClosed_sphere.measurableSet

/-- Two globally Lipschitz closed-interval curves cover the whole pair of circles. -/
theorem crofton_concentric_rectifiable (c : Plane) {r R : ℝ} (hr : 0 < r) (hR : r < R) :
    countablyEuclideanRectifiable 1 (crofton_concentric_circles c R r) := by
  apply (countableIntervalCurveCover_iff_rectifiable _).mp
  let a (i : ℕ) : ℝ := if i = 0 then R else r
  refine ⟨fun i => crofton_circle_parameter c (a i), fun i => ‖a i‖₊, fun _ => 0,
    fun _ => 2 * Real.pi, fun i => ⟨by positivity, crofton_circle_parameter_lipschitz c (a i)⟩, ?_⟩
  have hCover : crofton_concentric_circles c R r ⊆
      ⋃ i, crofton_circle_parameter c (a i) '' Icc 0 (2 * Real.pi) := by
    intro x hx
    rcases hx with hx | hx
    · refine mem_iUnion.mpr ⟨0, ?_⟩
      simpa only [a, if_pos rfl, crofton_circle_parameter_image c (hr.trans hR)] using hx
    · refine mem_iUnion.mpr ⟨1, ?_⟩
      simpa only [a, if_neg Nat.one_ne_zero, crofton_circle_parameter_image c hr] using hx
  rw [diff_eq_empty.mpr hCover, measure_empty]

/-- The normalized length of one physical circle, using the established
unit-circle length, translation invariance and the exact radius scaling. -/
theorem crofton_single_circle_length (c : Plane) {a : ℝ} (ha : 0 < a) :
    normalizedHausdorffMeasure 1 (sphere c a) = ENNReal.ofReal (2 * Real.pi * a) := by
  have hUnit : normalizedHausdorffMeasure 1 (sphere (0 : Plane) 1) = ENNReal.ofReal (2 * Real.pi) := by
    have h := threeHalfCircle_image_area
    rw [threeHalfCircle_image] at h
    simpa only [sphere, dist_zero_right] using h
  have hTranslate : normalizedHausdorffMeasure 1 (sphere c a) =
      normalizedHausdorffMeasure 1 (sphere (0 : Plane) a) := by
    rw [← crofton_translate_circle c a, normalizedHausdorffMeasure_one_eq_hausdorffMeasure]
    exact (isometry_add_left c).hausdorffMeasure_image (Or.inl zero_le_one) _
  rw [hTranslate, normalizedHausdorffMeasure_sphere_scale 1 ha, pow_one, hUnit,
    ← ENNReal.ofReal_mul ha.le, mul_comm a]

/-- The physical union has finite normalized one-dimensional Hausdorff measure
on every compact test set. -/
theorem crofton_concentric_locallyFinite (c : Plane) {r R : ℝ} (hr : 0 < r) (hR : r < R) :
    ∀ K : Set Plane, IsCompact K →
      normalizedHausdorffMeasure 1 (crofton_concentric_circles c R r ∩ K) < ∞ := by
  let μ : Measure Plane := normalizedHausdorffMeasure 1
  intro K _
  change μ (crofton_concentric_circles c R r ∩ K) < ∞
  refine (measure_mono inter_subset_left).trans_lt ?_
  refine (measure_union_le (μ := μ) _ _).trans_lt ?_
  change normalizedHausdorffMeasure 1 (sphere c R) + normalizedHausdorffMeasure 1 (sphere c r) < ∞
  rw [crofton_single_circle_length c (hr.trans hR), crofton_single_circle_length c hr]
  exact ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top, ENNReal.ofReal_lt_top⟩

end MathLibrary.GeometricMeasureTheory
