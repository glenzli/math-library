import MathLibrary.GeometricMeasureTheory.CroftonConcentricCircles.CroftonConcentricCounts
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

namespace MathLibrary.GeometricMeasureTheory

open Filter MeasureTheory MeasureTheory.Measure Metric Set
open scoped ENNReal

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

private theorem measurable_crofton_circle_count {u : Plane} (hu : ‖u‖ = 1) (c : Plane) {a : ℝ}
    (ha : 0 ≤ a) : Measurable (fun t => crofton_count (sphere c a) u t) := by
  have hContinuous : Continuous (fun t : ℝ => |t - crofton_projection u c|) :=
    (continuous_id.sub continuous_const).abs
  have hInside : MeasurableSet {t : ℝ | |t - crofton_projection u c| < a} :=
    (isOpen_lt hContinuous continuous_const).measurableSet
  have hTangent : MeasurableSet {t : ℝ | |t - crofton_projection u c| = a} :=
    (isClosed_eq hContinuous continuous_const).measurableSet
  simp_rw [crofton_circle_count hu c ha]
  exact Measurable.ite hInside measurable_const (Measurable.ite hTangent measurable_const measurable_const)

/-- Lebesgue integration retains the full crossing count, with the two
actual tangent offsets contributing zero to the integral. -/
theorem crofton_circle_offset_integral {u : Plane} (hu : ‖u‖ = 1) (c : Plane) {a : ℝ} (ha : 0 < a) :
    (∫⁻ t : ℝ, crofton_count (sphere c a) u t) = ENNReal.ofReal (4 * a) := by
  let s := crofton_projection u c
  let J := Ioo (s - a) (s + a)
  have hInterval (t : ℝ) : t ∈ J ↔ |t - s| < a := by
    change (s - a < t ∧ t < s + a) ↔ _
    rw [abs_lt]
    constructor <;> intro h <;> exact ⟨by linarith [h.1], by linarith [h.2]⟩
  have hAe : (fun t : ℝ => crofton_count (sphere c a) u t) =ᵐ[volume] J.indicator (fun _ => 2) := by
    filter_upwards [(volume : Measure ℝ).ae_ne (s - a), (volume : Measure ℝ).ae_ne (s + a)]
      with t hLeft hRight
    have hTangent : |t - s| ≠ a := by
      intro h
      rcases (abs_eq ha.le).1 h with h₁ | h₂
      · exact hRight (by linarith)
      · exact hLeft (by linarith)
    change crofton_count (sphere c a) u t = J.indicator (fun _ => 2) t
    rw [crofton_circle_count hu c ha.le]
    change (if |t - s| < a then 2 else if |t - s| = a then 1 else 0) = _
    by_cases h : |t - s| < a
    · rw [if_pos h, indicator_of_mem ((hInterval t).2 h)]
    · rw [if_neg h, if_neg hTangent, indicator_of_notMem (mt (hInterval t).1 h)]
  rw [lintegral_congr_ae hAe, lintegral_indicator_const measurableSet_Ioo, Real.volume_Ioo,
    show (s + a) - (s - a) = 2 * a by ring]
  calc
    _ = ENNReal.ofReal 2 * ENNReal.ofReal (2 * a) := by norm_num
    _ = ENNReal.ofReal (2 * (2 * a)) := (ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)).symm
    _ = _ := by congr 1; ring

/-- The inner Crofton integral counts both circles with their own offsets
and is independent of the angle and of the common center.

Math Workspace anchor: h-93ffde1ad0c4d24c
-/
theorem crofton_concentric_offset_integral (c : Plane) {r R : ℝ} (hr : 0 < r) (hR : r < R) (θ : ℝ) :
    (∫⁻ t : ℝ, crofton_count (crofton_concentric_circles c R r) (crofton_normal θ) t) =
      ENNReal.ofReal (4 * (R + r)) := by
  have hu : ‖crofton_normal θ‖ = 1 := norm_planeUnitDirection θ
  simp_rw [crofton_concentric_count_add c _ hR.ne]
  rw [lintegral_add_left (measurable_crofton_circle_count hu c (hr.trans hR).le),
    crofton_circle_offset_integral hu c (hr.trans hR), crofton_circle_offset_integral hu c hr,
    ← ENNReal.ofReal_add (mul_nonneg (by norm_num) (hr.trans hR).le) (mul_nonneg (by norm_num) hr.le)]
  congr 1
  ring

/-- The actual offset-and-angle integral over one half-open turn.

Math Workspace anchor: h-93ffde1ad0c4d24c
-/
theorem crofton_concentric_iterated_integral (c : Plane) {r R : ℝ} (hr : 0 < r) (hR : r < R) :
    (∫⁻ θ : ℝ in Ico 0 Real.pi,
        ∫⁻ t : ℝ, crofton_count (crofton_concentric_circles c R r) (crofton_normal θ) t) =
      ENNReal.ofReal (4 * Real.pi * (R + r)) := by
  have hR₀ := hr.trans hR
  simp_rw [crofton_concentric_offset_integral c hr hR]
  rw [lintegral_const, restrict_apply_univ, Real.volume_Ico, sub_zero,
    ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 4 * (R + r))]
  congr 1
  ring

/-- Integrating just the projection width gives the outer-circle contribution. -/
theorem crofton_concentric_width_integral (c : Plane) {r R : ℝ} (hr : 0 < r) (hR : r < R) :
    (∫⁻ θ : ℝ in Ico 0 Real.pi,
        ENNReal.ofReal
          (sSup (crofton_projection (crofton_normal θ) '' crofton_concentric_circles c R r) -
            sInf (crofton_projection (crofton_normal θ) '' crofton_concentric_circles c R r))) =
      ENNReal.ofReal (2 * Real.pi * R) := by
  have hR₀ := hr.trans hR
  have hWidth (θ : ℝ) : sSup (crofton_projection (crofton_normal θ) '' crofton_concentric_circles c R r) -
      sInf (crofton_projection (crofton_normal θ) '' crofton_concentric_circles c R r) = 2 * R :=
    crofton_concentric_width c hr hR θ
  simp_rw [hWidth]
  rw [lintegral_const, restrict_apply_univ, Real.volume_Ico, sub_zero,
    ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 2 * R)]
  congr 1
  ring

end MathLibrary.GeometricMeasureTheory
