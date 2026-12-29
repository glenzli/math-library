import MathLibrary.GeometricMeasureTheory.CroftonCauchyPerimeter.CroftonConvexSections
import MathLibrary.GeometricMeasureTheory.CroftonPlanarLength.CroftonPlanarLength
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

namespace MathLibrary.GeometricMeasureTheory

open MeasureTheory Set
open scoped ENNReal

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Length" => (normalizedHausdorffMeasure 1 : Measure Plane)

/-- The normalized Hausdorff perimeter equals the integral of the actual
support width over a half turn, in nonnegative integral form.

Math Workspace anchor: h-306e36609fb47b08
-/
theorem crofton_cauchy_perimeter_lintegral {K : Set Plane} (hK : IsCompact K) (hConv : Convex ℝ K)
    (hInt : (interior K).Nonempty) (hRect : countablyEuclideanRectifiable 1 (frontier K))
    (hLoc : ∀ C : Set Plane, IsCompact C → Length (frontier K ∩ C) < ∞) :
    Length (frontier K) = ∫⁻ θ in Ico 0 Real.pi, ENNReal.ofReal (crofton_width K θ) := by
  have hCrofton := (crofton_planar_length_formula isClosed_frontier.measurableSet hRect hLoc).2
  have hWidthMeas := (continuous_crofton_width hK (hInt.mono interior_subset)).measurable.ennreal_ofReal
  have hHalf : (1 / 2 : ℝ≥0∞) * 2 = 1 := by
    rw [one_div, ENNReal.inv_mul_cancel (by norm_num) (by simp)]
  calc
    _ = (1 / 2 : ℝ≥0∞) * ∫⁻ θ in Ico 0 Real.pi, ∫⁻ t, crofton_count (frontier K) (crofton_normal θ) t :=
      hCrofton
    _ = (1 / 2 : ℝ≥0∞) * ∫⁻ θ in Ico 0 Real.pi, 2 * ENNReal.ofReal (crofton_width K θ) := by
      congr 1
      exact setLIntegral_congr_fun measurableSet_Ico fun θ _ => crofton_boundary_count_lintegral hK hConv hInt θ
    _ = _ := by rw [lintegral_const_mul 2 hWidthMeas, ← mul_assoc, hHalf, one_mul]

/-- Cauchy's perimeter formula on the original compact convex planar body and
its actual frontier, with the ordinary real width integral.

Math Workspace anchor: h-306e36609fb47b08
-/
theorem crofton_cauchy_perimeter {K : Set Plane} (hK : IsCompact K) (hConv : Convex ℝ K)
    (hInt : (interior K).Nonempty) (hRect : countablyEuclideanRectifiable 1 (frontier K))
    (hLoc : ∀ C : Set Plane, IsCompact C → Length (frontier K ∩ C) < ∞) :
    (normalizedHausdorffMeasure 1 : Measure Plane).real (frontier K) = ∫ θ in (0 : ℝ)..Real.pi, crofton_width K θ := by
  have hN := hInt.mono interior_subset
  have hWidth := continuous_crofton_width hK hN
  have hNonneg : 0 ≤ᵐ[(volume : Measure ℝ).restrict (Ico 0 Real.pi)] crofton_width K :=
    Filter.Eventually.of_forall (crofton_width_nonneg hK hN)
  rw [intervalIntegral.integral_of_le Real.pi_pos.le, ← integral_Ico_eq_integral_Ioc,
    integral_eq_lintegral_of_nonneg_ae hNonneg hWidth.measurable.aestronglyMeasurable,
    measureReal_def, crofton_cauchy_perimeter_lintegral hK hConv hInt hRect hLoc]

end MathLibrary.GeometricMeasureTheory
