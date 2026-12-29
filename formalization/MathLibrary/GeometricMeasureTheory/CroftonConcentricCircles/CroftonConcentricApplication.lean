import MathLibrary.GeometricMeasureTheory.CroftonConcentricCircles.CroftonCircleRectifiability
import MathLibrary.GeometricMeasureTheory.CroftonConcentricCircles.CroftonConcentricIntegrals
import MathLibrary.GeometricMeasureTheory.CroftonPlanarLength.CroftonPlanarLength

namespace MathLibrary.GeometricMeasureTheory

open MeasureTheory Metric Set
open scoped ENNReal

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- The planar Crofton formula applied to the actual union of the concentric circles.

Math Workspace anchor: h-93ffde1ad0c4d24c
-/
theorem crofton_concentric_length_via_crofton (c : Plane) {r R : ℝ} (hr : 0 < r) (hR : r < R) :
    normalizedHausdorffMeasure 1 (crofton_concentric_circles c R r) =
      ENNReal.ofReal (2 * Real.pi * (R + r)) := by
  rw [(crofton_planar_length_formula (crofton_concentric_measurable c R r)
    (crofton_concentric_rectifiable c hr hR) (crofton_concentric_locallyFinite c hr hR)).2,
    crofton_concentric_iterated_integral c hr hR]
  have hSplit : ENNReal.ofReal (4 * Real.pi * (R + r)) =
      2 * ENNReal.ofReal (2 * Real.pi * (R + r)) := by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
      ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1
    ring
  rw [hSplit, ← mul_assoc, one_div, ENNReal.inv_mul_cancel (by norm_num) (by simp), one_mul]

/-- The integrated width equals the actual outer-circle length. Its missing
term is exactly the actual inner-circle length, which is `2 * π * r`.

Math Workspace anchor: h-6815b2e05a4b95ef
-/
theorem crofton_concentric_width_deficit (c : Plane) {r R : ℝ} (hr : 0 < r) (hR : r < R) :
    let W := ∫⁻ θ : ℝ in Ico 0 Real.pi,
      ENNReal.ofReal
        (sSup (crofton_projection (crofton_normal θ) '' crofton_concentric_circles c R r) -
          sInf (crofton_projection (crofton_normal θ) '' crofton_concentric_circles c R r))
    W = normalizedHausdorffMeasure 1 (sphere c R) ∧
      W + normalizedHausdorffMeasure 1 (sphere c r) =
        normalizedHausdorffMeasure 1 (crofton_concentric_circles c R r) ∧
      normalizedHausdorffMeasure 1 (sphere c r) = ENNReal.ofReal (2 * Real.pi * r) := by
  dsimp only
  rw [crofton_concentric_width_integral c hr hR, crofton_concentric_length_via_crofton c hr hR,
    crofton_single_circle_length c hr, crofton_single_circle_length c (hr.trans hR)]
  have hOuter := hr.trans hR
  refine ⟨rfl, ?_, rfl⟩
  rw [← ENNReal.ofReal_add (by positivity : (0 : ℝ) ≤ 2 * Real.pi * R)
    (by positivity : (0 : ℝ) ≤ 2 * Real.pi * r)]
  congr 1
  ring

end MathLibrary.GeometricMeasureTheory
