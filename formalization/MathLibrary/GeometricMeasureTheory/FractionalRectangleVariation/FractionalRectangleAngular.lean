import MathLibrary.GeometricMeasureTheory.FractionalRectangleVariation.FractionalCircleAngular
import MathLibrary.GeometricMeasureTheory.FractionalRectangleVariation.FractionalRectangleVariation

/-! # Direction-integrated variation of a planar open rectangle -/

open MeasureTheory Metric Set

namespace MathLibrary.GeometricMeasureTheory

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Circle" => sphere (0 : Plane) 1

/-- The directional test variation of the actual open rectangle integrates
over the normalized sphere to eight times the sum of the side lengths.

Math Workspace anchor: h-4a7a7c344ceaa8b8
-/
theorem integral_open_rectangle_directional_variation {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (∫ θ : Circle, (planarDirectionalTestVariation (rounded_open_rectangle a b) θ.val).toReal
      ∂radialSphereArea 1) = 8 * (a + b) := by
  have hValue (θ : Circle) :
      (planarDirectionalTestVariation (rounded_open_rectangle a b) θ.val).toReal =
        2 * b * |θ.val 0| + 2 * a * |θ.val 1| := by
    rw [open_rectangle_directional_test_variation ha hb, ENNReal.toReal_ofReal (by positivity)]
  simp_rw [hValue]
  exact integral_radial_circle_rectangle_directional_expression a b

/-- With `κ₂` given by the actual angular absolute-coordinate integral, the
direction-integrated variation is `κ₂` times the actual perimeter.

Math Workspace anchor: h-32b2e1e0955ee88c
-/
theorem integral_open_rectangle_directional_variation_eq_perimeter {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (∫ θ : Circle, (planarDirectionalTestVariation (rounded_open_rectangle a b) θ.val).toReal
      ∂radialSphereArea 1) =
      (∫ θ : Circle, |θ.val 0| ∂radialSphereArea 1) *
        (planarTestPerimeter (rounded_open_rectangle a b)).toReal := by
  rw [integral_open_rectangle_directional_variation ha hb, integral_radial_circle_abs_coord,
    open_rectangle_test_perimeter ha hb, ENNReal.toReal_ofReal (by positivity)]
  ring

end MathLibrary.GeometricMeasureTheory
