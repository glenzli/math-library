import MathLibrary.GeometricMeasureTheory.OverlappingSphereTubes.OverlappingSphereTubesGeometry
import MathLibrary.GeometricMeasureTheory.OverlappingSphereTubes.OverlappingSphereTubeSingleVolume

/-! # Exact volume of the union of two disjoint short spherical tubes -/

open MeasureTheory Metric Set

namespace MathLibrary.GeometricMeasureTheory

local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "Tube[" c "," R "," ε "]" => setOf (fun y : E => infDist y (sphere c R) < ε)

/-- The actual distance tube of the union of two spheres has the sum of
the two shell volumes when the individual tubes are disjoint.

Math Workspace anchor: h-1d6093b10dd048e0
-/
theorem disjoint_spherical_tubes_volume_real (c₁ c₂ : E) {R₁ R₂ ε : ℝ}
    (hε : 0 < ε) (hεR₁ : ε < R₁) (hεR₂ : ε < R₂)
    (hDisjoint : Disjoint Tube[c₁, R₁, ε] Tube[c₂, R₂, ε]) :
    (volume : Measure E).real {y | infDist y (sphere c₁ R₁ ∪ sphere c₂ R₂) < ε} =
      8 * Real.pi * (R₁ ^ 2 + R₂ ^ 2) * ε + (16 * Real.pi / 3) * ε ^ 3 := by
  have hR₁ := hε.trans hεR₁
  have hR₂ := hε.trans hεR₂
  have hFinite₁ := sphere_normal_tube_measurable_finite_at_center (ε := ε) hR₁ c₁
  have hFinite₂ := sphere_normal_tube_measurable_finite_at_center (ε := ε) hR₂ c₂
  rw [two_sphere_tube_of_union hR₁ hR₂,
    measureReal_union hDisjoint hFinite₂.1 hFinite₁.2 hFinite₂.2,
    sphere_normal_tube_volume_real_eq_polynomial_at_center c₁ hε hεR₁,
    sphere_normal_tube_volume_real_eq_polynomial_at_center c₂ hε hεR₂]
  ring

end MathLibrary.GeometricMeasureTheory
