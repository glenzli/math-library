import MathLibrary.GeometricMeasureTheory.SphericalNormalTube.SphereTubeSurfaceArea

/-! # The surface area of two disjoint spheres in three dimensions -/

open MeasureTheory Metric Set
open scoped ENNReal

namespace MathLibrary.GeometricMeasureTheory

local notation "Space" => EuclideanSpace ℝ (Fin 3)

/-- Translating the physical sphere preserves its normalized Hausdorff area. -/
theorem sphere_surface_area_at_center (c : Space) {R : ℝ} (hR : 0 < R) :
    normalizedHausdorffMeasure 2 (sphere c R) = ENNReal.ofReal (4 * Real.pi * R ^ 2) := by
  let shift : Space ≃ᵢ Space := IsometryEquiv.addRight c
  have hImage : shift '' sphere 0 R = sphere c R := by
    rw [shift.image_sphere, show shift 0 = c by simp [shift]]
  rw [← hImage]
  calc
    _ = normalizedHausdorffMeasure 2 (sphere (0 : Space) R) := by
      simp only [normalizedHausdorffMeasure, Measure.smul_apply, shift.hausdorffMeasure_image]
    _ = _ := sphere_tube_surface_area hR

/-- The area at any center is a finite real measure value. -/
theorem sphere_surface_area_at_center_real (c : Space) {R : ℝ} (hR : 0 < R) :
    (normalizedHausdorffMeasure 2 : Measure Space).real (sphere c R) = 4 * Real.pi * R ^ 2 := by
  rw [Measure.real, sphere_surface_area_at_center c hR, ENNReal.toReal_ofReal (by positivity)]

/-- Disjoint physical spheres have additive normalized Hausdorff area. -/
theorem disjoint_spheres_surface_area_real (c₁ c₂ : Space) {R₁ R₂ : ℝ}
    (hR₁ : 0 < R₁) (hR₂ : 0 < R₂) (hDisj : Disjoint (sphere c₁ R₁) (sphere c₂ R₂)) :
    (normalizedHausdorffMeasure 2 : Measure Space).real (sphere c₁ R₁ ∪ sphere c₂ R₂) =
      4 * Real.pi * (R₁ ^ 2 + R₂ ^ 2) := by
  have h₁ : normalizedHausdorffMeasure 2 (sphere c₁ R₁) ≠ ∞ := by
    rw [sphere_surface_area_at_center c₁ hR₁]
    exact ENNReal.ofReal_ne_top
  have h₂ : normalizedHausdorffMeasure 2 (sphere c₂ R₂) ≠ ∞ := by
    rw [sphere_surface_area_at_center c₂ hR₂]
    exact ENNReal.ofReal_ne_top
  rw [measureReal_union hDisj isClosed_sphere.measurableSet h₁ h₂,
    sphere_surface_area_at_center_real c₁ hR₁, sphere_surface_area_at_center_real c₂ hR₂]
  ring

end MathLibrary.GeometricMeasureTheory
