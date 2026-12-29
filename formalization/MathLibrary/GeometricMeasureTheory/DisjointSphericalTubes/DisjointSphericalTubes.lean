import MathLibrary.GeometricMeasureTheory.DisjointSphericalTubes.DisjointSphericalTubesVolume
import MathLibrary.GeometricMeasureTheory.DisjointSphericalTubes.DisjointSpheresArea
import MathLibrary.GeometricMeasureTheory.DisjointSphericalTubes.DisjointSpheresComponents

/-! # Tube coefficients for two disjoint spherical components -/

open MeasureTheory Metric Set

namespace MathLibrary.GeometricMeasureTheory

local notation "E" => EuclideanSpace ℝ (Fin 3)

/-- When the two real distance tubes are disjoint, their volume is the
sum of the two real shell volumes. The cubic coefficient counts the
actual connected components of the union of spheres.

Math Workspace anchor: h-fbbd8e70295260c0
-/
theorem disjoint_spherical_tubes_component_formula (c₁ c₂ : E)
    {R₁ R₂ ε : ℝ} (hε : 0 < ε) (hεR₁ : ε < R₁) (hεR₂ : ε < R₂)
    (hDisjoint : Disjoint {y | infDist y (sphere c₁ R₁) < ε}
      {y | infDist y (sphere c₂ R₂) < ε}) :
    let M := sphere c₁ R₁ ∪ sphere c₂ R₂
    let n := (connectedComponentIn M '' M).ncard
    let A := (normalizedHausdorffMeasure 2 : Measure E).real M
    let V := (volume : Measure E).real {y | infDist y M < ε}
    n = 2 ∧ A = 4 * Real.pi * (R₁ ^ 2 + R₂ ^ 2) ∧
      V = 8 * Real.pi * (R₁ ^ 2 + R₂ ^ 2) * ε + (16 * Real.pi / 3) * ε ^ 3 ∧
      V = 2 * A * ε + (8 * Real.pi / 3) * (n : ℝ) * ε ^ 3 := by
  have hSubset (c : E) (R : ℝ) :
      sphere c R ⊆ {y | infDist y (sphere c R) < ε} := by
    intro y hy
    change infDist y (sphere c R) < ε
    rwa [infDist_zero_of_mem hy]
  have hSphereDisjoint := hDisjoint.mono (hSubset c₁ R₁) (hSubset c₂ R₂)
  have hR₁ := hε.trans hεR₁
  have hR₂ := hε.trans hεR₂
  have hn := disjoint_sphere_union_components_ncard hR₁ hR₂ hSphereDisjoint
  have ha := disjoint_spheres_surface_area_real c₁ c₂ hR₁ hR₂ hSphereDisjoint
  have hv := disjoint_spherical_tubes_volume_real c₁ c₂ hε hεR₁ hεR₂ hDisjoint
  refine ⟨hn, ha, hv, ?_⟩
  change (volume : Measure E).real {y | infDist y (sphere c₁ R₁ ∪ sphere c₂ R₂) < ε} = _
  rw [hv, ha, hn]
  ring

end MathLibrary.GeometricMeasureTheory
