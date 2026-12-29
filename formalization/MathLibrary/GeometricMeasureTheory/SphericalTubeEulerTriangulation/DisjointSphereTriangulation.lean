import MathLibrary.GeometricMeasureTheory.SphericalTubeEulerTriangulation.DisjointSphereTopology
import MathLibrary.GeometricMeasureTheory.SphericalTubeEulerTriangulation.SphereTetrahedralRealization
import MathLibrary.GeometricMeasureTheory.SphericalTubeEulerTriangulation.TetrahedralBoundaryComplex
import MathLibrary.GeometricMeasureTheory.DisjointSphericalTubes.DisjointSphericalTubes

/-! # Genuine finite triangulations of the two sphere boundaries -/

open MeasureTheory Metric Set

noncomputable section

namespace MathLibrary.GeometricMeasureTheory

local notation "E" => EuclideanSpace ℝ (Fin 3)

/-- The geometric simplicial complex of the proper tetrahedral faces
realizes every round sphere of positive radius. -/
theorem tetrahedral_complex_homeomorph_sphere (b : AffineBasis (Fin 4) ℝ E)
    (c : E) {R : ℝ} (hR : 0 < R) :
    Nonempty ((tetrahedralBoundaryComplex b).space ≃ₜ sphere c R) := by
  have hfront : (tetrahedralBoundaryComplex b).space = frontier (convexHull ℝ (range b)) := by
    rw [tetrahedralBoundaryComplex_space_eq_union_facets, tetrahedron_frontier_eq_iUnion_facets]
    simp only [tetrahedronFacet_eq_erase_vertices, tetrahedralVertices]
  rw [hfront]
  exact tetrahedron_frontier_homeomorph_sphere b c hR

/-- Alternating counts of the tagged faces of the disjoint sum of two
realizations of the same tetrahedral boundary complex. -/
def disjointTetrahedralEulerCount (b : AffineBasis (Fin 4) ℝ E) : ℤ :=
  ((Fintype.card (tetrahedralBoundaryFaces b 0 ⊕ tetrahedralBoundaryFaces b 0)) : ℤ) -
    (Fintype.card (tetrahedralBoundaryFaces b 1 ⊕ tetrahedralBoundaryFaces b 1) : ℤ) +
    (Fintype.card (tetrahedralBoundaryFaces b 2 ⊕ tetrahedralBoundaryFaces b 2) : ℤ)

theorem disjointTetrahedralEulerCount_eq_four (b : AffineBasis (Fin 4) ℝ E) :
    disjointTetrahedralEulerCount b = 4 := by
  obtain ⟨h0, h1, h2⟩ := tetrahedralBoundary_face_counts b
  norm_num [disjointTetrahedralEulerCount, Fintype.card_sum, h0, h1, h2]

/-- Each sphere in the disjoint pair has a tetrahedral triangulation with
Euler count two. The sphere union realizes their disjoint sum, whose count
four occurs in the cubic coefficient of the actual distance-tube volume.

Math Workspace anchor: h-b408a3c2e37d31ea
-/
theorem disjoint_spherical_tubes_euler_triangulation (c₁ c₂ : E)
    {R₁ R₂ ε : ℝ} (hε : 0 < ε) (hεR₁ : ε < R₁) (hεR₂ : ε < R₂)
    (hd : Disjoint {y | infDist y (sphere c₁ R₁) < ε}
      {y | infDist y (sphere c₂ R₂) < ε}) :
    ∃ b : AffineBasis (Fin 4) ℝ E,
      let C := (tetrahedralBoundaryComplex b).space
      let U := sphere c₁ R₁ ∪ sphere c₂ R₂
      let A := (normalizedHausdorffMeasure 2 : Measure E).real U
      let V := (volume : Measure E).real {y | infDist y U < ε}
      Nonempty (C ≃ₜ sphere c₁ R₁) ∧ Nonempty (C ≃ₜ sphere c₂ R₂) ∧
      Nonempty ((C ⊕ C) ≃ₜ U) ∧
      tetrahedralBoundaryEulerCount b = 2 ∧ disjointTetrahedralEulerCount b = 4 ∧
      V = 2 * A * ε + (4 * Real.pi / 3) * (disjointTetrahedralEulerCount b : ℝ) * ε ^ 3 := by
  obtain ⟨b⟩ := AffineBasis.exists_affineBasis_of_finiteDimensional
    (ι := Fin 4) (k := ℝ) (P := E) (by simp)
  obtain ⟨h₁⟩ := tetrahedral_complex_homeomorph_sphere b c₁ (hε.trans hεR₁)
  obtain ⟨h₂⟩ := tetrahedral_complex_homeomorph_sphere b c₂ (hε.trans hεR₂)
  let e := (Homeomorph.sumCongr h₁ h₂).trans (disjointSphericalTubesHomeomorphSum c₁ c₂ R₁ R₂ ε hε hd)
  have hχ := disjointTetrahedralEulerCount_eq_four b
  obtain ⟨_, hA, hV, _⟩ := disjoint_spherical_tubes_component_formula c₁ c₂ hε hεR₁ hεR₂ hd
  refine ⟨b, ⟨h₁⟩, ⟨h₂⟩, ⟨e⟩, tetrahedralBoundary_euler_count b, hχ, ?_⟩
  dsimp at hA hV ⊢
  rw [hA, hV, hχ]
  push_cast
  ring

end MathLibrary.GeometricMeasureTheory
