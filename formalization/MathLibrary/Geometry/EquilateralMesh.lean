import MathLibrary.Geometry.DiscreteGaussBonnet
import Mathlib.Geometry.Euclidean.Simplex

namespace MathLibrary.Geometry

open scoped BigOperators EuclideanGeometry

noncomputable section

variable {Vertex Edge Face : Type*} {V P : Type*}
variable [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P]

/-- Compute the corner angle in the local Euclidean realization of its face. -/
def meshTriangleAngle (triangles : Face → Affine.Simplex ℝ P 2) (c : Face × Fin 3) : ℝ :=
  ∠ ((triangles c.1).points (c.2 + 1)) ((triangles c.1).points c.2)
    ((triangles c.1).points (c.2 + 2))

/-- An incident face is counted only once in the vertex degree. -/
def incidentFaceDegree [Fintype Face] (vertex : Face × Fin 3 → Vertex) (v : Vertex) : ℕ := by
  classical
  exact (Finset.univ.filter (fun f : Face => ∃ j : Fin 3, vertex (f, j) = v)).card

theorem corner_count_eq_incident_faces [Fintype Face] (vertex : Face × Fin 3 → Vertex)
    (distinct_corners : ∀ f, Function.Injective (fun j => vertex (f, j))) (v : Vertex) :
    incidenceCount vertex v = incidentFaceDegree vertex v := by
  classical
  unfold incidenceCount incidentFaceDegree
  refine Finset.card_bij (fun c _ => c.1) ?_ ?_ ?_
  · intro c hc
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, c.2, (Finset.mem_filter.mp hc).2⟩
  · rintro ⟨f, j⟩ hj ⟨g, k⟩ hk hfg
    change f = g at hfg
    subst g
    have h := ((Finset.mem_filter.mp hj).2).trans ((Finset.mem_filter.mp hk).2).symm
    exact Prod.ext rfl (distinct_corners f h)
  · intro f hf
    obtain ⟨j, hj⟩ := (Finset.mem_filter.mp hf).2
    exact ⟨(f, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩, rfl⟩

private theorem mesh_equilateral_angle (triangles : Face → Affine.Simplex ℝ P 2)
    (equilateral : ∀ f, (triangles f).Equilateral) (c : Face × Fin 3) :
    meshTriangleAngle triangles c = Real.pi / 3 := by
  have h₁₂ : c.2 + 1 ≠ c.2 := (by decide : ∀ i : Fin 3, i + 1 ≠ i) c.2
  have h₁₃ : c.2 + 1 ≠ c.2 + 2 := (by decide : ∀ i : Fin 3, i + 1 ≠ i + 2) c.2
  have h₂₃ : c.2 ≠ c.2 + 2 := (by decide : ∀ i : Fin 3, i ≠ i + 2) c.2
  exact (equilateral c.1).angle_eq_pi_div_three h₁₂ h₁₃ h₂₃

/-- The defect obtained from the actual Euclidean angles at the incident faces. -/
theorem equilateral_mesh_corner_defect [Fintype Face] (vertex : Face × Fin 3 → Vertex)
    (distinct_corners : ∀ f, Function.Injective (fun j => vertex (f, j)))
    (triangles : Face → Affine.Simplex ℝ P 2) (equilateral : ∀ f, (triangles f).Equilateral)
    (v : Vertex) :
    2 * Real.pi - cornerAngle vertex (meshTriangleAngle triangles) v =
      Real.pi / 3 * (6 - (incidentFaceDegree vertex v : ℝ)) := by
  have hangles : meshTriangleAngle triangles = fun _ => Real.pi / 3 :=
    funext (mesh_equilateral_angle triangles equilateral)
  rw [hangles, equilateral_corner_defect, corner_count_eq_incident_faces vertex distinct_corners]

/-- Closed incidence gives the Euler count of the integer defects using distinct faces. -/
theorem equilateral_incident_face_defect_sum [Fintype Vertex] [Fintype Edge] [Fintype Face]
    (vertex : Face × Fin 3 → Vertex) (edge : Face × Fin 3 → Edge)
    (distinct_corners : ∀ f, Function.Injective (fun j => vertex (f, j)))
    (two_faces : ∀ e, incidenceCount edge e = 2) :
    (∑ v, ((6 : ℤ) - (incidentFaceDegree vertex v : ℤ))) =
      6 * ((Fintype.card Vertex : ℤ) - Fintype.card Edge + Fintype.card Face) := by
  simpa only [corner_count_eq_incident_faces vertex distinct_corners] using
    equilateral_degree_defect_sum vertex edge two_faces

/-- In the closed Euler-count-two case at least fourteen vertices have exactly
five incident faces whenever the degree hypotheses hold. -/
theorem equilateral_incident_face_five_bound [Fintype Vertex] [Fintype Edge] [Fintype Face]
    (vertex : Face × Fin 3 → Vertex) (edge : Face × Fin 3 → Edge)
    (distinct_corners : ∀ f, Function.Injective (fun j => vertex (f, j)))
    (two_faces : ∀ e, incidenceCount edge e = 2)
    (chi_two : (Fintype.card Vertex : ℤ) - Fintype.card Edge + Fintype.card Face = 2)
    (minimum : ∀ v, 5 ≤ incidentFaceDegree vertex v)
    (high : ∃ v, incidentFaceDegree vertex v = 8) :
    14 ≤ (Finset.univ.filter (fun v => incidentFaceDegree vertex v = 5)).card := by
  classical
  have h := equilateral_incident_face_defect_sum vertex edge distinct_corners two_faces
  rw [chi_two] at h
  exact fourteen_degree_five_vertices (incidentFaceDegree vertex) (by norm_num at h ⊢; exact h)
    minimum high

end
end MathLibrary.Geometry
