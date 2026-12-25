import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

namespace MathLibrary.Geometry

open scoped BigOperators

noncomputable section

variable {Vertex Edge Face : Type*} [Fintype Vertex] [Fintype Edge] [Fintype Face]

/-- The sum of angle weights on all corners incident to a given vertex. -/
def cornerAngle (vertex : Face × Fin 3 → Vertex) (angle : Face × Fin 3 → ℝ)
    (v : Vertex) : ℝ := by
  classical
  exact ∑ c ∈ Finset.univ.filter (fun c => vertex c = v), angle c

/-- The number of occurrences of `b` among the images of a finite map. -/
def incidenceCount {A B : Type*} [Fintype A] (f : A → B) (b : B) : ℕ := by
  classical
  exact (Finset.univ.filter (fun a => f a = b)).card

private theorem sum_incidenceCount {A B : Type*} [Fintype A] [Fintype B] (f : A → B) :
    (∑ b, incidenceCount f b) = Fintype.card A := by
  classical
  simpa [incidenceCount] using
    (Finset.sum_card_fiberwise_eq_card_filter (Finset.univ : Finset A) (Finset.univ : Finset B) f)

/-- Summing the angles by vertices gives the same total as summing them by faces. -/
theorem sum_cornerAngle_eq (vertex : Face × Fin 3 → Vertex) (angle : Face × Fin 3 → ℝ)
    (face_angle : ∀ f, (∑ j, angle (f, j)) = Real.pi) :
    (∑ v, cornerAngle vertex angle v) = (Fintype.card Face : ℝ) * Real.pi := by
  classical
  calc
    (∑ v, cornerAngle vertex angle v) = ∑ c, angle c := by
      simpa [cornerAngle] using
        (Finset.sum_fiberwise_eq_sum_filter (Finset.univ : Finset (Face × Fin 3))
          (Finset.univ : Finset Vertex) vertex angle)
    _ = ∑ f, ∑ j, angle (f, j) := Fintype.sum_prod_type angle
    _ = _ := by simp [face_angle, nsmul_eq_mul]

/-- Discrete Gauss–Bonnet for the finite incidence data of a closed triangle mesh.
Each triangle has three corners and three edge occurrences, and every edge occurs twice. -/
theorem closed_angle_defect_sum (vertex : Face × Fin 3 → Vertex)
    (edge : Face × Fin 3 → Edge) (angle : Face × Fin 3 → ℝ)
    (face_angle : ∀ f, (∑ j, angle (f, j)) = Real.pi)
    (two_faces : ∀ e, incidenceCount edge e = 2) :
    (∑ v, (2 * Real.pi - cornerAngle vertex angle v)) =
      2 * Real.pi * ((Fintype.card Vertex : ℝ) - Fintype.card Edge + Fintype.card Face) := by
  have edge_count : Fintype.card Edge * 2 = Fintype.card Face * 3 := by
    simpa [two_faces] using sum_incidenceCount edge
  have edge_count_real : (Fintype.card Edge : ℝ) * 2 = (Fintype.card Face : ℝ) * 3 := by
    exact_mod_cast edge_count
  rw [Finset.sum_sub_distrib, sum_cornerAngle_eq vertex angle face_angle]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  linear_combination Real.pi * edge_count_real

omit [Fintype Vertex] [Fintype Edge] in
/-- Counting the endpoints of the boundary edges in both ways identifies the two
boundary cardinalities when each boundary vertex has two incident endpoints. -/
theorem boundary_vertex_count_eq (vertices : Finset Vertex) (edges : Finset Edge)
    (endpoint : (↥edges × Fin 2) → ↥vertices)
    (two_per_vertex : ∀ v, incidenceCount endpoint v = 2) : vertices.card = edges.card := by
  classical
  have count := sum_incidenceCount endpoint
  simp [two_per_vertex] at count
  omega

/-- Boundary vertices contribute a half-turn rather than a full turn to total curvature. -/
def meshCurvature [DecidableEq Vertex] (boundary : Finset Vertex)
    (vertex : Face × Fin 3 → Vertex) (angle : Face × Fin 3 → ℝ) (v : Vertex) : ℝ :=
  (if v ∈ boundary then Real.pi else 2 * Real.pi) - cornerAngle vertex angle v

/-- The finite incidence formula for the total curvature of a triangle mesh with boundary.
The boundary endpoint count and the number of face occurrences per edge are explicit. -/
theorem boundary_angle_defect_sum [DecidableEq Vertex] [DecidableEq Edge]
    (boundaryVertices : Finset Vertex) (boundaryEdges : Finset Edge)
    (vertex : Face × Fin 3 → Vertex) (edge : Face × Fin 3 → Edge)
    (angle : Face × Fin 3 → ℝ)
    (face_angle : ∀ f, (∑ j, angle (f, j)) = Real.pi)
    (faces_at_edge : ∀ e, incidenceCount edge e = if e ∈ boundaryEdges then 1 else 2)
    (endpoint : ↥boundaryEdges × Fin 2 → ↥boundaryVertices)
    (two_per_boundary_vertex : ∀ v, incidenceCount endpoint v = 2) :
    (∑ v, meshCurvature boundaryVertices vertex angle v) =
      2 * Real.pi * ((Fintype.card Vertex : ℝ) - Fintype.card Edge + Fintype.card Face) := by
  have boundary_count := boundary_vertex_count_eq boundaryVertices boundaryEdges endpoint
    two_per_boundary_vertex
  have edge_count : (∑ e : Edge, (if e ∈ boundaryEdges then (1 : ℕ) else 2)) =
      Fintype.card Face * 3 := by
    simpa [faces_at_edge] using sum_incidenceCount edge
  have edge_balance : Fintype.card Face * 3 + boundaryEdges.card = Fintype.card Edge * 2 := by
    have adjusted : ∀ e : Edge, (if e ∈ boundaryEdges then (1 : ℕ) else 2) +
        (if e ∈ boundaryEdges then 1 else 0) = 2 := by
      intro e
      split <;> simp_all
    have count : (∑ e : Edge, ((if e ∈ boundaryEdges then (1 : ℕ) else 2) +
        (if e ∈ boundaryEdges then 1 else 0))) = ∑ _ : Edge, 2 :=
      Finset.sum_congr rfl (fun e _ => adjusted e)
    rw [Finset.sum_add_distrib, edge_count, ← Finset.sum_filter] at count
    simpa using count
  have edge_balance_real : (Fintype.card Face : ℝ) * 3 + boundaryEdges.card =
      (Fintype.card Edge : ℝ) * 2 := by
    exact_mod_cast edge_balance
  have boundary_count_real : (boundaryVertices.card : ℝ) = boundaryEdges.card := by
    exact_mod_cast boundary_count
  have angle_baseline : (∑ v : Vertex, (if v ∈ boundaryVertices then Real.pi else 2 * Real.pi)) =
      2 * Real.pi * Fintype.card Vertex - Real.pi * boundaryVertices.card := by
    calc
      _ = ∑ v : Vertex, (2 * Real.pi - if v ∈ boundaryVertices then Real.pi else 0) := by
        apply Finset.sum_congr rfl
        intro v _
        by_cases h : v ∈ boundaryVertices
        · simp only [if_pos h]
          ring
        · simp [h]
      _ = _ := by
        rw [Finset.sum_sub_distrib, ← Finset.sum_filter]
        simp [nsmul_eq_mul, mul_comm]
  unfold meshCurvature
  rw [Finset.sum_sub_distrib, angle_baseline, sum_cornerAngle_eq vertex angle face_angle]
  linear_combination -Real.pi * edge_balance_real - Real.pi * boundary_count_real

/-- Equilateral incidence count for a closed mesh. With two faces per edge,
the sum of the integer defects is six times the vertex-edge-face count. -/
theorem equilateral_degree_defect_sum (vertex : Face × Fin 3 → Vertex)
    (edge : Face × Fin 3 → Edge) (two_faces : ∀ e, incidenceCount edge e = 2) :
    (∑ v, ((6 : ℤ) - (incidenceCount vertex v : ℤ))) =
      6 * ((Fintype.card Vertex : ℤ) - Fintype.card Edge + Fintype.card Face) := by
  have edge_count : Fintype.card Edge * 2 = Fintype.card Face * 3 := by
    simpa [two_faces] using sum_incidenceCount edge
  have count_int : (Fintype.card Edge : ℤ) * 2 = (Fintype.card Face : ℤ) * 3 := by
    exact_mod_cast edge_count
  have vertex_count : (∑ v, (incidenceCount vertex v : ℤ)) = (Fintype.card Face : ℤ) * 3 := by
    exact_mod_cast (show (∑ v, incidenceCount vertex v) = Fintype.card Face * 3 by
      simpa using sum_incidenceCount vertex)
  rw [Finset.sum_sub_distrib, vertex_count]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  omega

omit [Fintype Vertex] in
/-- If all angle weights are those of equilateral triangles, a vertex of
incidence degree `d` has angle defect `(π / 3) * (6 - d)`. -/
theorem equilateral_corner_defect (vertex : Face × Fin 3 → Vertex) (v : Vertex) :
    2 * Real.pi - cornerAngle vertex (fun _ => Real.pi / 3) v =
      Real.pi / 3 * (6 - (incidenceCount vertex v : ℝ)) := by
  classical
  unfold cornerAngle incidenceCount
  simp only [Finset.sum_const, nsmul_eq_mul]
  ring

/-- A total integer defect of twelve determines the number of degree-five
vertices in terms of the negative defects at vertices of degree at least seven. -/
theorem degree_five_exact_balance (degree : Vertex → ℕ)
    (total : (∑ v, ((6 : ℤ) - (degree v : ℤ))) = 12)
    (minimum : ∀ v, 5 ≤ degree v) :
    ((Finset.univ.filter (fun v => degree v = 5)).card : ℤ) =
      12 + ∑ v ∈ Finset.univ.filter (fun v => 7 ≤ degree v), ((degree v : ℤ) - 6) := by
  classical
  have hpoint : ∀ v : Vertex, (if degree v = 5 then (1 : ℤ) else 0) =
      (6 - (degree v : ℤ)) + (if 7 ≤ degree v then (degree v : ℤ) - 6 else 0) := by
    intro v
    by_cases h5 : degree v = 5
    · simp [h5]
    · by_cases h7 : 7 ≤ degree v
      · simp only [if_neg h5, if_pos h7]
        ring
      · have hmin := minimum v
        have h6 : degree v = 6 := by omega
        simp [h6]
  calc
    _ = ∑ v : Vertex, (if degree v = 5 then (1 : ℤ) else 0) := by
      rw [← Finset.sum_filter]
      simp
    _ = ∑ v : Vertex, ((6 - (degree v : ℤ)) +
        (if 7 ≤ degree v then (degree v : ℤ) - 6 else 0)) :=
      Finset.sum_congr rfl (fun v _ => hpoint v)
    _ = _ := by rw [Finset.sum_add_distrib, total, ← Finset.sum_filter]

/-- A degree-eight vertex contributes two to the excess over twelve. -/
theorem fourteen_degree_five_vertices (degree : Vertex → ℕ)
    (total : (∑ v, ((6 : ℤ) - (degree v : ℤ))) = 12)
    (minimum : ∀ v, 5 ≤ degree v) (high : ∃ v, degree v = 8) :
    14 ≤ (Finset.univ.filter (fun v => degree v = 5)).card := by
  classical
  obtain ⟨p, hp⟩ := high
  let highVertices := Finset.univ.filter (fun v => 7 ≤ degree v)
  have hp_mem : p ∈ highVertices := by simp [highVertices, hp]
  have hsum : (degree p : ℤ) - 6 ≤ ∑ v ∈ highVertices, ((degree v : ℤ) - 6) := by
    apply Finset.single_le_sum (f := fun v : Vertex => (degree v : ℤ) - 6) _ hp_mem
    intro q hq
    have h7 := (Finset.mem_filter.mp hq).2
    change (0 : ℤ) ≤ (degree q : ℤ) - 6
    omega
  have hcard : (14 : ℤ) ≤ ((Finset.univ.filter (fun v => degree v = 5)).card : ℤ) := by
    rw [degree_five_exact_balance degree total minimum]
    change (14 : ℤ) ≤ 12 + ∑ v ∈ highVertices, ((degree v : ℤ) - 6)
    rw [hp] at hsum
    change (2 : ℤ) ≤ ∑ v ∈ highVertices, ((degree v : ℤ) - 6) at hsum
    omega
  exact_mod_cast hcard

/-- At Euler count two the incidence defects of the given mesh provide the
hypothesis of the degree-five bound. -/
theorem equilateral_degree_five_bound (vertex : Face × Fin 3 → Vertex)
    (edge : Face × Fin 3 → Edge) (two_faces : ∀ e, incidenceCount edge e = 2)
    (chi_two : (Fintype.card Vertex : ℤ) - Fintype.card Edge + Fintype.card Face = 2)
    (minimum : ∀ v, 5 ≤ incidenceCount vertex v) (high : ∃ v, incidenceCount vertex v = 8) :
    14 ≤ (Finset.univ.filter (fun v => incidenceCount vertex v = 5)).card := by
  apply fourteen_degree_five_vertices (incidenceCount vertex) _ minimum high
  rw [equilateral_degree_defect_sum vertex edge two_faces, chi_two]
  norm_num

end
end MathLibrary.Geometry
