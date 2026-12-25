import MathLibrary.Geometry.MeshInteriorEdgeSplit
import Mathlib.Geometry.Euclidean.Triangle

namespace MathLibrary.Geometry

open scoped BigOperators EuclideanGeometry

variable {V P Face Vertex Edge : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MetricSpace P] [NormedAddTorsor V P]

/-- Each nondegenerate Euclidean face contributes exactly π to the corner sum. -/
theorem mesh_triangle_angle_sum (triangles : Face → Affine.Triangle ℝ P) (f : Face) :
    (∑ j : Fin 3, meshTriangleAngle (V := V) triangles (f, j)) = Real.pi := by
  let a := (triangles f).points 0
  let b := (triangles f).points 1
  let c := (triangles f).points 2
  have hab : b ≠ a := (triangles f).independent.injective.ne (by decide : (1 : Fin 3) ≠ 0)
  rw [Fin.sum_univ_three]
  change ∠ b a c + ∠ c b a + ∠ a c b = Real.pi
  have h := EuclideanGeometry.angle_add_angle_add_angle_eq_pi c hab
  rw [EuclideanGeometry.angle_comm a b c, EuclideanGeometry.angle_comm b c a,
    EuclideanGeometry.angle_comm c a b] at h
  linarith only [h]

/-- The boundary consists of edges that occur in only one face. -/
noncomputable def meshBoundaryEdges [Fintype Face] [Fintype Edge] (edge : Face × Fin 3 → Edge) :
    Finset Edge := Finset.univ.filter (fun e => incidenceCount edge e = 1)

def meshBoundaryVertices [DecidableEq Vertex] (edges : Finset Edge) (endpoints : Edge → Fin 2 → Vertex) :
    Finset Vertex := edges.biUnion (fun e => Finset.univ.image (endpoints e))

theorem mesh_closed_boundary_empty [Fintype Face] [Fintype Edge] [DecidableEq Vertex]
    (edge : Face × Fin 3 → Edge) (endpoints : Edge → Fin 2 → Vertex)
    (two_faces : ∀ e, incidenceCount edge e = 2) :
    meshBoundaryVertices (meshBoundaryEdges edge) endpoints = ∅ := by
  classical
  have no_edges : meshBoundaryEdges edge = ∅ := by
    ext e
    simp [meshBoundaryEdges, two_faces]
  simp [meshBoundaryVertices, no_edges]

/-- The closed-mesh defect sum for actual Euclidean triangle charts. -/
theorem closed_euclidean_mesh_defect_sum [Fintype Vertex] [Fintype Edge] [Fintype Face]
    (vertex : Face × Fin 3 → Vertex) (edge : Face × Fin 3 → Edge)
    (triangles : Face → Affine.Triangle ℝ P) (two_faces : ∀ e, incidenceCount edge e = 2) :
    (∑ v, (2 * Real.pi - cornerAngle vertex (meshTriangleAngle (V := V) triangles) v)) =
      2 * Real.pi * ((Fintype.card Vertex : ℝ) - Fintype.card Edge + Fintype.card Face) :=
  closed_angle_defect_sum vertex edge (meshTriangleAngle triangles)
    (mesh_triangle_angle_sum triangles) two_faces

/-- The mixed interior and boundary angle sum for actual Euclidean charts. -/
theorem boundary_euclidean_mesh_defect_sum [Fintype Vertex] [Fintype Edge] [Fintype Face]
    [DecidableEq Vertex] [DecidableEq Edge]
    (boundaryVertices : Finset Vertex) (boundaryEdges : Finset Edge)
    (vertex : Face × Fin 3 → Vertex) (edge : Face × Fin 3 → Edge)
    (triangles : Face → Affine.Triangle ℝ P)
    (faces_at_edge : ∀ e, incidenceCount edge e = if e ∈ boundaryEdges then 1 else 2)
    (endpoint : ↥boundaryEdges × Fin 2 → ↥boundaryVertices)
    (two_per_boundary_vertex : ∀ v, incidenceCount endpoint v = 2) :
    (∑ v, meshCurvature boundaryVertices vertex (meshTriangleAngle (V := V) triangles) v) =
      2 * Real.pi * ((Fintype.card Vertex : ℝ) - Fintype.card Edge + Fintype.card Face) :=
  boundary_angle_defect_sum boundaryVertices boundaryEdges vertex edge (meshTriangleAngle triangles)
    (mesh_triangle_angle_sum triangles) faces_at_edge endpoint two_per_boundary_vertex

section Removal

variable [Fintype Face] [DecidableEq Face]

abbrev FacesWithout (removed : Face) := ↥((Finset.univ : Finset Face).erase removed)

def cornersWithout {A : Type*} (removed : Face) (values : Face × Fin 3 → A)
    (c : FacesWithout removed × Fin 3) : A := values (c.1.val, c.2)

private theorem sum_without_face {A : Type*} [AddCommMonoid A]
    (removed : Face) (value : Face × Fin 3 → A) :
    (∑ c, cornersWithout removed value c) + (∑ j : Fin 3, value (removed, j)) = ∑ c, value c := by
  simp only [Fintype.sum_prod_type, cornersWithout]
  rw [Finset.sum_coe_sort ((Finset.univ : Finset Face).erase removed) (fun f => ∑ j : Fin 3, value (f, j))]
  exact Finset.sum_erase_add _ _ (Finset.mem_univ removed)

/-- The contribution lost at a vertex from the removed triangle. -/
noncomputable def removedFaceAngle [DecidableEq Vertex] (removed : Face) (vertex : Face × Fin 3 → Vertex)
    (triangles : Face → Affine.Triangle ℝ P) (v : Vertex) : ℝ :=
  ∑ j : Fin 3, if vertex (removed, j) = v then meshTriangleAngle (V := V) triangles (removed, j) else 0

theorem remove_face_angle_sum [DecidableEq Vertex] (removed : Face)
    (vertex : Face × Fin 3 → Vertex) (triangles : Face → Affine.Triangle ℝ P) (v : Vertex) :
    cornerAngle (cornersWithout removed vertex)
        (meshTriangleAngle (V := V) (fun f : FacesWithout removed => triangles f.val)) v =
      cornerAngle vertex (meshTriangleAngle (V := V) triangles) v -
        removedFaceAngle (V := V) removed vertex triangles v := by
  rw [cornerAngle_eq_sum_ite, cornerAngle_eq_sum_ite]
  apply eq_sub_of_add_eq
  exact sum_without_face removed (fun c => if vertex c = v then meshTriangleAngle (V := V) triangles c else 0)

def removedFaceVertices [DecidableEq Vertex] (removed : Face) (vertex : Face × Fin 3 → Vertex) :
    Finset Vertex := Finset.univ.image (fun j => vertex (removed, j))

def removedFaceEdges [DecidableEq Edge] (removed : Face) (edge : Face × Fin 3 → Edge) : Finset Edge :=
  Finset.univ.image (fun j => edge (removed, j))

private theorem incidence_count_indicator {A B : Type*} [Fintype A] [DecidableEq B]
    (f : A → B) (b : B) : incidenceCount f b = ∑ a, if f a = b then (1 : ℕ) else 0 := by
  unfold incidenceCount
  rw [← Finset.card_filter]
  congr 1
  apply Finset.filter_congr_decidable

/-- The deleted face's three edges lose one incidence; every other edge keeps both. -/
theorem remove_face_edge_counts [DecidableEq Edge] (removed : Face) (edge : Face × Fin 3 → Edge)
    (two_faces : ∀ e, incidenceCount edge e = 2)
    (distinct : Function.Injective (fun j => edge (removed, j))) (e : Edge) :
    incidenceCount (cornersWithout removed edge) e = if e ∈ removedFaceEdges removed edge then 1 else 2 := by
  have h := sum_without_face removed (fun c => if edge c = e then (1 : ℕ) else 0)
  change (∑ c, if cornersWithout removed edge c = e then 1 else 0) +
    (∑ j : Fin 3, if edge (removed, j) = e then 1 else 0) =
    ∑ c, if edge c = e then 1 else 0 at h
  rw [← incidence_count_indicator (cornersWithout removed edge) e, ← incidence_count_indicator edge e,
    two_faces] at h
  by_cases he : e ∈ removedFaceEdges removed edge
  · rw [if_pos he]
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp he
    have match_edge (i : Fin 3) : edge (removed, i) = e ↔ i = j := by rw [← hj, distinct.eq_iff]
    simp only [match_edge, Finset.sum_ite_eq', Finset.mem_univ, if_true] at h
    omega
  · rw [if_neg he]
    have absent (j : Fin 3) : edge (removed, j) ≠ e := fun hj =>
      he (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, hj⟩)
    simpa [absent] using h

theorem remove_face_boundary_edges [Fintype Edge] [DecidableEq Edge]
    (removed : Face) (edge : Face × Fin 3 → Edge) (two_faces : ∀ e, incidenceCount edge e = 2)
    (distinct : Function.Injective (fun j => edge (removed, j))) :
    meshBoundaryEdges (cornersWithout removed edge) = removedFaceEdges removed edge := by
  ext e
  simp only [meshBoundaryEdges, Finset.mem_filter, Finset.mem_univ, true_and,
    remove_face_edge_counts removed edge two_faces distinct]
  by_cases he : e ∈ removedFaceEdges removed edge <;> simp [he]

omit [Fintype Face] [DecidableEq Face] in
/-- The endpoints of the removed face's opposite sides are exactly its vertices. -/
theorem removed_boundary_edge_endpoints [DecidableEq Vertex] [DecidableEq Edge]
    (removed : Face) (vertex : Face × Fin 3 → Vertex) (edge : Face × Fin 3 → Edge)
    (endpoints : Edge → Fin 2 → Vertex)
    (distinct : Function.Injective (fun j => vertex (removed, j)))
    (opposite : ∀ j, Finset.univ.image (endpoints (edge (removed, j))) =
      (removedFaceVertices removed vertex).erase (vertex (removed, j))) :
    meshBoundaryVertices (removedFaceEdges removed edge) endpoints = removedFaceVertices removed vertex := by
  ext v
  constructor
  · intro hv
    obtain ⟨e, he, hin⟩ := Finset.mem_biUnion.mp hv
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp he
    rw [opposite j] at hin
    exact Finset.mem_of_mem_erase hin
  · intro hv
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hv
    refine Finset.mem_biUnion.mpr ⟨edge (removed, j + 1),
      Finset.mem_image.mpr ⟨j + 1, Finset.mem_univ _, rfl⟩, ?_⟩
    rw [opposite (j + 1)]
    refine Finset.mem_erase.mpr ⟨?_, hv⟩
    intro heq
    exact (by decide : ∀ i : Fin 3, i ≠ i + 1) j (distinct (hj.trans heq))

theorem remove_face_boundary_vertices [Fintype Edge] [DecidableEq Vertex] [DecidableEq Edge]
    (removed : Face) (vertex : Face × Fin 3 → Vertex) (edge : Face × Fin 3 → Edge)
    (endpoints : Edge → Fin 2 → Vertex) (two_faces : ∀ e, incidenceCount edge e = 2)
    (distinct_edges : Function.Injective (fun j => edge (removed, j)))
    (distinct_vertices : Function.Injective (fun j => vertex (removed, j)))
    (opposite : ∀ j, Finset.univ.image (endpoints (edge (removed, j))) =
      (removedFaceVertices removed vertex).erase (vertex (removed, j))) :
    meshBoundaryVertices (meshBoundaryEdges (cornersWithout removed edge)) endpoints =
      removedFaceVertices removed vertex := by
  rw [remove_face_boundary_edges removed edge two_faces distinct_edges]
  exact removed_boundary_edge_endpoints removed vertex edge endpoints distinct_vertices opposite

omit [Fintype Face] [DecidableEq Face] in
theorem removed_face_angle_at_corner [DecidableEq Vertex] (removed : Face)
    (vertex : Face × Fin 3 → Vertex) (triangles : Face → Affine.Triangle ℝ P)
    (distinct : Function.Injective (fun j => vertex (removed, j))) (j : Fin 3) :
    removedFaceAngle (V := V) removed vertex triangles (vertex (removed, j)) =
      meshTriangleAngle (V := V) triangles (removed, j) := by
  have same (i : Fin 3) : vertex (removed, i) = vertex (removed, j) ↔ i = j := distinct.eq_iff
  simp only [removedFaceAngle, same, Finset.sum_ite_eq', Finset.mem_univ, if_true]

omit [Fintype Face] [DecidableEq Face] in
theorem removed_face_angle_away [DecidableEq Vertex] (removed : Face)
    (vertex : Face × Fin 3 → Vertex) (triangles : Face → Affine.Triangle ℝ P)
    {v : Vertex} (hv : v ∉ removedFaceVertices removed vertex) :
    removedFaceAngle (V := V) removed vertex triangles v = 0 := by
  have absent (j : Fin 3) : vertex (removed, j) ≠ v := by
    intro h
    exact hv (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, h⟩)
  simp [removedFaceAngle, absent]

theorem remove_face_curvature_change [DecidableEq Vertex] (removed : Face)
    (vertex : Face × Fin 3 → Vertex) (triangles : Face → Affine.Triangle ℝ P) (v : Vertex) :
    meshCurvature (removedFaceVertices removed vertex) (cornersWithout removed vertex)
        (meshTriangleAngle (V := V) (fun f : FacesWithout removed => triangles f.val)) v -
      (2 * Real.pi - cornerAngle vertex (meshTriangleAngle (V := V) triangles) v) =
      removedFaceAngle (V := V) removed vertex triangles v -
        (if v ∈ removedFaceVertices removed vertex then Real.pi else 0) := by
  unfold meshCurvature
  rw [remove_face_angle_sum]
  by_cases hv : v ∈ removedFaceVertices removed vertex
  · simp only [if_pos hv]
    ring
  · simp only [if_neg hv]
    ring

/-- The total change is the removed π of incident angles minus a half-turn
at each of the three new boundary vertices. -/
theorem remove_face_total_curvature_change [Fintype Vertex] [DecidableEq Vertex] (removed : Face)
    (vertex : Face × Fin 3 → Vertex) (triangles : Face → Affine.Triangle ℝ P)
    (distinct : Function.Injective (fun j => vertex (removed, j))) :
    (∑ v, (meshCurvature (removedFaceVertices removed vertex) (cornersWithout removed vertex)
        (meshTriangleAngle (V := V) (fun f : FacesWithout removed => triangles f.val)) v -
      (2 * Real.pi - cornerAngle vertex (meshTriangleAngle (V := V) triangles) v))) = -2 * Real.pi := by
  have face_sum : (∑ v, removedFaceAngle (V := V) removed vertex triangles v) = Real.pi := by
    simp only [removedFaceAngle]
    rw [Finset.sum_comm]
    simpa only [Finset.sum_ite_eq, Finset.mem_univ, if_true] using
      mesh_triangle_angle_sum (V := V) triangles removed
  have boundary_count : (removedFaceVertices removed vertex).card = 3 := by
    rw [removedFaceVertices, Finset.card_image_of_injective _ distinct, Finset.card_univ, Fintype.card_fin]
  have boundary_filter : (Finset.univ.filter fun v => v ∈ removedFaceVertices removed vertex) =
      removedFaceVertices removed vertex := by ext v; simp
  simp_rw [remove_face_curvature_change]
  rw [Finset.sum_sub_distrib, face_sum, ← Finset.sum_filter, boundary_filter]
  simp only [Finset.sum_const, nsmul_eq_mul, boundary_count]
  push_cast
  ring

theorem remove_face_euler_change [Fintype Vertex] [Fintype Edge] (removed : Face) :
    (Fintype.card Vertex : ℤ) - Fintype.card Edge + Fintype.card (FacesWithout removed) =
      (Fintype.card Vertex : ℤ) - Fintype.card Edge + Fintype.card Face - 1 := by
  have count : ((Finset.univ : Finset Face).erase removed).card + 1 = Fintype.card Face :=
    Finset.card_erase_add_one (Finset.mem_univ removed)
  change (Fintype.card Vertex : ℤ) - Fintype.card Edge +
    Fintype.card (↥((Finset.univ : Finset Face).erase removed)) = _
  rw [Fintype.card_coe]
  omega

end Removal

end MathLibrary.Geometry
