import MathLibrary.Geometry.EquilateralMesh
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Affine.AddTorsor
import Mathlib.Tactic

namespace MathLibrary.Geometry

open scoped BigOperators

noncomputable section

private def unitFaceScale : ℝ := Real.sqrt 2 / 2

private theorem unit_face_scale_ne_zero : unitFaceScale ≠ 0 := by
  unfold unitFaceScale
  positivity

private def unitSimplexPoint {n : ℕ} (i : Fin (n + 1)) : EuclideanSpace ℝ (Fin (n + 1)) :=
  unitFaceScale • EuclideanSpace.basisFun (Fin (n + 1)) ℝ i

private def unitSimplex (n : ℕ) : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin (n + 1))) n :=
  ⟨unitSimplexPoint, ((EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis.linearIndependent.units_smul
    (fun _ => Units.mk0 unitFaceScale unit_face_scale_ne_zero)).affineIndependent⟩

/-- Three affinely independent local Euclidean coordinates for a unit equilateral face. -/
def unitEquilateralFace : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 3)) :=
  unitSimplex 2

private theorem unit_face_squared_scale : unitFaceScale ^ 2 + unitFaceScale ^ 2 = 1 := by
  unfold unitFaceScale
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

private theorem unit_simplex_side_length {n : ℕ} {i j : Fin (n + 1)} (hij : i ≠ j) :
    dist ((unitSimplex n).points i) ((unitSimplex n).points j) = 1 := by
  let b := EuclideanSpace.basisFun (Fin (n + 1)) ℝ
  change dist (unitFaceScale • b i) (unitFaceScale • b j) = 1
  have hnorm : ‖b i - b j‖ ^ 2 = 1 ^ 2 + 1 ^ 2 := by
    calc
      _ = ‖b i‖ ^ 2 + ‖b j‖ ^ 2 := by
        simpa only [pow_two] using
          (norm_sub_sq_eq_norm_sq_add_norm_sq_iff_real_inner_eq_zero _ _).2 (b.inner_eq_zero hij)
      _ = _ := by rw [b.norm_eq_one i, b.norm_eq_one j]
  have hsq : dist (unitFaceScale • b i) (unitFaceScale • b j) ^ 2 = 1 := by
    rw [dist_eq_norm, ← smul_sub, norm_smul, mul_pow, hnorm, Real.norm_eq_abs, sq_abs]
    nlinarith [unit_face_squared_scale]
  nlinarith [dist_nonneg (x := unitFaceScale • b i) (y := unitFaceScale • b j)]

theorem unit_equilateral_face_side_length {i j : Fin 3} (hij : i ≠ j) :
    dist (unitEquilateralFace.points i) (unitEquilateralFace.points j) = 1 :=
  unit_simplex_side_length hij

theorem unit_face_equilateral : unitEquilateralFace.Equilateral :=
  ⟨1, fun _ _ h => unit_equilateral_face_side_length h⟩

/-- A unit face side has the unit interval as an isometric coordinate. -/
theorem unit_equilateral_face_side_isometry {i j : Fin 3} (hij : i ≠ j) :
    Isometry (AffineMap.lineMap (unitEquilateralFace.points i) (unitEquilateralFace.points j) :
      ℝ → EuclideanSpace ℝ (Fin 3)) := by
  apply Isometry.of_dist_eq
  intro s t
  rw [dist_lineMap_lineMap, unit_equilateral_face_side_length hij, mul_one]

/-- The vertices are two poles and the seven cyclic ring vertices. -/
abbrev BipyramidVertex := Fin 2 ⊕ Fin 7

/-- Edges are either ring edges or spokes from one of the two poles. -/
abbrev BipyramidEdge := Fin 7 ⊕ (Fin 2 × Fin 7)

/-- A face is indexed by its pole and its ring edge. -/
abbrev BipyramidFace := Fin 2 × Fin 7

def bipyramidVertex (corner : BipyramidFace × Fin 3) : BipyramidVertex :=
  ![Sum.inl corner.1.1, Sum.inr corner.1.2, Sum.inr (corner.1.2 + 1)] corner.2

def bipyramidEdge (side : BipyramidFace × Fin 3) : BipyramidEdge :=
  ![Sum.inl side.1.2, Sum.inr (side.1.1, side.1.2 + 1), Sum.inr side.1] side.2

private def finiteFiberCount {A B : Type*} [Fintype A] [DecidableEq B] (f : A → B) (b : B) : ℕ :=
  (Finset.univ.filter fun a => f a = b).card

private theorem incidence_count_computable {A B : Type*} [Fintype A] [DecidableEq B]
    (f : A → B) (b : B) : incidenceCount f b = finiteFiberCount f b := by
  unfold incidenceCount finiteFiberCount
  congr 1
  apply Finset.filter_congr_decidable

/-- An actual affine three-simplex with all six edges of length one. -/
def unitRegularTetrahedron : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 4)) 3 :=
  unitSimplex 3

theorem unit_regular_tetrahedron_side_length {i j : Fin 4} (hij : i ≠ j) :
    dist (unitRegularTetrahedron.points i) (unitRegularTetrahedron.points j) = 1 :=
  unit_simplex_side_length hij

def unitTetrahedronFace (f : Fin 4) : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 4)) :=
  unitRegularTetrahedron.faceOpposite f

def tetrahedronCorner (c : Fin 4 × Fin 3) : Fin 4 :=
  c.1.succAbove c.2

theorem unit_tetrahedron_face_point (f : Fin 4) (i : Fin 3) :
    (unitTetrahedronFace f).points i = unitRegularTetrahedron.points (tetrahedronCorner (f, i)) :=
  unitRegularTetrahedron.faceOpposite_point_eq_point_succAbove f i

theorem unit_tetrahedron_face_equilateral (f : Fin 4) : (unitTetrahedronFace f).Equilateral := by
  refine ⟨1, fun i j hij => ?_⟩
  rw [unit_tetrahedron_face_point, unit_tetrahedron_face_point]
  apply unit_regular_tetrahedron_side_length
  exact fun heq => hij (Fin.succAbove_right_injective heq)

theorem tetrahedron_face_degree (v : Fin 4) : incidenceCount tetrahedronCorner v = 3 := by
  rw [incidence_count_computable]
  exact (by decide : ∀ v : Fin 4, finiteFiberCount tetrahedronCorner v = 3) v

/-- The three faces at a vertex run around the other three vertices in cyclic order. -/
theorem tetrahedron_vertex_link (v : Fin 4) (i : Fin 3) :
    Finset.univ.image (fun j => tetrahedronCorner (v.succAbove (i + 2), j)) =
      {v, v.succAbove i, v.succAbove (i + 1)} := by
  exact (by decide : ∀ v : Fin 4, ∀ i : Fin 3,
    Finset.univ.image (fun j => tetrahedronCorner (v.succAbove (i + 2), j)) =
      {v, v.succAbove i, v.succAbove (i + 1)}) v i

def tetrahedronCurvature (v : Fin 4) : ℝ :=
  2 * Real.pi - cornerAngle tetrahedronCorner (meshTriangleAngle unitTetrahedronFace) v

theorem tetrahedron_curvature_vertex (v : Fin 4) : tetrahedronCurvature v = Real.pi := by
  have distinct_corners (f : Fin 4) : Function.Injective (fun i => tetrahedronCorner (f, i)) :=
    Fin.succAbove_right_injective
  unfold tetrahedronCurvature
  rw [equilateral_mesh_corner_defect tetrahedronCorner distinct_corners _
    unit_tetrahedron_face_equilateral, ← corner_count_eq_incident_faces tetrahedronCorner distinct_corners,
    tetrahedron_face_degree]
  push_cast
  ring

theorem tetrahedron_curvature_total : (∑ v, tetrahedronCurvature v) = 4 * Real.pi := by
  simp [tetrahedron_curvature_vertex, nsmul_eq_mul]

theorem bipyramid_distinct_face_corners (f : BipyramidFace) :
    Function.Injective (fun i => bipyramidVertex (f, i)) := by
  exact (by decide : ∀ f : BipyramidFace, Function.Injective (fun i => bipyramidVertex (f, i))) f

/-- Every edge of the bipyramid has two face occurrences. -/
theorem bipyramid_two_faces_each_edge (e : BipyramidEdge) : incidenceCount bipyramidEdge e = 2 := by
  rw [incidence_count_computable]
  exact (by decide : ∀ e : BipyramidEdge, finiteFiberCount bipyramidEdge e = 2) e

/-- The two copies of the ring edge indexed by `i` are the sides opposite
the two poles, one from each face fan. -/
theorem bipyramid_ring_edge_occurrences (i : Fin 7) :
    (Finset.univ.filter (fun side : BipyramidFace × Fin 3 =>
      bipyramidEdge side = Sum.inl i)) = {((0, i), 0), ((1, i), 0)} := by
  fin_cases i <;> decide

/-- The two sides over spoke `(p,i)` are from the preceding and current
faces at pole `p`, with the local side indices shown explicitly. -/
theorem bipyramid_spoke_occurrences (p : Fin 2) (i : Fin 7) :
    (Finset.univ.filter (fun side : BipyramidFace × Fin 3 =>
      bipyramidEdge side = Sum.inr (p, i))) =
      {((p, i - 1), 1), ((p, i), 2)} := by
  fin_cases p <;> fin_cases i <;> decide

theorem bipyramid_tip_degree (p : Fin 2) : incidenceCount bipyramidVertex (Sum.inl p) = 7 := by
  rw [incidence_count_computable]
  exact (by decide : ∀ p : Fin 2, finiteFiberCount bipyramidVertex (Sum.inl p) = 7) p

theorem bipyramid_ring_degree (i : Fin 7) : incidenceCount bipyramidVertex (Sum.inr i) = 4 := by
  rw [incidence_count_computable]
  exact (by decide : ∀ i : Fin 7, finiteFiberCount bipyramidVertex (Sum.inr i) = 4) i

def bipyramidFaceVertices (f : BipyramidFace) : Finset BipyramidVertex :=
  Finset.univ.image (fun j => bipyramidVertex (f, j))

def bipyramidEdgeVertices : BipyramidEdge → Finset BipyramidVertex
  | Sum.inl i => {Sum.inr i, Sum.inr (i + 1)}
  | Sum.inr (p, i) => {Sum.inl p, Sum.inr i}

/-- Side `i` of a face joins the two vertices other than corner `i`. -/
theorem bipyramid_opposite_side_endpoints (f : BipyramidFace) (i : Fin 3) :
    bipyramidEdgeVertices (bipyramidEdge (f, i)) =
      (bipyramidFaceVertices f).erase (bipyramidVertex (f, i)) := by
  exact (by decide : ∀ f : BipyramidFace, ∀ i : Fin 3,
    bipyramidEdgeVertices (bipyramidEdge (f, i)) =
      (bipyramidFaceVertices f).erase (bipyramidVertex (f, i))) f i

theorem bipyramid_edges_determined_by_endpoints : Function.Injective bipyramidEdgeVertices := by
  decide

theorem bipyramid_faces_determined_by_corners : Function.Injective bipyramidFaceVertices := by
  decide

def bipyramidFacesMeetProperly (f g : BipyramidFace) : Prop :=
  (bipyramidFaceVertices f ∩ bipyramidFaceVertices g).card ≤ 1 ∨
    ∃ i j : Fin 3, bipyramidEdge (f, i) = bipyramidEdge (g, j) ∧
      bipyramidFaceVertices f ∩ bipyramidFaceVertices g = bipyramidEdgeVertices (bipyramidEdge (f, i))

private instance (f g : BipyramidFace) : Decidable (bipyramidFacesMeetProperly f g) := by
  unfold bipyramidFacesMeetProperly
  infer_instance

/-- Distinct faces share at most a vertex unless their intersection is a common side. -/
theorem bipyramid_faces_meet_properly {f g : BipyramidFace} (h : f ≠ g) :
    bipyramidFacesMeetProperly f g := by
  exact (by decide : ∀ f g : BipyramidFace, f ≠ g → bipyramidFacesMeetProperly f g) f g h

def bipyramidRingLink (i : Fin 7) : Fin 4 → BipyramidVertex :=
  ![Sum.inr (i - 1), Sum.inl 0, Sum.inr (i + 1), Sum.inl 1]

def bipyramidRingFaces (i : Fin 7) : Fin 4 → BipyramidFace :=
  ![(0, i - 1), (0, i), (1, i), (1, i - 1)]

/-- At a pole, successive ring vertices give the seven faces in its cyclic link. -/
theorem bipyramid_tip_link (p : Fin 2) (i : Fin 7) :
    bipyramidFaceVertices (p, i) = {Sum.inl p, Sum.inr i, Sum.inr (i + 1)} := by
  exact (by decide : ∀ p : Fin 2, ∀ i : Fin 7,
    bipyramidFaceVertices (p, i) = {Sum.inl p, Sum.inr i, Sum.inr (i + 1)}) p i

theorem bipyramid_tip_link_exhaustive (p : Fin 2) (f : BipyramidFace) :
    Sum.inl p ∈ bipyramidFaceVertices f ↔ f.1 = p := by
  exact (by decide : ∀ p : Fin 2, ∀ f : BipyramidFace,
    Sum.inl p ∈ bipyramidFaceVertices f ↔ f.1 = p) p f

/-- At a ring vertex, the four neighboring vertices give its cyclic link in order. -/
theorem bipyramid_ring_link (i : Fin 7) (j : Fin 4) :
    bipyramidFaceVertices (bipyramidRingFaces i j) =
      {Sum.inr i, bipyramidRingLink i j, bipyramidRingLink i (j + 1)} := by
  exact (by decide : ∀ i : Fin 7, ∀ j : Fin 4, bipyramidFaceVertices (bipyramidRingFaces i j) =
    {Sum.inr i, bipyramidRingLink i j, bipyramidRingLink i (j + 1)}) i j

/-- The four ring-link vertices and faces are distinct and exhaust the incident faces. -/
theorem bipyramid_ring_link_exhaustive (i : Fin 7) :
    Function.Injective (bipyramidRingLink i) ∧
      Function.Injective (bipyramidRingFaces i) ∧
      ∀ f : BipyramidFace, Sum.inr i ∈ bipyramidFaceVertices f ↔ f ∈ Set.range (bipyramidRingFaces i) := by
  have h (i : Fin 7) (f : BipyramidFace) : Sum.inr i ∈ bipyramidFaceVertices f ↔
      ∃ j : Fin 4, bipyramidRingFaces i j = f :=
    (by decide : ∀ i : Fin 7, ∀ f : BipyramidFace, Sum.inr i ∈ bipyramidFaceVertices f ↔
      ∃ j : Fin 4, bipyramidRingFaces i j = f) i f
  exact ⟨(by decide : ∀ i, Function.Injective (bipyramidRingLink i)) i,
    (by decide : ∀ i, Function.Injective (bipyramidRingFaces i)) i, h i⟩

/-- Each pair of vertices is equal, shares a face, or has a common vertex
sharing a face with each. This supplies connectedness of the finite complex. -/
theorem bipyramid_connected_vertices (x y : BipyramidVertex) :
    x = y ∨ (∃ f : BipyramidFace, x ∈ bipyramidFaceVertices f ∧ y ∈ bipyramidFaceVertices f) ∨
      ∃ (z : BipyramidVertex) (f g : BipyramidFace),
        x ∈ bipyramidFaceVertices f ∧ z ∈ bipyramidFaceVertices f ∧
        z ∈ bipyramidFaceVertices g ∧ y ∈ bipyramidFaceVertices g := by
  cases x with
  | inl x =>
    cases y with
    | inl y =>
      exact Or.inr (Or.inr ⟨Sum.inr 0, (x, 0), (y, 0), by simp [bipyramid_tip_link],
        by simp [bipyramid_tip_link], by simp [bipyramid_tip_link], by simp [bipyramid_tip_link]⟩)
    | inr y =>
      exact Or.inr (Or.inl ⟨(x, y), by simp [bipyramid_tip_link], by simp [bipyramid_tip_link]⟩)
  | inr x =>
    cases y with
    | inl y =>
      exact Or.inr (Or.inl ⟨(y, x), by simp [bipyramid_tip_link], by simp [bipyramid_tip_link]⟩)
    | inr y =>
      exact Or.inr (Or.inr ⟨Sum.inl 0, (0, x), (0, y), by simp [bipyramid_tip_link],
        by simp [bipyramid_tip_link], by simp [bipyramid_tip_link], by simp [bipyramid_tip_link]⟩)

/-- Angle defect in the bipyramid calculated from actual Euclidean simplex angles. -/
def bipyramidCurvature (v : BipyramidVertex) : ℝ :=
  2 * Real.pi - cornerAngle bipyramidVertex
    (meshTriangleAngle (fun _ => unitEquilateralFace)) v

private theorem bipyramid_curvature_degree (v : BipyramidVertex) :
    bipyramidCurvature v = Real.pi / 3 * (6 - (incidenceCount bipyramidVertex v : ℝ)) := by
  unfold bipyramidCurvature
  rw [equilateral_mesh_corner_defect bipyramidVertex bipyramid_distinct_face_corners
    _ (fun _ => unit_face_equilateral), ← corner_count_eq_incident_faces bipyramidVertex
      bipyramid_distinct_face_corners]

theorem bipyramid_curvature_tips (p : Fin 2) : bipyramidCurvature (Sum.inl p) = -Real.pi / 3 := by
  rw [bipyramid_curvature_degree, bipyramid_tip_degree]
  push_cast
  ring

theorem bipyramid_curvature_ring (i : Fin 7) : bipyramidCurvature (Sum.inr i) = 2 * Real.pi / 3 := by
  rw [bipyramid_curvature_degree, bipyramid_ring_degree]
  push_cast
  ring

theorem bipyramid_curvature_total : (∑ v, bipyramidCurvature v) = 4 * Real.pi := by
  rw [Fintype.sum_sum_type]
  simp [bipyramid_curvature_tips, bipyramid_curvature_ring, nsmul_eq_mul]
  ring

end
end MathLibrary.Geometry
