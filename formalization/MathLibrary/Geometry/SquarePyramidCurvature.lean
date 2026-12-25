import MathLibrary.Geometry.MeshInteriorEdgeSplit
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Euclidean.Angle.Unoriented.RightAngle
import Mathlib.Geometry.Euclidean.Triangle

namespace MathLibrary.Geometry

open scoped BigOperators EuclideanGeometry

noncomputable section

private def squarePyramidCoordinates : Fin 5 → Fin 3 → ℝ :=
  ![![0, 0, 0], ![1, 0, 0], ![1, 1, 0], ![0, 1, 0], ![1 / 2, 1 / 2, Real.sqrt 2 / 2]]

/-- The four base vertices followed by the apex of the unit-sided square pyramid. -/
def squarePyramidPoint (v : Fin 5) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (squarePyramidCoordinates v)

private theorem square_pyramid_point_apply (v : Fin 5) (j : Fin 3) :
    squarePyramidPoint v j = squarePyramidCoordinates v j := rfl

def squarePyramidSquaredDistance : Fin 5 → Fin 5 → ℕ :=
  ![![0, 1, 2, 1, 1], ![1, 0, 1, 2, 1], ![2, 1, 0, 1, 1], ![1, 2, 1, 0, 1], ![1, 1, 1, 1, 0]]

theorem square_pyramid_dist_sq (i j : Fin 5) :
    dist (squarePyramidPoint i) (squarePyramidPoint j) ^ 2 = squarePyramidSquaredDistance i j := by
  rw [EuclideanSpace.dist_sq_eq]
  simp only [Fin.sum_univ_three, square_pyramid_point_apply, Real.dist_eq, sq_abs]
  have height_sq : (Real.sqrt 2 / 2) ^ 2 = 1 / 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  fin_cases i <;> fin_cases j <;>
    norm_num [squarePyramidCoordinates, squarePyramidSquaredDistance, Matrix.cons_val_two,
      Matrix.vecHead, Matrix.vecTail, neg_sq, height_sq]

theorem square_pyramid_distance (i j : Fin 5) :
    dist (squarePyramidPoint i) (squarePyramidPoint j) = Real.sqrt (squarePyramidSquaredDistance i j) := by
  rw [← square_pyramid_dist_sq, Real.sqrt_sq_eq_abs, abs_of_nonneg dist_nonneg]

theorem square_pyramid_points_distinct : Function.Injective squarePyramidPoint := by
  intro i j heq
  have hsq := square_pyramid_dist_sq i j
  rw [heq, dist_self, zero_pow (by decide : (2 : ℕ) ≠ 0)] at hsq
  have hz : squarePyramidSquaredDistance i j = 0 := by exact_mod_cast hsq.symm
  exact (by decide : ∀ i j, squarePyramidSquaredDistance i j = 0 → i = j) i j hz

private theorem square_pyramid_unit_side {i j : Fin 5} (h : squarePyramidSquaredDistance i j = 1) :
    dist (squarePyramidPoint i) (squarePyramidPoint j) = 1 := by
  rw [square_pyramid_distance, h, Nat.cast_one, Real.sqrt_one]

/-- Four lateral faces followed by `ABC` and `ACD`. -/
def squarePyramidCorner (c : Fin 6 × Fin 3) : Fin 5 :=
  ![![4, 0, 1], ![4, 1, 2], ![4, 2, 3], ![4, 3, 0], ![0, 1, 2], ![0, 2, 3]] c.1 c.2

def squarePyramidCornerAngle (c : Fin 6 × Fin 3) : ℝ :=
  ∠ (squarePyramidPoint (squarePyramidCorner (c.1, c.2 + 1)))
    (squarePyramidPoint (squarePyramidCorner c))
    (squarePyramidPoint (squarePyramidCorner (c.1, c.2 + 2)))

private theorem unit_triangle_angle {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {a b c : V} (hab : dist a b = 1) (hbc : dist b c = 1) (hca : dist c a = 1) :
    ∠ a b c = Real.pi / 3 := by
  have hba : b ≠ a := by
    intro heq
    rw [heq, dist_self] at hab
    norm_num at hab
  have hac : dist a c = 1 := (dist_comm a c).trans hca
  have hcb : dist c b = 1 := (dist_comm c b).trans hbc
  have hb : ∠ a b c = ∠ a c b := EuclideanGeometry.angle_eq_angle_of_dist_eq (hab.trans hac.symm)
  have hc : ∠ c a b = ∠ c b a := EuclideanGeometry.angle_eq_angle_of_dist_eq (hca.trans hcb.symm)
  rw [EuclideanGeometry.angle_comm a c b] at hb
  rw [EuclideanGeometry.angle_comm c b a] at hc
  have hs := EuclideanGeometry.angle_add_angle_add_angle_eq_pi c hba
  linarith only [hb, hc, hs]

private theorem right_unit_triangle_angles {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {a b c : V} (hab : dist a b = 1) (hbc : dist b c = 1) (hac : dist a c ^ 2 = 2) :
    ∠ a b c = Real.pi / 2 ∧ ∠ c a b = Real.pi / 4 ∧ ∠ b c a = Real.pi / 4 := by
  have hba_ne : b ≠ a := by
    intro heq
    rw [heq, dist_self] at hab
    norm_num at hab
  have hcb : dist c b = 1 := (dist_comm c b).trans hbc
  have hba : dist b a = 1 := (dist_comm b a).trans hab
  have hb : ∠ a b c = Real.pi / 2 := by
    apply (EuclideanGeometry.dist_sq_eq_dist_sq_add_dist_sq_iff_angle_eq_pi_div_two a b c).1
    simp only [← pow_two, hac, hab, hcb]
    norm_num
  have heq : ∠ b a c = ∠ b c a := EuclideanGeometry.angle_eq_angle_of_dist_eq (hba.trans hbc.symm)
  rw [EuclideanGeometry.angle_comm b a c] at heq
  have hs := EuclideanGeometry.angle_add_angle_add_angle_eq_pi c hba_ne
  exact ⟨hb, by linarith only [heq, hs, hb], by linarith only [heq, hs, hb]⟩

/-- The corner angles in units of π/12. -/
def squarePyramidAngleUnits (c : Fin 6 × Fin 3) : ℕ :=
  ![![4, 4, 4], ![4, 4, 4], ![4, 4, 4], ![4, 4, 4], ![3, 6, 3], ![3, 3, 6]] c.1 c.2

private theorem square_pyramid_base₁_angles :
    ∠ (squarePyramidPoint 0) (squarePyramidPoint 1) (squarePyramidPoint 2) = Real.pi / 2 ∧
    ∠ (squarePyramidPoint 2) (squarePyramidPoint 0) (squarePyramidPoint 1) = Real.pi / 4 ∧
    ∠ (squarePyramidPoint 1) (squarePyramidPoint 2) (squarePyramidPoint 0) = Real.pi / 4 := by
  apply right_unit_triangle_angles
  · exact square_pyramid_unit_side (by decide)
  · exact square_pyramid_unit_side (by decide)
  · rw [square_pyramid_dist_sq, show squarePyramidSquaredDistance 0 2 = 2 by decide]
    norm_num

private theorem square_pyramid_base₂_angles :
    ∠ (squarePyramidPoint 0) (squarePyramidPoint 3) (squarePyramidPoint 2) = Real.pi / 2 ∧
    ∠ (squarePyramidPoint 2) (squarePyramidPoint 0) (squarePyramidPoint 3) = Real.pi / 4 ∧
    ∠ (squarePyramidPoint 3) (squarePyramidPoint 2) (squarePyramidPoint 0) = Real.pi / 4 := by
  apply right_unit_triangle_angles
  · exact square_pyramid_unit_side (by decide)
  · exact square_pyramid_unit_side (by decide)
  · rw [square_pyramid_dist_sq, show squarePyramidSquaredDistance 0 2 = 2 by decide]
    norm_num

theorem square_pyramid_lateral_angles {f : Fin 6} (hf : f.val < 4) (j : Fin 3) :
    squarePyramidCornerAngle (f, j) = Real.pi / 3 := by
  have h := (by decide : ∀ (f : Fin 6) (j : Fin 3), f.val < 4 →
    squarePyramidSquaredDistance (squarePyramidCorner (f, j + 1)) (squarePyramidCorner (f, j)) = 1 ∧
    squarePyramidSquaredDistance (squarePyramidCorner (f, j)) (squarePyramidCorner (f, j + 2)) = 1 ∧
    squarePyramidSquaredDistance (squarePyramidCorner (f, j + 2)) (squarePyramidCorner (f, j + 1)) = 1) f j hf
  unfold squarePyramidCornerAngle
  exact unit_triangle_angle (square_pyramid_unit_side h.1) (square_pyramid_unit_side h.2.1)
    (square_pyramid_unit_side h.2.2)

theorem square_pyramid_actual_angles (f : Fin 6) (j : Fin 3) :
    squarePyramidCornerAngle (f, j) = (squarePyramidAngleUnits (f, j) : ℝ) * Real.pi / 12 := by
  by_cases hf : f.val < 4
  · have h := (by decide : ∀ (f : Fin 6) j, f.val < 4 → squarePyramidAngleUnits (f, j) = 4) f j hf
    rw [square_pyramid_lateral_angles hf, h]
    push_cast
    ring
  · have hbase := (by decide : ∀ f : Fin 6, ¬f.val < 4 → f = 4 ∨ f = 5) f hf
    rcases hbase with rfl | rfl
    · obtain ⟨hB, hA, hC⟩ := square_pyramid_base₁_angles
      fin_cases j
      · change ∠ (squarePyramidPoint 1) (squarePyramidPoint 0) (squarePyramidPoint 2) = 3 * Real.pi / 12
        rw [EuclideanGeometry.angle_comm, hA]
        ring
      · change ∠ (squarePyramidPoint 2) (squarePyramidPoint 1) (squarePyramidPoint 0) = 6 * Real.pi / 12
        rw [EuclideanGeometry.angle_comm, hB]
        ring
      · change ∠ (squarePyramidPoint 0) (squarePyramidPoint 2) (squarePyramidPoint 1) = 3 * Real.pi / 12
        rw [EuclideanGeometry.angle_comm, hC]
        ring
    · obtain ⟨hD, hA, hC⟩ := square_pyramid_base₂_angles
      fin_cases j
      · change ∠ (squarePyramidPoint 2) (squarePyramidPoint 0) (squarePyramidPoint 3) = 3 * Real.pi / 12
        rw [hA]
        ring
      · change ∠ (squarePyramidPoint 3) (squarePyramidPoint 2) (squarePyramidPoint 0) = 3 * Real.pi / 12
        rw [hC]
        ring
      · change ∠ (squarePyramidPoint 0) (squarePyramidPoint 3) (squarePyramidPoint 2) = 6 * Real.pi / 12
        rw [hD]
        ring

private theorem square_pyramid_face_independent (f : Fin 6) :
    AffineIndependent ℝ (fun j : Fin 3 => squarePyramidPoint (squarePyramidCorner (f, j))) := by
  let p := fun j : Fin 3 => squarePyramidPoint (squarePyramidCorner (f, j))
  have corner_inj : Function.Injective (fun j : Fin 3 => squarePyramidCorner (f, j)) :=
    (by decide : ∀ f, Function.Injective (fun j : Fin 3 => squarePyramidCorner (f, j))) f
  have point_inj : Function.Injective p := square_pyramid_points_distinct.comp corner_inj
  change AffineIndependent ℝ p
  rw [affineIndependent_iff_not_collinear_of_ne (by decide : (0 : Fin 3) ≠ 1)
    (by decide : (0 : Fin 3) ≠ 2) (by decide : (1 : Fin 3) ≠ 2)]
  intro h
  have angle : ∠ (p 0) (p 1) (p 2) = squarePyramidCornerAngle (f, 1) := by
    rw [EuclideanGeometry.angle_comm]
    rfl
  have units : 0 < squarePyramidAngleUnits (f, 1) ∧ squarePyramidAngleUnits (f, 1) < 12 :=
    (by decide : ∀ f, 0 < squarePyramidAngleUnits (f, 1) ∧ squarePyramidAngleUnits (f, 1) < 12) f
  have hpos : (0 : ℝ) < squarePyramidAngleUnits (f, 1) := Nat.cast_pos.mpr units.1
  have hlt : (squarePyramidAngleUnits (f, 1) : ℝ) < 12 := by exact_mod_cast units.2
  rcases EuclideanGeometry.collinear_iff_eq_or_eq_or_angle_eq_zero_or_angle_eq_pi.mp h with
    h01 | h21 | h0 | hπ
  · exact (by decide : (0 : Fin 3) ≠ 1) (point_inj h01)
  · exact (by decide : (2 : Fin 3) ≠ 1) (point_inj h21)
  · rw [angle, square_pyramid_actual_angles] at h0
    have hp := mul_pos hpos Real.pi_pos
    linarith only [h0, hp]
  · rw [angle, square_pyramid_actual_angles] at hπ
    have hp := mul_lt_mul_of_pos_right hlt Real.pi_pos
    linarith only [hπ, hp]

/-- The six actual nondegenerate affine triangles of the triangulated pyramid. -/
def squarePyramidTriangle (f : Fin 6) : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 3)) :=
  ⟨fun j => squarePyramidPoint (squarePyramidCorner (f, j)), square_pyramid_face_independent f⟩

theorem square_pyramid_angle_from_triangle (c : Fin 6 × Fin 3) :
    meshTriangleAngle squarePyramidTriangle c = squarePyramidCornerAngle c := rfl

/-- Edges `AB,BC,CD,DA,AS,BS,CS,DS,AC`, labeled by their position opposite the corner. -/
def squarePyramidEdge (c : Fin 6 × Fin 3) : Fin 9 :=
  ![![0, 5, 4], ![1, 6, 5], ![2, 7, 6], ![3, 4, 7], ![1, 8, 0], ![2, 3, 8]] c.1 c.2

def squarePyramidEdgeEndpoints : Fin 9 → Finset (Fin 5) :=
  ![{0, 1}, {1, 2}, {2, 3}, {3, 0}, {0, 4}, {1, 4}, {2, 4}, {3, 4}, {0, 2}]

theorem square_pyramid_edge_endpoints (f : Fin 6) (j : Fin 3) :
    squarePyramidEdgeEndpoints (squarePyramidEdge (f, j)) =
      {squarePyramidCorner (f, j + 1), squarePyramidCorner (f, j + 2)} := by
  exact (by decide : ∀ f j, squarePyramidEdgeEndpoints (squarePyramidEdge (f, j)) =
    {squarePyramidCorner (f, j + 1), squarePyramidCorner (f, j + 2)}) f j

def squarePyramidFaceVertices (f : Fin 6) : Finset (Fin 5) :=
  Finset.univ.image (fun j => squarePyramidCorner (f, j))

def squarePyramidLinkVertices : Fin 5 → List (Fin 5) :=
  ![[4, 1, 2, 3], [0, 4, 2], [4, 1, 0, 3], [2, 4, 0], [0, 1, 2, 3]]

/-- Successive vertices of the link, including the last-to-first pair, give
exactly the incident faces at the vertex. -/
theorem square_pyramid_vertex_link (v : Fin 5) :
    let link := squarePyramidLinkVertices v
    link.Nodup ∧
      ((link.zip (link.drop 1 ++ link.take 1)).map (fun p => ({v, p.1, p.2} : Finset (Fin 5)))).toFinset =
        (Finset.univ.filter (fun f => v ∈ squarePyramidFaceVertices f)).image squarePyramidFaceVertices := by
  revert v
  decide

theorem square_pyramid_connected_to_apex (v : Fin 5) :
    ∃ f : Fin 6, v ∈ squarePyramidFaceVertices f ∧ 4 ∈ squarePyramidFaceVertices f := by
  exact (by decide : ∀ v, ∃ f : Fin 6, v ∈ squarePyramidFaceVertices f ∧ 4 ∈ squarePyramidFaceVertices f) v

theorem square_pyramid_two_faces_per_edge (e : Fin 9) : incidenceCount squarePyramidEdge e = 2 := by
  have h : incidenceCount squarePyramidEdge e =
      (Finset.univ.filter (fun c => squarePyramidEdge c = e)).card := by
    unfold incidenceCount
    congr 1
    apply Finset.filter_congr_decidable
  rw [h]
  exact (by decide : ∀ e, (Finset.univ.filter (fun c => squarePyramidEdge c = e)).card = 2) e

/-- The apex receives four lateral angles and each base vertex receives two
lateral angles and a right angle from the subdivided square. -/
theorem square_pyramid_angle_sum_at (v : Fin 5) :
    cornerAngle squarePyramidCorner squarePyramidCornerAngle v =
      ((if v = 4 then 16 else 14 : ℕ) : ℝ) * (Real.pi / 12) := by
  have count : (∑ c : Fin 6 × Fin 3, if squarePyramidCorner c = v then squarePyramidAngleUnits c else 0) =
      if v = 4 then 16 else 14 :=
    (by decide : ∀ v, (∑ c : Fin 6 × Fin 3,
      if squarePyramidCorner c = v then squarePyramidAngleUnits c else 0) = if v = 4 then 16 else 14) v
  rw [cornerAngle_eq_sum_ite]
  calc
    _ = ∑ c : Fin 6 × Fin 3,
        ((if squarePyramidCorner c = v then squarePyramidAngleUnits c else 0 : ℕ) : ℝ) *
          (Real.pi / 12) := by
      refine Finset.sum_congr rfl (fun c _ => ?_)
      by_cases hc : squarePyramidCorner c = v
      · simp only [if_pos hc, square_pyramid_actual_angles c.1 c.2, mul_div_assoc]
      · simp [hc]
    _ = _ := by rw [← Finset.sum_mul, ← Nat.cast_sum, count]

def squarePyramidCurvature (v : Fin 5) : ℝ :=
  2 * Real.pi - cornerAngle squarePyramidCorner squarePyramidCornerAngle v

theorem square_pyramid_curvature (v : Fin 5) :
    squarePyramidCurvature v = if v = 4 then 2 * Real.pi / 3 else 5 * Real.pi / 6 := by
  rw [squarePyramidCurvature, square_pyramid_angle_sum_at]
  by_cases h : v = 4 <;> simp [h] <;> ring

theorem square_pyramid_total_curvature : (∑ v, squarePyramidCurvature v) = 4 * Real.pi := by
  rw [Fin.sum_univ_succ]
  norm_num [square_pyramid_curvature, Fin.sum_univ_four, Fin.ext_iff]
  ring

theorem square_pyramid_face_angle_sum (f : Fin 6) :
    (∑ j, squarePyramidCornerAngle (f, j)) = Real.pi := by
  have units : (∑ j : Fin 3, squarePyramidAngleUnits (f, j)) = 12 :=
    (by decide : ∀ f, (∑ j : Fin 3, squarePyramidAngleUnits (f, j)) = 12) f
  simp_rw [square_pyramid_actual_angles, mul_div_assoc]
  rw [← Finset.sum_mul, ← Nat.cast_sum, units]
  push_cast
  ring

theorem square_pyramid_euler_count :
    (Fintype.card (Fin 5) : ℤ) - Fintype.card (Fin 9) + Fintype.card (Fin 6) = 2 := by
  norm_num

theorem square_pyramid_curvature_from_euler :
    (∑ v, squarePyramidCurvature v) =
      2 * Real.pi * ((Fintype.card (Fin 5) : ℝ) - Fintype.card (Fin 9) + Fintype.card (Fin 6)) :=
  closed_angle_defect_sum squarePyramidCorner squarePyramidEdge squarePyramidCornerAngle
    square_pyramid_face_angle_sum square_pyramid_two_faces_per_edge

end
end MathLibrary.Geometry
