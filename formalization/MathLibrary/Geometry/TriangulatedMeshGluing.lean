import MathLibrary.Geometry.MeshFaceRemoval

namespace MathLibrary.Geometry

open Function
open scoped BigOperators

noncomputable section

/-- The boundary cells of two pieces, identified by a bijection. -/
structure MeshSeam (L R : Type*) where
  left : Finset L
  right : Finset R
  identify : ↥left ≃ ↥right

namespace MeshSeam

variable {L R : Type*} [Fintype R] [DecidableEq R]

/-- Every matched cell is represented by its left copy, with all other right cells retained. -/
abbrev Glued (m : MeshSeam L R) := L ⊕ ↥((Finset.univ : Finset R) \ m.right)

def ofRight (m : MeshSeam L R) (r : R) : m.Glued :=
  if hr : r ∈ m.right then Sum.inl (m.identify.symm ⟨r, hr⟩).val
  else Sum.inr ⟨r, by simp [hr]⟩

theorem ofRight_at_seam (m : MeshSeam L R) (l : ↥m.left) :
    m.ofRight (m.identify l).val = Sum.inl l.val := by
  simp [ofRight, (m.identify l).property]

theorem ofRight_at_interior (m : MeshSeam L R)
    (r : ↥((Finset.univ : Finset R) \ m.right)) : m.ofRight r.val = Sum.inr r := by
  have hr : r.val ∉ m.right := (Finset.mem_sdiff.mp r.property).2
  simp [ofRight, hr]

theorem ofRight_injective (m : MeshSeam L R) : Injective m.ofRight := by
  intro r s eq
  by_cases hr : r ∈ m.right <;> by_cases hs : s ∈ m.right
  · have h : (m.identify.symm ⟨r, hr⟩).val = (m.identify.symm ⟨s, hs⟩).val := by
      simpa [ofRight, hr, hs] using eq
    exact congrArg Subtype.val (m.identify.symm.injective (Subtype.ext h))
  · simp [ofRight, hr, hs] at eq
  · simp [ofRight, hr, hs] at eq
  · simpa [ofRight, hr, hs] using eq

theorem ofRight_eq_left_boundary_iff (m : MeshSeam L R) (l : ↥m.left) (r : R) :
    m.ofRight r = Sum.inl l.val ↔ r = (m.identify l).val := by
  rw [← m.ofRight_at_seam l]
  exact m.ofRight_injective.eq_iff

theorem ofRight_ne_left_interior (m : MeshSeam L R) {l : L}
    (hl : l ∉ m.left) (r : R) : m.ofRight r ≠ Sum.inl l := by
  intro h
  by_cases hr : r ∈ m.right
  · have hi : (m.identify.symm ⟨r, hr⟩).val = l := by simpa [ofRight, hr] using h
    exact hl (hi ▸ (m.identify.symm ⟨r, hr⟩).property)
  · simp [ofRight, hr] at h

theorem ofRight_eq_right_interior_iff (m : MeshSeam L R)
    (r : ↥((Finset.univ : Finset R) \ m.right)) (s : R) :
    m.ofRight s = Sum.inr r ↔ s = r.val := by
  rw [← m.ofRight_at_interior r]
  exact m.ofRight_injective.eq_iff

theorem glued_card [Fintype L] (m : MeshSeam L R) :
    Fintype.card m.Glued + m.right.card = Fintype.card L + Fintype.card R := by
  rw [Fintype.card_sum, Fintype.card_coe, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
  have h := Finset.card_le_univ m.right
  omega

end MeshSeam

/-- Face data are kept within their original piece after gluing. -/
def joinCornerData {F G W : Type*} (a : F × Fin 3 → W) (b : G × Fin 3 → W)
    (c : (F ⊕ G) × Fin 3) : W :=
  c.1.elim (fun f => a (f, c.2)) (fun g => b (g, c.2))

private theorem sum_join_corners {F G W : Type*} [Fintype F] [Fintype G] [AddCommMonoid W]
    (a : F × Fin 3 → W) (b : G × Fin 3 → W) :
    (∑ c, joinCornerData a b c) = (∑ c, a c) + ∑ c, b c := by
  simp [Fintype.sum_prod_type, Fintype.sum_sum_type, joinCornerData]

section FiniteMesh

variable {L R F G : Type*} [Fintype R] [DecidableEq L] [DecidableEq R] [Fintype F] [Fintype G]

/-- Face corners or edge occurrences from the two pieces after identification. -/
def joinedCorners (m : MeshSeam L R) (a : F × Fin 3 → L) (b : G × Fin 3 → R) :
    (F ⊕ G) × Fin 3 → m.Glued :=
  joinCornerData (Sum.inl ∘ a) (m.ofRight ∘ b)

private theorem joined_weighted_fibers {W : Type*} [AddCommMonoid W]
    (m : MeshSeam L R) (a : F × Fin 3 → L) (b : G × Fin 3 → R)
    (p : F × Fin 3 → W) (q : G × Fin 3 → W) (z : m.Glued) :
    (∑ c, if joinedCorners m a b c = z then joinCornerData p q c else 0) =
      (∑ c, if Sum.inl (a c) = z then p c else 0) +
        (∑ c, if m.ofRight (b c) = z then q c else 0) := by
  classical
  rw [← sum_join_corners]
  apply Finset.sum_congr rfl
  rintro ⟨i, j⟩ _
  cases i <;> rfl

private theorem corner_angle_weighted {A : Type*} [DecidableEq A]
    (a : F × Fin 3 → A) (p : F × Fin 3 → ℝ) (z : A) :
    cornerAngle a p z = ∑ c, if a c = z then p c else 0 := by
  classical
  rw [cornerAngle, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro c _
  by_cases h : a c = z <;> simp [h]

private theorem incidence_count_weighted {X A : Type*} [Fintype X] [DecidableEq A]
    (a : X → A) (z : A) : incidenceCount a z = ∑ c, if a c = z then (1 : ℕ) else 0 := by
  classical
  rw [incidenceCount, Finset.card_eq_sum_ones, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro c _
  by_cases h : a c = z <;> simp [h]

private theorem joined_corner_angle_components (m : MeshSeam L R)
    (a : F × Fin 3 → L) (b : G × Fin 3 → R) (p : F × Fin 3 → ℝ) (q : G × Fin 3 → ℝ)
    (z : m.Glued) :
    cornerAngle (joinedCorners m a b) (joinCornerData p q) z =
      (∑ c, if Sum.inl (a c) = z then p c else 0) +
        (∑ c, if m.ofRight (b c) = z then q c else 0) := by
  rw [corner_angle_weighted]
  exact joined_weighted_fibers m a b p q z

private theorem joined_incidence_components (m : MeshSeam L R)
    (a : F × Fin 3 → L) (b : G × Fin 3 → R) (z : m.Glued) :
    incidenceCount (joinedCorners m a b) z =
      (∑ c, if Sum.inl (a c) = z then (1 : ℕ) else 0) +
        (∑ c, if m.ofRight (b c) = z then (1 : ℕ) else 0) := by
  have h := joined_weighted_fibers m a b (fun _ => (1 : ℕ)) (fun _ => 1) z
  have hc : (joinCornerData (fun _ : F × Fin 3 => (1 : ℕ)) (fun _ : G × Fin 3 => 1)) = fun _ => 1 := by
    funext x
    obtain ⟨c, i⟩ := x
    cases c <;> rfl
  rw [hc] at h
  rw [incidence_count_weighted]
  exact h

/-- The glued face incidences give exactly two faces at every resulting edge. -/
theorem joined_mesh_edge_degree (m : MeshSeam L R)
    (a : F × Fin 3 → L) (b : G × Fin 3 → R)
    (ha : ∀ l, incidenceCount a l = if l ∈ m.left then 1 else 2)
    (hb : ∀ r, incidenceCount b r = if r ∈ m.right then 1 else 2) (z : m.Glued) :
    incidenceCount (joinedCorners m a b) z = 2 := by
  classical
  rw [joined_incidence_components]
  cases z with
  | inl l =>
    simp only [Sum.inl.injEq]
    have hl : (∑ c, if a c = l then (1 : ℕ) else 0) = if l ∈ m.left then 1 else 2 :=
      (incidence_count_weighted a l).symm.trans (ha l)
    rw [hl]
    by_cases h : l ∈ m.left
    · let r := m.identify ⟨l, h⟩
      simp only [if_pos h, m.ofRight_eq_left_boundary_iff ⟨l, h⟩]
      rw [← incidence_count_weighted b r.val, hb, if_pos r.property]
    · simp [h, m.ofRight_ne_left_interior h]
  | inr r =>
    have hr : r.val ∉ m.right := (Finset.mem_sdiff.mp r.property).2
    simp only [Sum.inl_ne_inr, if_false, Finset.sum_const_zero, zero_add,
      m.ofRight_eq_right_interior_iff r, ← incidence_count_weighted, hb, if_neg hr]

/-- Interior curvature is unchanged, and the two boundary turns add at a seam vertex. -/
theorem joined_mesh_curvature_left (m : MeshSeam L R)
    (a : F × Fin 3 → L) (b : G × Fin 3 → R) (p : F × Fin 3 → ℝ) (q : G × Fin 3 → ℝ)
    (l : L) :
    2 * Real.pi - cornerAngle (joinedCorners m a b) (joinCornerData p q) (Sum.inl l) =
      meshCurvature m.left a p l +
        (if hl : l ∈ m.left then meshCurvature m.right b q (m.identify ⟨l, hl⟩).val else 0) := by
  classical
  rw [joined_corner_angle_components]
  simp only [Sum.inl.injEq]
  by_cases h : l ∈ m.left
  · rw [dif_pos h]
    simp only [meshCurvature, if_pos h, if_pos (m.identify ⟨l, h⟩).property,
      m.ofRight_eq_left_boundary_iff ⟨l, h⟩, corner_angle_weighted]
    ring
  · simp [h, m.ofRight_ne_left_interior h, meshCurvature, corner_angle_weighted]

theorem joined_mesh_curvature_right_interior (m : MeshSeam L R)
    (a : F × Fin 3 → L) (b : G × Fin 3 → R) (p : F × Fin 3 → ℝ) (q : G × Fin 3 → ℝ)
    (r : ↥((Finset.univ : Finset R) \ m.right)) :
    2 * Real.pi - cornerAngle (joinedCorners m a b) (joinCornerData p q) (Sum.inr r) =
      meshCurvature m.right b q r.val := by
  classical
  have hr : r.val ∉ m.right := (Finset.mem_sdiff.mp r.property).2
  rw [joined_corner_angle_components]
  simp [m.ofRight_eq_right_interior_iff r, meshCurvature, hr, corner_angle_weighted]

/-- In particular the closed-mesh defect at a seam vertex is the sum of its two boundary turns. -/
theorem joined_mesh_seam_turn (m : MeshSeam L R)
    (a : F × Fin 3 → L) (b : G × Fin 3 → R) (p : F × Fin 3 → ℝ) (q : G × Fin 3 → ℝ)
    (l : ↥m.left) :
    2 * Real.pi - cornerAngle (joinedCorners m a b) (joinCornerData p q) (Sum.inl l.val) =
      meshCurvature m.left a p l.val + meshCurvature m.right b q (m.identify l).val := by
  simpa only [dif_pos l.property] using joined_mesh_curvature_left m a b p q l.val

private theorem sum_seam_right [Fintype L] {W : Type*} [AddCommMonoid W]
    (m : MeshSeam L R) (w : R → W) :
    (∑ l, if hl : l ∈ m.left then w (m.identify ⟨l, hl⟩).val else 0) +
      (∑ r : ↥((Finset.univ : Finset R) \ m.right), w r.val) = ∑ r, w r := by
  let f (l : L) := if hl : l ∈ m.left then w (m.identify ⟨l, hl⟩).val else 0
  have hsum : (∑ l ∈ m.left, f l) = ∑ l, f l :=
    Finset.sum_subset (Finset.subset_univ _) (fun l _ hl => dif_neg hl)
  change (∑ l, f l) + _ = _
  rw [← hsum, ← Finset.sum_coe_sort m.left]
  have hf (l : ↥m.left) : f l.val = w (m.identify l).val := by
    simp [f, l.property]
  simp only [hf]
  rw [m.identify.sum_comp (fun r : ↥m.right => w r.val), Finset.sum_coe_sort m.right,
    Finset.sum_coe_sort ((Finset.univ : Finset R) \ m.right), add_comm]
  exact Finset.sum_sdiff (Finset.subset_univ _)

/-- The total angle defect of the glued mesh adds the two original curvature sums. -/
theorem joined_mesh_total_angle [Fintype L] (m : MeshSeam L R)
    (a : F × Fin 3 → L) (b : G × Fin 3 → R) (p : F × Fin 3 → ℝ) (q : G × Fin 3 → ℝ) :
    (∑ z : m.Glued, (2 * Real.pi - cornerAngle (joinedCorners m a b) (joinCornerData p q) z)) =
      (∑ l, meshCurvature m.left a p l) + ∑ r, meshCurvature m.right b q r := by
  simp only [Fintype.sum_sum_type, joined_mesh_curvature_left, joined_mesh_curvature_right_interior,
    Finset.sum_add_distrib]
  rw [add_assoc, sum_seam_right]

/-- The angle-counting route to total defect `4π` uses the separate `2π`
curvature totals on the two pieces. -/
theorem joined_mesh_total_from_angles [Fintype L] (m : MeshSeam L R)
    (a : F × Fin 3 → L) (b : G × Fin 3 → R) (p : F × Fin 3 → ℝ) (q : G × Fin 3 → ℝ)
    (hp : (∑ l, meshCurvature m.left a p l) = 2 * Real.pi)
    (hq : (∑ r, meshCurvature m.right b q r) = 2 * Real.pi) :
    (∑ z : m.Glued, (2 * Real.pi - cornerAngle (joinedCorners m a b) (joinCornerData p q) z)) =
      4 * Real.pi := by
  rw [joined_mesh_total_angle, hp, hq]
  ring

end FiniteMesh

section Euler

variable {VL VR EL ER F G : Type*}
  [Fintype VL] [Fintype VR] [Fintype EL] [Fintype ER] [Fintype F] [Fintype G]
  [DecidableEq VL] [DecidableEq VR] [DecidableEq EL] [DecidableEq ER]

private abbrev meshEuler (V E H : Type*) [Fintype V] [Fintype E] [Fintype H] : ℝ :=
  (Fintype.card V : ℝ) - Fintype.card E + Fintype.card H

omit [DecidableEq VL] [DecidableEq EL] in
/-- Matched cells are counted once. With equal boundary vertex and edge counts,
the Euler characteristic is additive when the pieces are glued. -/
theorem joined_mesh_euler (vertices : MeshSeam VL VR) (edges : MeshSeam EL ER)
    (hcount : vertices.right.card = edges.right.card) :
    meshEuler vertices.Glued edges.Glued (F ⊕ G) = meshEuler VL EL F + meshEuler VR ER G := by
  have hv : (Fintype.card vertices.Glued : ℝ) + vertices.right.card =
      Fintype.card VL + Fintype.card VR := by exact_mod_cast vertices.glued_card
  have he : (Fintype.card edges.Glued : ℝ) + edges.right.card =
      Fintype.card EL + Fintype.card ER := by exact_mod_cast edges.glued_card
  unfold meshEuler
  rw [show Fintype.card (F ⊕ G) = Fintype.card F + Fintype.card G from Fintype.card_sum, Nat.cast_add]
  rw [hcount] at hv
  linarith

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P]

/-- With the disk Euler values supplied, the angle-counting route uses each
piece's actual Euclidean angle sum before adding the contributions at the seam. -/
theorem joined_euclidean_mesh_total_from_angle_count (vertices : MeshSeam VL VR) (edges : MeshSeam EL ER)
    (a : F × Fin 3 → VL) (b : G × Fin 3 → VR)
    (ae : F × Fin 3 → EL) (be : G × Fin 3 → ER)
    (p : F → Affine.Triangle ℝ P) (q : G → Affine.Triangle ℝ P)
    (hLeftEdges : ∀ l, incidenceCount ae l = if l ∈ edges.left then 1 else 2)
    (hRightEdges : ∀ r, incidenceCount be r = if r ∈ edges.right then 1 else 2)
    (endLeft : ↥edges.left × Fin 2 → ↥vertices.left) (endRight : ↥edges.right × Fin 2 → ↥vertices.right)
    (hEndLeft : ∀ l, incidenceCount endLeft l = 2) (hEndRight : ∀ r, incidenceCount endRight r = 2)
    (hLeftEuler : meshEuler VL EL F = 1) (hRightEuler : meshEuler VR ER G = 1) :
    (∑ z : vertices.Glued, (2 * Real.pi - cornerAngle (joinedCorners vertices a b)
      (joinCornerData (meshTriangleAngle (V := V) p) (meshTriangleAngle (V := V) q)) z)) = 4 * Real.pi := by
  apply joined_mesh_total_from_angles
  · have h := boundary_euclidean_mesh_defect_sum (V := V) vertices.left edges.left a ae p
      hLeftEdges endLeft hEndLeft
    change _ = 2 * Real.pi * meshEuler VL EL F at h
    rw [hLeftEuler, mul_one] at h
    exact h
  · have h := boundary_euclidean_mesh_defect_sum (V := V) vertices.right edges.right b be q
      hRightEdges endRight hEndRight
    change _ = 2 * Real.pi * meshEuler VR ER G at h
    rw [hRightEuler, mul_one] at h
    exact h

omit [DecidableEq VL] in
/-- With the Euler values of the two disks supplied, the Euler-counting route
uses actual Euclidean faces and the closed mesh degree count. -/
theorem joined_euclidean_mesh_total_from_euler (vertices : MeshSeam VL VR) (edges : MeshSeam EL ER)
    (a : F × Fin 3 → VL) (b : G × Fin 3 → VR)
    (ae : F × Fin 3 → EL) (be : G × Fin 3 → ER)
    (p : F → Affine.Triangle ℝ P) (q : G → Affine.Triangle ℝ P)
    (hLeftEdges : ∀ l, incidenceCount ae l = if l ∈ edges.left then 1 else 2)
    (hRightEdges : ∀ r, incidenceCount be r = if r ∈ edges.right then 1 else 2)
    (endRight : ↥edges.right × Fin 2 → ↥vertices.right)
    (hEndRight : ∀ r, incidenceCount endRight r = 2)
    (hLeftEuler : meshEuler VL EL F = 1) (hRightEuler : meshEuler VR ER G = 1) :
    (∑ z : vertices.Glued, (2 * Real.pi - cornerAngle (joinedCorners vertices a b)
      (joinCornerData (meshTriangleAngle (V := V) p) (meshTriangleAngle (V := V) q)) z)) = 4 * Real.pi := by
  have hfaces (f : F ⊕ G) :
      (∑ i : Fin 3, joinCornerData (meshTriangleAngle (V := V) p) (meshTriangleAngle (V := V) q) (f, i)) =
        Real.pi := by
    cases f with
    | inl f => exact mesh_triangle_angle_sum p f
    | inr g => exact mesh_triangle_angle_sum q g
  have h := closed_angle_defect_sum (joinedCorners vertices a b) (joinedCorners edges ae be)
    (joinCornerData (meshTriangleAngle (V := V) p) (meshTriangleAngle (V := V) q)) hfaces
    (joined_mesh_edge_degree edges ae be hLeftEdges hRightEdges)
  change _ = 2 * Real.pi * meshEuler vertices.Glued edges.Glued (F ⊕ G) at h
  have hcount := boundary_vertex_count_eq vertices.right edges.right endRight hEndRight
  rw [joined_mesh_euler vertices edges hcount, hLeftEuler, hRightEuler] at h
  rw [h]
  ring

end Euler

end
end MathLibrary.Geometry
