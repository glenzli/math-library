import MathLibrary.Geometry.EquilateralMesh
import Mathlib.Analysis.Convex.Join
import Mathlib.Analysis.Normed.Affine.AddTorsor
import Mathlib.Geometry.Euclidean.Triangle

namespace MathLibrary.Geometry

open scoped BigOperators EuclideanGeometry

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MetricSpace P] [NormedAddTorsor V P]

/-- The old endpoint angles are preserved, the apex angle is split, and the
two angles at the inserted point make a straight angle. -/
theorem triangle_edge_split_angles {a b c m : P} (hm : Sbtw ℝ a m b) :
    (∠ c a m = ∠ c a b) ∧ (∠ c b m = ∠ c b a) ∧
      (∠ a c m + ∠ m c b = ∠ a c b) ∧ (∠ a m c + ∠ c m b = Real.pi) := by
  have ha : ∠ c a m = ∠ c a b := hm.angle_eq_right c
  have hb : ∠ c b m = ∠ c b a := hm.symm.angle_eq_right c
  have hmAngle := EuclideanGeometry.angle_add_angle_eq_pi_of_angle_eq_pi c hm.angle₁₂₃_eq_pi
  rw [EuclideanGeometry.angle_comm c m a] at hmAngle
  have old := EuclideanGeometry.angle_add_angle_add_angle_eq_pi c hm.left_ne_right.symm
  have left := EuclideanGeometry.angle_add_angle_add_angle_eq_pi c hm.ne_left
  have right := EuclideanGeometry.angle_add_angle_add_angle_eq_pi c hm.right_ne
  rw [EuclideanGeometry.angle_comm a b c, EuclideanGeometry.angle_comm b c a] at old
  rw [EuclideanGeometry.angle_comm m c a] at left
  rw [EuclideanGeometry.angle_comm m b c, EuclideanGeometry.angle_comm b c m] at right
  exact ⟨ha, hb, by linarith only [ha, hb, hmAngle, old, left, right], hmAngle⟩

/-- Both triangles created by the split are noncollinear. -/
theorem triangle_edge_split_noncollinear {a b c m : P} (hm : Sbtw ℝ a m b)
    (htri : ¬Collinear ℝ ({a, b, c} : Set P)) :
    ¬Collinear ℝ ({a, m, c} : Set P) ∧ ¬Collinear ℝ ({m, b, c} : Set P) := by
  constructor
  · intro hc
    have hc' := hc.mem_affineSpan_of_mem_of_ne (p₁ := a) (p₂ := m) (p₃ := c)
      (by simp) (by simp) (by simp) hm.left_ne
    apply htri
    exact (collinear_insert_insert_of_mem_affineSpan_pair hm.right_mem_affineSpan hc').subset
      (by intro x hx; simp at hx ⊢; rcases hx with rfl | rfl | rfl <;> simp)
  · intro hc
    have hc' := hc.mem_affineSpan_of_mem_of_ne (p₁ := m) (p₂ := b) (p₃ := c)
      (by simp) (by simp) (by simp) hm.ne_right
    have ha' : a ∈ line[ℝ, m, b] := by
      simpa only [Set.pair_comm] using hm.left_mem_affineSpan
    apply htri
    exact (collinear_insert_insert_of_mem_affineSpan_pair ha' hc').subset
      (by intro x hx; simp at hx ⊢; rcases hx with rfl | rfl | rfl <;> simp)

private theorem segment_split_at {a m b : V} (hm : Sbtw ℝ a m b) :
    segment ℝ a b = segment ℝ a m ∪ segment ℝ m b := by
  obtain ⟨t, _, ht⟩ := (sbtw_iff_mem_image_Ioo_and_ne.mp hm).1
  have hmRange : m ∈ Set.range (AffineMap.lineMap a b : ℝ → V) := ⟨t, ht⟩
  refine Set.Subset.antisymm ?_ (Set.union_subset ?_ ?_)
  · rw [← insert_endpoints_openSegment]
    intro p hp
    simp only [Set.mem_insert_iff] at hp
    rcases hp with hp | hp | hp
    · rw [hp]
      exact Or.inl (left_mem_segment ℝ a m)
    · rw [hp]
      exact Or.inr (right_mem_segment ℝ m b)
    · have hsplit := openSegment_subset_union a b hmRange hp
      simp only [Set.mem_insert_iff, Set.mem_union] at hsplit
      rcases hsplit with heq | hp | hp
      · rw [heq]
        exact Or.inl (right_mem_segment ℝ a m)
      · exact Or.inl (openSegment_subset_segment ℝ a m hp)
      · exact Or.inr (openSegment_subset_segment ℝ m b hp)
  · exact (convex_segment (𝕜 := ℝ) a b).segment_subset (left_mem_segment ℝ a b) hm.wbtw.mem_segment
  · exact (convex_segment (𝕜 := ℝ) a b).segment_subset hm.wbtw.mem_segment (right_mem_segment ℝ a b)

/-- The two closed triangles cover exactly the same subset of the Euclidean chart. -/
theorem triangle_edge_split_convexHull {a b c m : V} (hm : Sbtw ℝ a m b) :
    convexHull ℝ ({c, a, b} : Set V) =
      convexHull ℝ ({c, a, m} : Set V) ∪ convexHull ℝ ({c, m, b} : Set V) := by
  rw [convexHull_insert (Set.insert_nonempty a {b}), convexHull_insert (Set.insert_nonempty a {m}),
    convexHull_insert (Set.insert_nonempty m {b}), convexHull_pair, convexHull_pair, convexHull_pair,
    segment_split_at hm, convexJoin_union_right]

/-- The same fractional split on equal-length edge charts leaves the two
corresponding subedges equal in length. -/
theorem triangle_edge_split_shared_lengths {a b a' b' : P} (h : dist a b = dist a' b') (t : ℝ) :
    dist a (AffineMap.lineMap a b t) = dist a' (AffineMap.lineMap a' b' t) ∧
      dist (AffineMap.lineMap a b t) b = dist (AffineMap.lineMap a' b' t) b' := by
  constructor
  · rw [dist_left_lineMap, dist_left_lineMap, h]
  · rw [dist_lineMap_right, dist_lineMap_right, h]

/-- The two affine triangles inside the original face, ordered as `amc` and `mbc`. -/
def splitTriangle (s : Affine.Triangle ℝ P) (m : P) (hm : Sbtw ℝ (s.points 0) m (s.points 1)) :
    Bool → Affine.Triangle ℝ P :=
  let htri := (affineIndependent_iff_not_collinear_of_ne (k := ℝ)
    (by decide : (0 : Fin 3) ≠ 1) (by decide : (0 : Fin 3) ≠ 2)
    (by decide : (1 : Fin 3) ≠ 2)).mp s.independent
  let h := triangle_edge_split_noncollinear hm htri
  fun side =>
    match side with
    | false => ⟨![s.points 0, m, s.points 2], affineIndependent_iff_not_collinear_set.mpr h.1⟩
    | true => ⟨![m, s.points 1, s.points 2], affineIndependent_iff_not_collinear_set.mpr h.2⟩

/-- The two shared vertices `a,b` are labeled `0,1`; the two apices are `2,3`. -/
def unsplitPatchCorner (c : Fin 2 × Fin 3) : Fin 4 :=
  ![0, 1, c.1.natAdd 2] c.2

/-- The new vertex `m` is `none`; each old corner label is embedded by `some`. -/
def splitPatchCorner (c : (Fin 2 × Bool) × Fin 3) : Option (Fin 4) :=
  match c.1.2 with
  | false => ![some 0, none, some (c.1.1.natAdd 2)] c.2
  | true => ![none, some 1, some (c.1.1.natAdd 2)] c.2

def splitPatchFaceVertices (f : Fin 2 × Bool) : Finset (Option (Fin 4)) :=
  Finset.univ.image (fun j => splitPatchCorner (f, j))

def splitPatchNewEdge (v : Fin 4) : Finset (Option (Fin 4)) := {none, some v}

theorem split_patch_new_edges_distinct : Function.Injective splitPatchNewEdge := by
  decide

theorem split_patch_two_faces_per_new_edge (v : Fin 4) :
    (Finset.univ.filter (fun f => splitPatchNewEdge v ⊆ splitPatchFaceVertices f)).card = 2 := by
  exact (by decide : ∀ v, (Finset.univ.filter (fun f =>
    splitPatchNewEdge v ⊆ splitPatchFaceVertices f)).card = 2) v

private def unsplitPatchFaceVertices (f : Fin 2) : Finset (Fin 4) :=
  Finset.univ.image (fun j => unsplitPatchCorner (f, j))

/-- Edges away from the old split edge have the same incidence in the patch. -/
theorem split_patch_preserves_old_edge_faces {i j : Fin 4} (hne : i ≠ j)
    (hbase : ({i, j} : Finset (Fin 4)) ≠ {0, 1}) :
    (Finset.univ.filter (fun f => {some i, some j} ⊆ splitPatchFaceVertices f)).card =
      (Finset.univ.filter (fun f => {i, j} ⊆ unsplitPatchFaceVertices f)).card := by
  exact (by decide : ∀ i j, i ≠ j → ({i, j} : Finset (Fin 4)) ≠ {0, 1} →
    (Finset.univ.filter (fun f => {some i, some j} ⊆ splitPatchFaceVertices f)).card =
    (Finset.univ.filter (fun f => {i, j} ⊆ unsplitPatchFaceVertices f)).card) i j hne hbase

def splitPatchLinkVertices : Fin 4 → Fin 4 := ![0, 2, 1, 3]

def splitPatchLinkFaces : Fin 4 → Fin 2 × Bool := ![(0, false), (0, true), (1, true), (1, false)]

/-- The inserted vertex has a four-cycle link through `a,c,b,d`. -/
theorem split_patch_new_vertex_link (i : Fin 4) :
    splitPatchFaceVertices (splitPatchLinkFaces i) =
      {none, some (splitPatchLinkVertices i), some (splitPatchLinkVertices (i + 1))} := by
  exact (by decide : ∀ i, splitPatchFaceVertices (splitPatchLinkFaces i) =
    {none, some (splitPatchLinkVertices i), some (splitPatchLinkVertices (i + 1))}) i

def splitPatchTriangles (triangles : Fin 2 → Affine.Triangle ℝ P) (m : Fin 2 → P)
    (hm : ∀ f, Sbtw ℝ ((triangles f).points 0) (m f) ((triangles f).points 1))
    (f : Fin 2 × Bool) : Affine.Triangle ℝ P :=
  splitTriangle (V := V) (triangles f.1) (m f.1) (hm f.1) f.2

private theorem one_face_angle_accounting (triangles : Fin 2 → Affine.Triangle ℝ P)
    (m : Fin 2 → P) (hm : ∀ f, Sbtw ℝ ((triangles f).points 0) (m f) ((triangles f).points 1))
    (f : Fin 2) (v : Option (Fin 4)) :
    (∑ side : Bool, ∑ j : Fin 3, if splitPatchCorner ((f, side), j) = v then
      meshTriangleAngle (V := V) (splitPatchTriangles (V := V) triangles m hm)
        ((f, side), j) else 0) =
    match v with
    | none => Real.pi
    | some u => ∑ j : Fin 3, if unsplitPatchCorner (f, j) = u then
        meshTriangleAngle (V := V) triangles (f, j) else 0 := by
  let a := (triangles f).points 0
  let b := (triangles f).points 1
  let c := (triangles f).points 2
  obtain ⟨ha, hb, hc, hn⟩ := triangle_edge_split_angles (c := c) (hm f)
  have ha' : ∠ (m f) a c = ∠ b a c := by
    rw [EuclideanGeometry.angle_comm (m f) a c, EuclideanGeometry.angle_comm b a c]
    exact ha
  have hb' : ∠ c b (m f) = ∠ c b a := hb
  have hc' : ∠ a c (m f) + ∠ (m f) c b = ∠ a c b := hc
  have hn' : ∠ b (m f) c + ∠ c (m f) a = Real.pi := by
    rw [EuclideanGeometry.angle_comm b (m f) c, EuclideanGeometry.angle_comm c (m f) a, add_comm]
    exact hn
  cases v with
  | none =>
    simpa [Fintype.sum_bool, Fin.sum_univ_three, splitPatchCorner, meshTriangleAngle,
      splitPatchTriangles, splitTriangle] using hn'
  | some v =>
    simp only [Fintype.sum_bool, Fin.sum_univ_three]
    change
      ((if (none : Option (Fin 4)) = some v then ∠ b (m f) c else 0) +
        (if some 1 = some v then ∠ c b (m f) else 0) +
        (if some (f.natAdd 2) = some v then ∠ (m f) c b else 0)) +
      ((if some 0 = some v then ∠ (m f) a c else 0) +
        (if (none : Option (Fin 4)) = some v then ∠ c (m f) a else 0) +
        (if some (f.natAdd 2) = some v then ∠ a c (m f) else 0)) =
      (if 0 = v then ∠ b a c else 0) + (if 1 = v then ∠ c b a else 0) +
        (if f.natAdd 2 = v then ∠ a c b else 0)
    have hnone : (none : Option (Fin 4)) ≠ some v := by simp
    simp only [if_neg hnone, Option.some.injEq, zero_add, add_zero, ha', hb']
    by_cases h : f.natAdd 2 = v
    · simp only [if_pos h]
      linarith only [hc']
    · simp only [if_neg h, add_zero]
      exact add_comm _ _

/-- The angle sum at a vertex written as an indicator sum over all corners. -/
theorem cornerAngle_eq_sum_ite {F A : Type*} [Fintype F] [DecidableEq A]
    (vertex : F × Fin 3 → A) (angle : F × Fin 3 → ℝ) (v : A) :
    cornerAngle vertex angle v = ∑ c, if vertex c = v then angle c else 0 := by
  unfold cornerAngle
  rw [← Finset.sum_filter]
  congr 1
  apply Finset.filter_congr_decidable

/-- The original two local Euclidean triangles and all four split triangles
give the same contribution at each old vertex, and a full turn at `m`. -/
theorem edge_split_patch_angles (triangles : Fin 2 → Affine.Triangle ℝ P)
    (m : Fin 2 → P) (hm : ∀ f, Sbtw ℝ ((triangles f).points 0) (m f) ((triangles f).points 1))
    (v : Option (Fin 4)) :
    cornerAngle splitPatchCorner
      (meshTriangleAngle (V := V) (splitPatchTriangles (V := V) triangles m hm)) v =
      match v with
      | none => 2 * Real.pi
      | some u => cornerAngle unsplitPatchCorner (meshTriangleAngle triangles) u := by
  rw [cornerAngle_eq_sum_ite, Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine (Finset.sum_congr rfl (fun f _ => one_face_angle_accounting triangles m hm f v)).trans ?_
  cases v with
  | none => simp [nsmul_eq_mul]
  | some v =>
    dsimp only
    rw [cornerAngle_eq_sum_ite, Fintype.sum_prod_type]

/-- Any contributions from the unchanged faces can be added to the two local
patches without affecting equality of the defects at the old vertices. -/
theorem edge_split_patch_defects (triangles : Fin 2 → Affine.Triangle ℝ P)
    (m : Fin 2 → P) (hm : ∀ f, Sbtw ℝ ((triangles f).points 0) (m f) ((triangles f).points 1))
    (otherAngles : Fin 4 → ℝ) :
    let before := cornerAngle unsplitPatchCorner (meshTriangleAngle (V := V) triangles)
    let after := cornerAngle splitPatchCorner
      (meshTriangleAngle (V := V) (splitPatchTriangles (V := V) triangles m hm))
    (∀ v, 2 * Real.pi - (otherAngles v + after (some v)) =
      2 * Real.pi - (otherAngles v + before v)) ∧ 2 * Real.pi - after none = 0 := by
  dsimp
  constructor
  · intro v
    rw [edge_split_patch_angles triangles m hm (some v)]
  · rw [edge_split_patch_angles triangles m hm none, sub_self]

/-- Remove the old edge and add the two pieces and the two internal spokes. -/
abbrev splitEdgeSet {Edge : Type*} [Fintype Edge] [DecidableEq Edge] (ab : Edge) :=
  ↥((Finset.univ : Finset Edge).erase ab) ⊕ Fin 4

/-- Replace the two incident faces by the four split faces. -/
abbrev splitFaceSet {Face : Type*} [Fintype Face] [DecidableEq Face] (removed : Fin 2 ↪ Face) :=
  ↥((Finset.univ : Finset Face) \ Finset.univ.map removed) ⊕ (Fin 2 × Bool)

theorem edge_split_cardinality_changes {Vertex Edge Face : Type*}
    [Fintype Vertex] [Fintype Edge] [DecidableEq Edge] [Fintype Face] [DecidableEq Face]
    (ab : Edge) (removed : Fin 2 ↪ Face) :
    Fintype.card (Option Vertex) = Fintype.card Vertex + 1 ∧
      Fintype.card (splitEdgeSet ab) = Fintype.card Edge + 3 ∧
      Fintype.card (splitFaceSet removed) = Fintype.card Face + 2 := by
  have hEdge : ((Finset.univ : Finset Edge).erase ab).card + 1 = Fintype.card Edge :=
    Finset.card_erase_add_one (Finset.mem_univ ab)
  have hFace : ((Finset.univ : Finset Face) \ Finset.univ.map removed).card + 2 = Fintype.card Face := by
    simpa only [Finset.card_map, Finset.card_univ, Fintype.card_fin] using
      Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (Finset.univ.map removed))
  refine ⟨Fintype.card_option, ?_, ?_⟩
  · change Fintype.card (↥((Finset.univ : Finset Edge).erase ab) ⊕ Fin 4) = _
    rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_fin]
    omega
  · change Fintype.card (↥((Finset.univ : Finset Face) \ Finset.univ.map removed) ⊕ (Fin 2 × Bool)) = _
    rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    omega

theorem edge_split_euler_unchanged {Vertex Edge Face : Type*}
    [Fintype Vertex] [Fintype Edge] [DecidableEq Edge] [Fintype Face] [DecidableEq Face]
    (ab : Edge) (removed : Fin 2 ↪ Face) :
    (Fintype.card (Option Vertex) : ℤ) - Fintype.card (splitEdgeSet ab) +
      Fintype.card (splitFaceSet removed) =
        (Fintype.card Vertex : ℤ) - Fintype.card Edge + Fintype.card Face := by
  obtain ⟨hV, hE, hF⟩ := edge_split_cardinality_changes (Vertex := Vertex) ab removed
  push_cast [hV, hE, hF]
  ring

end MathLibrary.Geometry
