import MathLibrary.Geometry.ClosedEquilateralExamples
import MathLibrary.Geometry.MeshFaceRemoval
import Mathlib.Analysis.Convex.GaugeRescale
import Mathlib.Analysis.Convex.Combination

namespace MathLibrary.Geometry

open Bornology Metric Set
open scoped BigOperators

noncomputable section

private abbrev FlatPlane := EuclideanSpace ℝ (Fin 2)
private abbrev TetraSpace := EuclideanSpace ℝ (Fin 4)

private def flatReferenceTriangle : Set FlatPlane :=
  {p | 0 ≤ p 0 ∧ 0 ≤ p 1 ∧ p 0 + p 1 ≤ 1}

private def flatTriangleInterior : Set FlatPlane :=
  {p | 0 < p 0 ∧ 0 < p 1 ∧ p 0 + p 1 < 1}

private theorem flat_triangle_closed : IsClosed flatReferenceTriangle := by
  change IsClosed ({p : FlatPlane | 0 ≤ p 0} ∩ ({p : FlatPlane | 0 ≤ p 1} ∩
    {p : FlatPlane | p 0 + p 1 ≤ 1}))
  exact (isClosed_le continuous_const (by fun_prop)).inter
    ((isClosed_le continuous_const (by fun_prop)).inter (isClosed_le (by fun_prop) continuous_const))

private theorem flat_triangle_convex : Convex ℝ flatReferenceTriangle := by
  intro x hx y hy a b ha hb hab
  change 0 ≤ a * x 0 + b * y 0 ∧ 0 ≤ a * x 1 + b * y 1 ∧
    (a * x 0 + b * y 0) + (a * x 1 + b * y 1) ≤ 1
  refine ⟨add_nonneg (mul_nonneg ha hx.1) (mul_nonneg hb hy.1),
    add_nonneg (mul_nonneg ha hx.2.1) (mul_nonneg hb hy.2.1), ?_⟩
  linarith [mul_le_mul_of_nonneg_left hx.2.2 ha, mul_le_mul_of_nonneg_left hy.2.2 hb]

private theorem flat_triangle_interior_nonempty : (interior flatReferenceTriangle).Nonempty := by
  have ho : IsOpen flatTriangleInterior := by
    change IsOpen ({p : FlatPlane | 0 < p 0} ∩ ({p : FlatPlane | 0 < p 1} ∩
      {p : FlatPlane | p 0 + p 1 < 1}))
    exact (isOpen_lt continuous_const (by fun_prop)).inter
      ((isOpen_lt continuous_const (by fun_prop)).inter (isOpen_lt (by fun_prop) continuous_const))
  have hs : flatTriangleInterior ⊆ flatReferenceTriangle := by
    intro p h
    exact ⟨h.1.le, h.2.1.le, h.2.2.le⟩
  refine ⟨WithLp.toLp 2 ![1 / 3, 1 / 3], interior_maximal hs ho ?_⟩
  change (0 : ℝ) < 1 / 3 ∧ 0 < 1 / 3 ∧ 1 / 3 + 1 / 3 < 1
  norm_num

private theorem flat_triangle_bounded : IsBounded flatReferenceTriangle := by
  apply (Metric.isBounded_iff_subset_closedBall (0 : FlatPlane)).2
  refine ⟨2, ?_⟩
  intro p h
  have h0 := h.1
  have h1 := h.2.1
  have hsum := h.2.2
  change dist p 0 ≤ 2
  rw [dist_zero_right, ← sq_le_sq₀ (norm_nonneg _) (by norm_num), EuclideanSpace.norm_sq_eq,
    Fin.sum_univ_two]
  simp only [Real.norm_eq_abs, sq_abs]
  change p 0 ^ 2 + p 1 ^ 2 ≤ (2 : ℝ) ^ 2
  have h0' : 0 ≤ 1 - p 0 := by linarith
  have h1' : 0 ≤ 1 - p 1 := by linarith
  nlinarith [mul_nonneg h0 h0', mul_nonneg h1 h1']

private def remainingBarycentricWeights : Set (Fin 4 → ℝ) :=
  {w | (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧ ∃ j : Fin 3, w j.castSucc = 0}

private def flattenBarycentric (w : Fin 4 → ℝ) : FlatPlane :=
  WithLp.toLp 2 ![w 1 + w 3 / 3, w 2 + w 3 / 3]

private def flatBarycentric (p : FlatPlane) : Fin 3 → ℝ := ![1 - p 0 - p 1, p 0, p 1]

private def lowestBarycentric (p : FlatPlane) : ℝ :=
  min (flatBarycentric p 0) (min (flatBarycentric p 1) (flatBarycentric p 2))

private def liftFlatBarycentric (p : FlatPlane) : Fin 4 → ℝ :=
  ![flatBarycentric p 0 - lowestBarycentric p,
    flatBarycentric p 1 - lowestBarycentric p,
    flatBarycentric p 2 - lowestBarycentric p, 3 * lowestBarycentric p]

private theorem flatten_mem_triangle {w : Fin 4 → ℝ} (hw : w ∈ remainingBarycentricWeights) :
    flattenBarycentric w ∈ flatReferenceTriangle := by
  have h0 := hw.1 0
  have h1 := hw.1 1
  have h2 := hw.1 2
  have h3 := hw.1 3
  have hsum := hw.2.1
  rw [Fin.sum_univ_four] at hsum
  change 0 ≤ w 1 + w 3 / 3 ∧ 0 ≤ w 2 + w 3 / 3 ∧ (w 1 + w 3 / 3) + (w 2 + w 3 / 3) ≤ 1
  exact ⟨by linarith, by linarith, by linarith⟩

private theorem lowest_barycentric_attained (p : FlatPlane) :
    ∃ j : Fin 3, lowestBarycentric p = flatBarycentric p j := by
  rcases min_choice (flatBarycentric p 0) (min (flatBarycentric p 1) (flatBarycentric p 2)) with h | h
  · exact ⟨0, h⟩
  rcases min_choice (flatBarycentric p 1) (flatBarycentric p 2) with h' | h'
  · exact ⟨1, h.trans h'⟩
  · exact ⟨2, h.trans h'⟩

private theorem lift_mem_remaining {p : FlatPlane} (hp : p ∈ flatReferenceTriangle) :
    liftFlatBarycentric p ∈ remainingBarycentricWeights := by
  have hb (j : Fin 3) : 0 ≤ flatBarycentric p j := by
    fin_cases j
    · change 0 ≤ 1 - p 0 - p 1
      linarith [hp.2.2]
    · exact hp.1
    · exact hp.2.1
  have hl (j : Fin 3) : lowestBarycentric p ≤ flatBarycentric p j := by
    fin_cases j
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · exact (min_le_right _ _).trans (min_le_right _ _)
  have hlow : 0 ≤ lowestBarycentric p := le_min (hb 0) (le_min (hb 1) (hb 2))
  constructor
  · intro j
    fin_cases j
    · exact sub_nonneg.mpr (hl 0)
    · exact sub_nonneg.mpr (hl 1)
    · exact sub_nonneg.mpr (hl 2)
    · exact mul_nonneg (by norm_num) hlow
  constructor
  · rw [Fin.sum_univ_four]
    change (1 - p 0 - p 1 - lowestBarycentric p) + (p 0 - lowestBarycentric p) +
      (p 1 - lowestBarycentric p) + 3 * lowestBarycentric p = 1
    ring
  · obtain ⟨j, hj⟩ := lowest_barycentric_attained p
    refine ⟨j, ?_⟩
    have h : liftFlatBarycentric p j.castSucc = flatBarycentric p j - lowestBarycentric p := by
      fin_cases j <;> rfl
    rw [h, hj, sub_self]

private theorem flatten_lift_barycentric (p : FlatPlane) :
    flattenBarycentric (liftFlatBarycentric p) = p := by
  ext i
  fin_cases i
  · change (p 0 - lowestBarycentric p) + 3 * lowestBarycentric p / 3 = p 0
    ring
  · change (p 1 - lowestBarycentric p) + 3 * lowestBarycentric p / 3 = p 1
    ring

private theorem lift_flatten_barycentric {w : Fin 4 → ℝ} (hw : w ∈ remainingBarycentricWeights) :
    liftFlatBarycentric (flattenBarycentric w) = w := by
  have hsum := hw.2.1
  rw [Fin.sum_univ_four] at hsum
  let p := flattenBarycentric w
  have h0 : flatBarycentric p 0 = w 0 + w 3 / 3 := by
    change 1 - (w 1 + w 3 / 3) - (w 2 + w 3 / 3) = _
    linarith
  have h1 : flatBarycentric p 1 = w 1 + w 3 / 3 := rfl
  have h2 : flatBarycentric p 2 = w 2 + w 3 / 3 := rfl
  have hmin : min (w 0) (min (w 1) (w 2)) = 0 := by
    obtain ⟨i, hi⟩ := hw.2.2
    fin_cases i
    · change w 0 = 0 at hi
      rw [hi, min_eq_left (le_min (hw.1 1) (hw.1 2))]
    · change w 1 = 0 at hi
      rw [hi, min_eq_left (hw.1 2), min_eq_right (hw.1 0)]
    · change w 2 = 0 at hi
      rw [hi, min_eq_right (hw.1 1), min_eq_right (hw.1 0)]
  have hlow : lowestBarycentric p = w 3 / 3 := by
    rw [lowestBarycentric, h0, h1, h2, min_add_add_right, min_add_add_right, hmin, zero_add]
  funext i
  fin_cases i
  · change flatBarycentric p 0 - lowestBarycentric p = w 0
    rw [h0, hlow, add_sub_cancel_right]
  · change flatBarycentric p 1 - lowestBarycentric p = w 1
    rw [h1, hlow, add_sub_cancel_right]
  · change flatBarycentric p 2 - lowestBarycentric p = w 2
    rw [h2, hlow, add_sub_cancel_right]
  · change 3 * lowestBarycentric p = w 3
    rw [hlow]
    ring

private def tetScale : ℝ := Real.sqrt 2 / 2

private theorem tet_scale_pos : 0 < tetScale := by
  unfold tetScale
  positivity

private def tetraWeights (x : TetraSpace) : Fin 4 → ℝ := fun i => x i / tetScale

private def tetraPointFromWeights (w : Fin 4 → ℝ) : TetraSpace :=
  WithLp.toLp 2 (fun i => tetScale * w i)

private theorem tetra_weights_point (w : Fin 4 → ℝ) :
    tetraWeights (tetraPointFromWeights w) = w := by
  funext i
  change tetScale * w i / tetScale = _
  field_simp [tet_scale_pos.ne']

private theorem tetra_point_weights (x : TetraSpace) :
    tetraPointFromWeights (tetraWeights x) = x := by
  ext i
  change tetScale * (x i / tetScale) = _
  exact mul_div_cancel₀ _ tet_scale_pos.ne'

private theorem tetra_vertex_coordinate (i j : Fin 4) :
    (unitRegularTetrahedron.points i) j = if i = j then tetScale else 0 := by
  change tetScale * (EuclideanSpace.basisFun (Fin 4) ℝ i) j = _
  rw [EuclideanSpace.basisFun_apply, PiLp.single_apply]
  by_cases h : i = j
  · subst j
    simp
  · simp [h, Ne.symm h]

private theorem tetra_vertex_weights (i j : Fin 4) :
    tetraWeights (unitRegularTetrahedron.points i) j = if i = j then 1 else 0 := by
  unfold tetraWeights
  rw [tetra_vertex_coordinate]
  by_cases h : i = j <;> simp [h, tet_scale_pos.ne']

private theorem tetra_point_weighted_sum (w : Fin 4 → ℝ) :
    (∑ i, w i • unitRegularTetrahedron.points i) = tetraPointFromWeights w := by
  ext j
  change EuclideanSpace.proj j (∑ i, w i • unitRegularTetrahedron.points i) = tetScale * w j
  simp only [map_sum, map_smul, smul_eq_mul]
  change (∑ i, w i * (unitRegularTetrahedron.points i) j) = _
  rw [Finset.sum_eq_single j]
  · rw [tetra_vertex_coordinate, if_pos rfl, mul_comm]
  · intro i _ hi
    rw [tetra_vertex_coordinate, if_neg hi, mul_zero]
  · simp

private def tetraFaceHull (f : Fin 4) : Set TetraSpace :=
  convexHull ℝ (Set.range (unitTetrahedronFace f).points)

private def tetraFaceWeightRegion (f : Fin 4) : Set TetraSpace :=
  {x | (∀ i, 0 ≤ tetraWeights x i) ∧ (∑ i, tetraWeights x i) = 1 ∧ tetraWeights x f = 0}

private theorem tetra_face_weight_region_convex (f : Fin 4) : Convex ℝ (tetraFaceWeightRegion f) := by
  intro x hx y hy a b ha hb hab
  have hx' := hx.1
  have hy' := hy.1
  have hsumx := hx.2.1
  have hsumy := hy.2.1
  have hxf := hx.2.2
  have hyf := hy.2.2
  have he (j : Fin 4) : tetraWeights (a • x + b • y) j = a * tetraWeights x j + b * tetraWeights y j := by
    change (a * x j + b * y j) / tetScale = a * (x j / tetScale) + b * (y j / tetScale)
    ring
  change (∀ i, 0 ≤ tetraWeights (a • x + b • y) i) ∧
    (∑ i, tetraWeights (a • x + b • y) i) = 1 ∧ tetraWeights (a • x + b • y) f = 0
  simp only [he, Finset.sum_add_distrib, ← Finset.mul_sum, hsumx, hsumy, mul_one, hab,
    hxf, hyf, mul_zero, add_zero, and_true]
  exact fun i => add_nonneg (mul_nonneg ha (hx' i)) (mul_nonneg hb (hy' i))

private theorem tetra_face_hull_eq_weight_region (f : Fin 4) : tetraFaceHull f = tetraFaceWeightRegion f := by
  apply Set.Subset.antisymm
  · apply convexHull_min _ (tetra_face_weight_region_convex f)
    rintro _ ⟨j, rfl⟩
    rw [unit_tetrahedron_face_point]
    change (∀ i, 0 ≤ tetraWeights (unitRegularTetrahedron.points (f.succAbove j)) i) ∧
      (∑ i, tetraWeights (unitRegularTetrahedron.points (f.succAbove j)) i) = 1 ∧
      tetraWeights (unitRegularTetrahedron.points (f.succAbove j)) f = 0
    simp only [tetra_vertex_weights, Fin.succAbove_ne, if_false, and_true]
    constructor
    · intro i
      split <;> positivity
    · rw [Finset.sum_eq_single (f.succAbove j)]
      · rw [if_pos rfl]
      · intro i _ hi
        rw [if_neg (Ne.symm hi)]
      · simp
  · intro x hx
    let w := tetraWeights x
    have hsumle : (∑ i ∈ Finset.univ.erase f, w i) = ∑ i, w i := by
      apply Finset.sum_subset (Finset.subset_univ _)
      intro i _ hi
      have hif : i = f := by simpa using hi
      simpa only [hif] using hx.2.2
    have hsubset (i : Fin 4) (hi : i ∈ Finset.univ.erase f) :
        unitRegularTetrahedron.points i ∈ tetraFaceHull f := by
      have hx0 : i ≠ f := (Finset.mem_erase.mp hi).1
      have existsCorner : ∀ (a i : Fin 4), i ≠ a → ∃ j : Fin 3, a.succAbove j = i := by decide
      obtain ⟨j, hj⟩ := existsCorner f i hx0
      apply subset_convexHull ℝ _
      exact ⟨j, by rw [unit_tetrahedron_face_point]; exact congrArg unitRegularTetrahedron.points hj⟩
    have hmem := (convex_convexHull ℝ (Set.range (unitTetrahedronFace f).points)).sum_mem
      (fun i _ => hx.1 i) (hsumle.trans hx.2.1) hsubset
    have hs : (∑ i ∈ Finset.univ.erase f, w i • unitRegularTetrahedron.points i) =
        ∑ i, w i • unitRegularTetrahedron.points i := by
      apply Finset.sum_subset (Finset.subset_univ _)
      intro i _ hi
      have eq : i = f := by simpa using hi
      subst i
      rw [show w f = 0 from hx.2.2, zero_smul]
    rw [hs, tetra_point_weighted_sum, tetra_point_weights] at hmem
    exact hmem

/-- The union of the three actual faces left after removing the face opposite vertex three. -/
def remainingTetrahedronFaces : Set TetraSpace :=
  ⋃ f : {i : Fin 4 // i ≠ 3}, tetraFaceHull f.val

private theorem mem_remaining_tetrahedron_faces (x : TetraSpace) :
    x ∈ remainingTetrahedronFaces ↔ tetraWeights x ∈ remainingBarycentricWeights := by
  have hc : ∀ f : Fin 4, f ≠ 3 ↔ ∃ j : Fin 3, j.castSucc = f := by decide
  constructor
  · intro h
    obtain ⟨f, hf⟩ := Set.mem_iUnion.mp h
    rw [tetra_face_hull_eq_weight_region] at hf
    obtain ⟨j, hj⟩ := (hc f).mp f.property
    exact ⟨hf.1, hf.2.1, j, hj.symm ▸ hf.2.2⟩
  · rintro ⟨h0, h1, j, hj⟩
    have hne : j.castSucc ≠ (3 : Fin 4) := (hc _).2 ⟨j, rfl⟩
    refine Set.mem_iUnion.mpr ⟨⟨j.castSucc, hne⟩, ?_⟩
    rw [tetra_face_hull_eq_weight_region]
    exact ⟨h0, h1, hj⟩

private theorem remaining_tetrahedron_faces_compact : IsCompact remainingTetrahedronFaces :=
  isCompact_iUnion (fun f => (Set.finite_range (unitTetrahedronFace f.val).points).isCompact_convexHull ℝ)

private def remainingTetrahedronFlatten : remainingTetrahedronFaces ≃ flatReferenceTriangle where
  toFun x := ⟨flattenBarycentric (tetraWeights x.val), flatten_mem_triangle
    ((mem_remaining_tetrahedron_faces _).mp x.property)⟩
  invFun p := ⟨tetraPointFromWeights (liftFlatBarycentric p.val), by
    apply (mem_remaining_tetrahedron_faces _).mpr
    rw [tetra_weights_point]
    exact lift_mem_remaining p.property⟩
  left_inv x := by
    apply Subtype.ext
    change tetraPointFromWeights (liftFlatBarycentric (flattenBarycentric (tetraWeights x.val))) = x.val
    rw [lift_flatten_barycentric ((mem_remaining_tetrahedron_faces _).mp x.property), tetra_point_weights]
  right_inv p := by
    apply Subtype.ext
    change flattenBarycentric (tetraWeights (tetraPointFromWeights (liftFlatBarycentric p.val))) = p.val
    rw [tetra_weights_point, flatten_lift_barycentric]

private def remainingTetrahedronTriangleHomeomorph : remainingTetrahedronFaces ≃ₜ flatReferenceTriangle := by
  have hcont : Continuous (fun x : TetraSpace => flattenBarycentric (tetraWeights x)) := by
    unfold flattenBarycentric tetraWeights
    apply (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp
    apply continuous_pi
    intro i
    fin_cases i
    · change Continuous (fun x : TetraSpace => x 1 / tetScale + (x 3 / tetScale) / 3)
      fun_prop
    · change Continuous (fun x : TetraSpace => x 2 / tetScale + (x 3 / tetScale) / 3)
      fun_prop
  letI := isCompact_iff_compactSpace.1 remaining_tetrahedron_faces_compact
  exact Continuous.homeoOfEquivCompactToT2 (f := remainingTetrahedronFlatten)
    ((hcont.comp continuous_subtype_val).subtype_mk _)

/-- These three faces are homeomorphic to a genuine Euclidean closed unit disk. -/
theorem remaining_tetrahedron_faces_is_disk :
    Nonempty (remainingTetrahedronFaces ≃ₜ closedBall (0 : FlatPlane) 1) := by
  obtain ⟨e, _, he, _⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall
    flat_triangle_convex flat_triangle_interior_nonempty flat_triangle_bounded
  rw [flat_triangle_closed.closure_eq] at he
  exact ⟨remainingTetrahedronTriangleHomeomorph.trans ((e.image _).trans (Homeomorph.setCongr he))⟩

private def flatAxis (i : Fin 2) : Fin 4 := ![1, 2] i

private theorem tetra_flatten_apply (x : TetraSpace) (i : Fin 2) :
    flattenBarycentric (tetraWeights x) i = x (flatAxis i) / tetScale + (x 3 / tetScale) / 3 := by
  fin_cases i <;> rfl

private def tetraLinearFlatten : TetraSpace →ₗ[ℝ] FlatPlane where
  toFun x := flattenBarycentric (tetraWeights x)
  map_add' x y := by
    ext i
    change flattenBarycentric (tetraWeights (x + y)) i =
      flattenBarycentric (tetraWeights x) i + flattenBarycentric (tetraWeights y) i
    have h (j : Fin 4) : (x + y) j = x j + y j := rfl
    simp only [tetra_flatten_apply, h]
    ring
  map_smul' a x := by
    ext i
    change flattenBarycentric (tetraWeights (a • x)) i = a * flattenBarycentric (tetraWeights x) i
    have h (j : Fin 4) : (a • x) j = a * x j := rfl
    simp only [tetra_flatten_apply, h]
    ring

private def flattenedTetraVertex (i : Fin 4) : FlatPlane :=
  ![0, WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![0, 1], WithLp.toLp 2 ![1 / 3, 1 / 3]] i

private theorem tetra_flatten_vertex (i : Fin 4) :
    tetraLinearFlatten (unitRegularTetrahedron.points i) = flattenedTetraVertex i := by
  ext j
  change flattenBarycentric (tetraWeights (unitRegularTetrahedron.points i)) j = (flattenedTetraVertex i) j
  have h0 : flattenBarycentric (tetraWeights (unitRegularTetrahedron.points i)) 0 =
      (if i = 1 then 1 else 0) + (if i = 3 then 1 else 0) / 3 := by
    change tetraWeights (unitRegularTetrahedron.points i) 1 +
      tetraWeights (unitRegularTetrahedron.points i) 3 / 3 = _
    rw [tetra_vertex_weights, tetra_vertex_weights]
  have h1 : flattenBarycentric (tetraWeights (unitRegularTetrahedron.points i)) 1 =
      (if i = 2 then 1 else 0) + (if i = 3 then 1 else 0) / 3 := by
    change tetraWeights (unitRegularTetrahedron.points i) 2 +
      tetraWeights (unitRegularTetrahedron.points i) 3 / 3 = _
    rw [tetra_vertex_weights, tetra_vertex_weights]
  fin_cases j
  · change flattenBarycentric (tetraWeights (unitRegularTetrahedron.points i)) 0 = (flattenedTetraVertex i) 0
    rw [h0]
    fin_cases i <;> norm_num [flattenedTetraVertex, Fin.ext_iff]
  · change flattenBarycentric (tetraWeights (unitRegularTetrahedron.points i)) 1 = (flattenedTetraVertex i) 1
    rw [h1]
    fin_cases i <;> norm_num [flattenedTetraVertex, Fin.ext_iff]

/-- The flattening sends the retained faces to the three triangles obtained by
joining the center to the corners of the planar reference triangle. -/
theorem tetra_disk_flattened_face (f : Fin 3) :
    tetraLinearFlatten '' tetraFaceHull f.castSucc =
      convexHull ℝ (Set.range (fun i => flattenedTetraVertex (tetrahedronCorner (f.castSucc, i)))) := by
  have h : tetraLinearFlatten ∘ (unitTetrahedronFace f.castSucc).points =
      fun i => flattenedTetraVertex (tetrahedronCorner (f.castSucc, i)) := by
    funext i
    rw [Function.comp_apply, unit_tetrahedron_face_point, tetra_flatten_vertex]
  rw [tetraFaceHull, tetraLinearFlatten.image_convexHull, ← Set.range_comp, h]

/-- The three retained unit equilateral faces. -/
def tetraDiskTriangle (f : Fin 3) : Affine.Triangle ℝ TetraSpace := unitTetrahedronFace f.castSucc

def tetraDiskVertex (c : Fin 3 × Fin 3) : Fin 4 := tetrahedronCorner (c.1.castSucc, c.2)

private abbrev TetraDiskEdge := {e : Fin 4 × Fin 4 // e.1 < e.2}

private def tetraDiskEdge (c : Fin 3 × Fin 3) : TetraDiskEdge :=
  let a := tetraDiskVertex (c.1, c.2 + 1)
  let b := tetraDiskVertex (c.1, c.2 + 2)
  ⟨(min a b, max a b), (by decide : ∀ c : Fin 3 × Fin 3,
    min (tetraDiskVertex (c.1, c.2 + 1)) (tetraDiskVertex (c.1, c.2 + 2)) <
      max (tetraDiskVertex (c.1, c.2 + 1)) (tetraDiskVertex (c.1, c.2 + 2))) c⟩

private def diskEdgeEndpoint (e : TetraDiskEdge) (j : Fin 2) : Fin 4 :=
  if j = 0 then e.val.1 else e.val.2

private def computableIncidence {A B : Type*} [Fintype A] [DecidableEq B] (f : A → B) (b : B) : ℕ :=
  (Finset.univ.filter fun a => f a = b).card

private theorem incidence_eq_computable {A B : Type*} [Fintype A] [DecidableEq B] (f : A → B) (b : B) :
    incidenceCount f b = computableIncidence f b := by
  unfold incidenceCount computableIncidence
  congr 1
  apply Finset.filter_congr_decidable

/-- The boundary is read from the one-face edges among the actual retained faces. -/
def tetraDiskBoundary : Finset (Fin 4) := meshBoundaryVertices (meshBoundaryEdges tetraDiskEdge) diskEdgeEndpoint

theorem tetra_disk_boundary_vertices : tetraDiskBoundary = (Finset.univ : Finset (Fin 4)).erase 3 := by
  have h := (by decide : ∀ e : TetraDiskEdge, computableIncidence tetraDiskEdge e = 1 ↔ e.val.2 < 3)
  have he : meshBoundaryEdges tetraDiskEdge = Finset.univ.filter (fun e => e.val.2 < 3) := by
    ext e
    simp only [meshBoundaryEdges, Finset.mem_filter, Finset.mem_univ, true_and, incidence_eq_computable, h]
  unfold tetraDiskBoundary
  rw [he]
  decide

private theorem tetra_disk_corner_angle (v : Fin 4) :
    cornerAngle tetraDiskVertex (meshTriangleAngle tetraDiskTriangle) v =
      if v = 3 then Real.pi else 2 * Real.pi / 3 := by
  have hi (f : Fin 3) : Function.Injective (fun j => tetraDiskVertex (f, j)) := by
    change Function.Injective ((f.castSucc : Fin 4).succAbove)
    exact Fin.succAbove_right_injective
  have hm := equilateral_mesh_corner_defect tetraDiskVertex hi tetraDiskTriangle
    (fun f => unit_tetrahedron_face_equilateral f.castSucc) v
  have hc := corner_count_eq_incident_faces tetraDiskVertex hi v
  rw [← hc, incidence_eq_computable] at hm
  have hd : ∀ x : Fin 4, computableIncidence tetraDiskVertex x = if x = 3 then 3 else 2 := by decide
  rw [hd] at hm
  by_cases hv : v = 3 <;> simp [hv] at hm ⊢ <;> linarith

theorem tetra_disk_vertex_curvature (v : Fin 4) :
    meshCurvature tetraDiskBoundary tetraDiskVertex (meshTriangleAngle tetraDiskTriangle) v =
      if v = 3 then Real.pi else Real.pi / 3 := by
  rw [meshCurvature, tetra_disk_boundary_vertices, tetra_disk_corner_angle]
  by_cases hv : v = 3 <;> simp [hv] <;> ring

/-- The three boundary turns add to π. -/
theorem tetra_disk_boundary_turn_total :
    (∑ v ∈ tetraDiskBoundary,
      meshCurvature tetraDiskBoundary tetraDiskVertex (meshTriangleAngle tetraDiskTriangle) v) = Real.pi := by
  have hm (v : Fin 4) (hv : v ∈ tetraDiskBoundary) :
      meshCurvature tetraDiskBoundary tetraDiskVertex (meshTriangleAngle tetraDiskTriangle) v = Real.pi / 3 := by
    have hne : v ≠ 3 := by simpa [tetra_disk_boundary_vertices] using hv
    rw [tetra_disk_vertex_curvature, if_neg hne]
  rw [Finset.sum_congr rfl hm, Finset.sum_const, nsmul_eq_mul, tetra_disk_boundary_vertices]
  have hc : ((Finset.univ : Finset (Fin 4)).erase 3).card = 3 := by decide
  rw [hc]
  ring

theorem tetra_disk_curvature_total :
    (∑ v, meshCurvature tetraDiskBoundary tetraDiskVertex (meshTriangleAngle tetraDiskTriangle) v) = 2 * Real.pi := by
  simp only [tetra_disk_vertex_curvature, Fin.sum_univ_four,
    if_neg (by decide : (0 : Fin 4) ≠ 3), if_neg (by decide : (1 : Fin 4) ≠ 3),
    if_neg (by decide : (2 : Fin 4) ≠ 3), if_true]
  ring

/-- Taking a full turn at every vertex gives the incorrect sum `5π`. -/
theorem tetra_disk_incorrect_full_turn_total :
    (∑ v : Fin 4, (2 * Real.pi - cornerAngle tetraDiskVertex (meshTriangleAngle tetraDiskTriangle) v)) =
      5 * Real.pi := by
  simp only [tetra_disk_corner_angle, Fin.sum_univ_four,
    if_neg (by decide : (0 : Fin 4) ≠ 3), if_neg (by decide : (1 : Fin 4) ≠ 3),
    if_neg (by decide : (2 : Fin 4) ≠ 3), if_true]
  ring

end
end MathLibrary.Geometry
