import MathLibrary.Geometry.ConvexAndDiscreteGeometry.PlaneProjectionExamples
import MathLibrary.Geometry.ConvexAndDiscreteGeometry.Polyhedra
import MathLibrary.Geometry.ConvexAndDiscreteGeometry.SupportingFaces
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace MathLibrary.Geometry.ConvexAndDiscreteGeometry

open Set
open scoped RealInnerProductSpace

noncomputable section

private theorem planePoint_eta (p : EuclideanSpace ℝ (Fin 2)) : planePoint (p 0) (p 1) = p := by
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [planePoint]

private theorem planePoint_eq_iff {x y u v : ℝ} :
    planePoint x y = planePoint u v ↔ x = u ∧ y = v := by
  constructor
  · intro h
    exact ⟨by simpa [planePoint] using congrArg (fun p : EuclideanSpace ℝ (Fin 2) => p 0) h,
      by simpa [planePoint] using congrArg (fun p : EuclideanSpace ℝ (Fin 2) => p 1) h⟩
  · rintro ⟨rfl, rfl⟩
    rfl

private theorem planePoint_add (x y u v : ℝ) :
    planePoint x y + planePoint u v = planePoint (x + u) (y + v) := by
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [planePoint]

private theorem planePoint_in_horizontal_openSegment {t r : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    planePoint (t * r) 0 ∈ openSegment ℝ (planePoint 0 0) (planePoint r 0) := by
  rw [openSegment_eq_image' ℝ]
  refine ⟨t, ht, ?_⟩
  change planePoint 0 0 + t • (planePoint r 0 - planePoint 0 0) = planePoint (t * r) 0
  rw [planePoint_sub, planePoint_smul, planePoint_add]
  simp

/--
The triangle with the three constraint rows from example 3.5.
Math Workspace anchor: h-922c00570d400f27
-/
def chapterTriangle : Set (EuclideanSpace ℝ (Fin 2)) :=
  polyhedron (Finset.univ : Finset (Fin 3)) ![planePoint (-1) 0, planePoint 0 (-1), planePoint 1 1]
    ![0, 0, 2]

/--
The triangle's coordinate conditions are nonnegativity and the upper bound on the sum.
Math Workspace anchor: h-922c00570d400f27
-/
theorem chapterTriangle_mem {x y : ℝ} :
    planePoint x y ∈ chapterTriangle ↔ 0 ≤ x ∧ 0 ≤ y ∧ x + y ≤ 2 := by
  rw [chapterTriangle, mem_polyhedron]
  constructor
  · intro h
    have hx := h (0 : Fin 3) (Finset.mem_univ _)
    have hy := h (1 : Fin 3) (Finset.mem_univ _)
    have hsum := h (2 : Fin 3) (Finset.mem_univ _)
    change ⟪planePoint (-1) 0, planePoint x y⟫ ≤ 0 at hx
    change ⟪planePoint 0 (-1), planePoint x y⟫ ≤ 0 at hy
    change ⟪planePoint 1 1, planePoint x y⟫ ≤ 2 at hsum
    norm_num [inner_planePoint] at hx hy hsum
    exact ⟨by linarith, by linarith, hsum⟩
  · rintro ⟨hx, hy, hsum⟩ i _
    fin_cases i <;> norm_num [inner_planePoint] <;> linarith

private theorem chapterTriangle_x_upper : chapterTriangle ⊆ innerHalfspace (planePoint 1 0) 2 := by
  intro p hp
  rw [← planePoint_eta p] at hp ⊢
  obtain ⟨_, hy, hsum⟩ := chapterTriangle_mem.mp hp
  change ⟪planePoint 1 0, planePoint (p 0) (p 1)⟫ ≤ 2
  rw [inner_planePoint, one_mul, zero_mul, add_zero]
  linarith

private theorem chapterTriangle_weighted_upper : chapterTriangle ⊆ innerHalfspace (planePoint 2 1) 4 := by
  intro p hp
  rw [← planePoint_eta p] at hp ⊢
  obtain ⟨_, hy, hsum⟩ := chapterTriangle_mem.mp hp
  change ⟪planePoint 2 1, planePoint (p 0) (p 1)⟫ ≤ 4
  rw [inner_planePoint, one_mul]
  linarith

/--
The two nonparallel supporting lines of the triangle both cut out `(2,0)`.
Math Workspace anchor: h-922c00570d400f27
-/
theorem chapterTriangle_supporting_lines :
    IsSupportingHyperplane chapterTriangle (innerSL ℝ (planePoint 1 0)).toLinearMap 2 ∧
      IsSupportingHyperplane chapterTriangle (innerSL ℝ (planePoint 2 1)).toLinearMap 4 ∧
      supportFace chapterTriangle (planePoint 1 0) 2 = {planePoint 2 0} ∧
      supportFace chapterTriangle (planePoint 2 1) 4 = {planePoint 2 0} ∧
      LinearIndependent ℝ (![planePoint 1 0, planePoint 2 1] : Fin 2 → EuclideanSpace ℝ (Fin 2)) := by
  have hfirst : supportFace chapterTriangle (planePoint 1 0) 2 = {planePoint 2 0} := by
    ext p
    rw [← planePoint_eta p, mem_supportFace, chapterTriangle_mem, mem_singleton_iff, planePoint_eq_iff,
      inner_planePoint, one_mul, zero_mul, add_zero]
    constructor
    · rintro ⟨⟨_, hy, hsum⟩, hx⟩
      exact ⟨hx, by linarith⟩
    · rintro ⟨hx, hy⟩
      rw [hx, hy]
      norm_num
  have hsecond : supportFace chapterTriangle (planePoint 2 1) 4 = {planePoint 2 0} := by
    ext p
    rw [← planePoint_eta p, mem_supportFace, chapterTriangle_mem, mem_singleton_iff, planePoint_eq_iff,
      inner_planePoint, one_mul]
    constructor
    · rintro ⟨⟨_, hy, hsum⟩, hline⟩
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨hx, hy⟩
      rw [hx, hy]
      norm_num
  refine ⟨isSupportingHyperplane_inner_iff.mpr ⟨planePoint_ne_zero (by norm_num),
    chapterTriangle_x_upper, hfirst.symm ▸ singleton_nonempty _⟩,
    isSupportingHyperplane_inner_iff.mpr ⟨planePoint_ne_zero (by norm_num),
      chapterTriangle_weighted_upper, hsecond.symm ▸ singleton_nonempty _⟩, hfirst, hsecond, ?_⟩
  apply linearIndependent_fin2.mpr
  refine ⟨planePoint_ne_zero (by norm_num), ?_⟩
  intro r h
  change r • planePoint 2 1 = planePoint 1 0 at h
  rw [planePoint_smul, planePoint_eq_iff] at h
  linarith [h.1, h.2]

/--
The combined level `2x+y=4` on the triangle means that both source rows are active.
Math Workspace anchor: h-922c00570d400f27
-/
theorem chapterTriangle_combined_level :
    supportFace chapterTriangle (planePoint 2 1) 4 =
      {p ∈ chapterTriangle | ⟪planePoint 1 1, p⟫ = 2 ∧ ⟪planePoint 0 (-1), p⟫ = 0} := by
  ext p
  rw [← planePoint_eta p, mem_supportFace]
  simp only [mem_setOf_eq, inner_planePoint, one_mul, zero_mul, zero_add, neg_one_mul]
  refine and_congr_right fun hp => ⟨?_, ?_⟩
  · intro h
    obtain ⟨_, hy, hsum⟩ := chapterTriangle_mem.mp hp
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨hsum, hy⟩
    linarith

/--
The cut `x=1` fails the face condition at the midpoint of two feasible vertices.
Math Workspace anchor: h-922c00570d400f27
-/
theorem chapterTriangle_middle_cut_not_face :
    ¬ IsExtreme ℝ chapterTriangle (supportFace chapterTriangle (planePoint 1 0) 1) := by
  intro h
  have h0 : planePoint 0 0 ∈ chapterTriangle := chapterTriangle_mem.mpr (by norm_num)
  have h2 : planePoint 2 0 ∈ chapterTriangle := chapterTriangle_mem.mpr (by norm_num)
  have hm : planePoint 1 0 ∈ supportFace chapterTriangle (planePoint 1 0) 1 :=
    mem_supportFace.mpr ⟨chapterTriangle_mem.mpr (by norm_num), by rw [inner_planePoint]; norm_num⟩
  have hmid : planePoint 1 0 ∈ openSegment ℝ (planePoint 0 0) (planePoint 2 0) := by
    have hparam : (1 / 2 : ℝ) ∈ Ioo 0 1 := ⟨by norm_num, by norm_num⟩
    convert planePoint_in_horizontal_openSegment (r := 2) hparam using 1
    norm_num
  have heq := (mem_supportFace.mp (h.left_mem_of_mem_openSegment h0 h2 hm hmid)).2
  norm_num [inner_planePoint] at heq

/--
The four row normals in exercise 3.1, in the order printed in the book.
Math Workspace anchor: h-fe4d2a14c8f2f9cc
-/
def segmentExerciseNormals : Fin 4 → EuclideanSpace ℝ (Fin 2) :=
  ![planePoint (-1) 0, planePoint 1 0, planePoint 0 1, planePoint 0 (-1)]

/--
The four right-hand sides in exercise 3.1.
Math Workspace anchor: h-fe4d2a14c8f2f9cc
-/
def segmentExerciseBounds : Fin 4 → ℝ := ![0, 1, 0, 0]

/--
The feasible set of all four constraints in exercise 3.1.
Math Workspace anchor: h-fe4d2a14c8f2f9cc
-/
def segmentExerciseSet : Set (EuclideanSpace ℝ (Fin 2)) :=
  polyhedron Finset.univ segmentExerciseNormals segmentExerciseBounds

/--
The last two rows force the second coordinate to vanish, and the first two bound the first.
Math Workspace anchor: h-fe4d2a14c8f2f9cc
-/
theorem segmentExercise_mem {x y : ℝ} :
    planePoint x y ∈ segmentExerciseSet ↔ x ∈ Icc (0 : ℝ) 1 ∧ y = 0 := by
  rw [segmentExerciseSet, mem_polyhedron]
  constructor
  · intro h
    have hx0 := h (0 : Fin 4) (Finset.mem_univ _)
    have hx1 := h (1 : Fin 4) (Finset.mem_univ _)
    have hy0 := h (2 : Fin 4) (Finset.mem_univ _)
    have hy1 := h (3 : Fin 4) (Finset.mem_univ _)
    change ⟪planePoint (-1) 0, planePoint x y⟫ ≤ 0 at hx0
    change ⟪planePoint 1 0, planePoint x y⟫ ≤ 1 at hx1
    change ⟪planePoint 0 1, planePoint x y⟫ ≤ 0 at hy0
    change ⟪planePoint 0 (-1), planePoint x y⟫ ≤ 0 at hy1
    norm_num [segmentExerciseNormals, segmentExerciseBounds, inner_planePoint] at hx0 hx1 hy0 hy1
    exact ⟨⟨by linarith, hx1⟩, by linarith⟩
  · rintro ⟨⟨hx0, hx1⟩, rfl⟩ i _
    fin_cases i <;> norm_num [segmentExerciseNormals, segmentExerciseBounds, inner_planePoint] <;> linarith

/--
The feasible set is the horizontal unit segment, expressed in plane coordinates.
Math Workspace anchor: h-fe4d2a14c8f2f9cc
-/
theorem segmentExerciseSet_eq_image :
    segmentExerciseSet = (fun s => planePoint s 0) '' Icc (0 : ℝ) 1 := by
  ext p
  constructor
  · intro hp
    have h := segmentExercise_mem.mp ((planePoint_eta p).symm ▸ hp)
    refine ⟨p 0, h.1, ?_⟩
    exact (congrArg (planePoint (p 0)) h.2.symm).trans (planePoint_eta p)
  · rintro ⟨s, hs, rfl⟩
    exact segmentExercise_mem.mpr ⟨hs, rfl⟩

/--
At the endpoints the corresponding horizontal constraint joins the two always-active rows.
The `Fin 4` row indices start at zero.
Math Workspace anchor: h-fe4d2a14c8f2f9cc
-/
theorem segmentExercise_activeRows (s : ℝ) :
    activeRows Finset.univ segmentExerciseNormals segmentExerciseBounds (planePoint s 0) =
      if s = 0 then {0, 2, 3} else if s = 1 then {1, 2, 3} else {2, 3} := by
  by_cases hs0 : s = 0
  · subst s
    ext i
    fin_cases i <;> norm_num [mem_activeRows, segmentExerciseNormals, segmentExerciseBounds,
      inner_planePoint] <;> decide
  · by_cases hs1 : s = 1
    · subst s
      have hUnit : ‖planePoint 1 0‖ = 1 := by norm_num [planePoint_norm]
      ext i
      fin_cases i <;> norm_num [mem_activeRows, segmentExerciseNormals, segmentExerciseBounds,
        inner_planePoint, hUnit] <;> decide
    · ext i
      fin_cases i <;> norm_num [mem_activeRows, hs0, hs1, segmentExerciseNormals, segmentExerciseBounds,
        inner_planePoint] <;> decide

private theorem plane_span_eq_top (M : Submodule ℝ (EuclideanSpace ℝ (Fin 2)))
    (hx : planePoint 1 0 ∈ M) (hy : planePoint 0 1 ∈ M) : M = ⊤ := by
  apply top_unique
  intro p _
  have h : (p 0) • planePoint 1 0 + (p 1) • planePoint 0 1 = p := by
    simp only [planePoint_smul, planePoint_add, mul_one, mul_zero, add_zero, zero_add, planePoint_eta]
  rw [← h]
  exact M.add_mem (M.smul_mem _ hx) (M.smul_mem _ hy)

/--
The active normals span the vertical direction inside the segment and the full plane at the ends.
Math Workspace anchor: h-fe4d2a14c8f2f9cc
-/
theorem segmentExercise_active_spans :
    let M := fun s => Submodule.span ℝ (segmentExerciseNormals '' ↑(activeRows Finset.univ
      segmentExerciseNormals segmentExerciseBounds (planePoint s 0)))
    (∀ s ∈ Ioo (0 : ℝ) 1, M s = Submodule.span ℝ {planePoint 0 1}) ∧ M 0 = ⊤ ∧ M 1 = ⊤ := by
  let M := fun s => Submodule.span ℝ (segmentExerciseNormals '' ↑(activeRows Finset.univ
    segmentExerciseNormals segmentExerciseBounds (planePoint s 0)))
  have hrow (s : ℝ) {i : Fin 4} (hi : i ∈ activeRows Finset.univ
      segmentExerciseNormals segmentExerciseBounds (planePoint s 0)) : segmentExerciseNormals i ∈ M s :=
    Submodule.subset_span ⟨i, hi, rfl⟩
  change (∀ s ∈ Ioo (0 : ℝ) 1, M s = Submodule.span ℝ {planePoint 0 1}) ∧ M 0 = ⊤ ∧ M 1 = ⊤
  refine ⟨?_, ?_, ?_⟩
  · intro s hs
    have hactive : activeRows Finset.univ segmentExerciseNormals segmentExerciseBounds
        (planePoint s 0) = {2, 3} := by
      rw [segmentExercise_activeRows, if_neg hs.1.ne', if_neg hs.2.ne]
    refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
    · rintro _ ⟨i, hi, rfl⟩
      change i ∈ activeRows Finset.univ segmentExerciseNormals segmentExerciseBounds (planePoint s 0) at hi
      rw [hactive] at hi
      rcases Finset.mem_insert.mp hi with rfl | hi
      · exact Submodule.subset_span (mem_singleton _)
      · obtain rfl := Finset.mem_singleton.mp hi
        refine Submodule.mem_span_singleton.mpr ⟨-1, ?_⟩
        change (-1 : ℝ) • planePoint 0 1 = planePoint 0 (-1)
        rw [planePoint_smul]
        norm_num
    · rw [singleton_subset_iff]
      exact hrow s (i := 2) (by rw [hactive]; simp)
  · apply plane_span_eq_top
    · have h : planePoint (-1) 0 ∈ M 0 := hrow 0 (i := 0) (by norm_num [segmentExercise_activeRows])
      have hflip : (-1 : ℝ) • planePoint (-1) 0 = planePoint 1 0 := by
        rw [planePoint_smul]
        norm_num
      rw [← hflip]
      exact (M 0).smul_mem _ h
    · exact hrow 0 (i := 2) (by norm_num [segmentExercise_activeRows])
  · exact plane_span_eq_top (M 1) (hrow 1 (i := 1) (by norm_num [segmentExercise_activeRows]))
      (hrow 1 (i := 2) (by norm_num [segmentExercise_activeRows]))

private theorem segmentExercise_endpoint_faces :
    supportFace segmentExerciseSet (planePoint (-1) 0) 0 = {planePoint 0 0} ∧
      supportFace segmentExerciseSet (planePoint 1 0) 1 = {planePoint 1 0} := by
  constructor
  · ext p
    rw [← planePoint_eta p, mem_supportFace, segmentExercise_mem, mem_singleton_iff,
      planePoint_eq_iff, inner_planePoint, zero_mul, add_zero, neg_one_mul, neg_eq_zero]
    exact ⟨fun h => ⟨h.2, h.1.2⟩, fun ⟨hx, hy⟩ => ⟨⟨hx.symm ▸ ⟨le_rfl, zero_le_one⟩, hy⟩, hx⟩⟩
  · ext p
    rw [← planePoint_eta p, mem_supportFace, segmentExercise_mem, mem_singleton_iff,
      planePoint_eq_iff, inner_planePoint, zero_mul, add_zero, one_mul]
    exact ⟨fun h => ⟨h.2, h.1.2⟩, fun ⟨hx, hy⟩ => ⟨⟨hx.symm ▸ ⟨zero_le_one, le_rfl⟩, hy⟩, hx⟩⟩

/--
The two endpoints are all the extreme points of the feasible segment in exercise 3.1.
Math Workspace anchor: h-fe4d2a14c8f2f9cc
-/
theorem segmentExercise_extremePoints :
    segmentExerciseSet.extremePoints ℝ = {planePoint 0 0, planePoint 1 0} := by
  have hends : planePoint 0 0 ∈ segmentExerciseSet ∧ planePoint 1 0 ∈ segmentExerciseSet :=
    ⟨segmentExercise_mem.mpr ⟨⟨le_rfl, zero_le_one⟩, rfl⟩,
      segmentExercise_mem.mpr ⟨⟨zero_le_one, le_rfl⟩, rfl⟩⟩
  ext p
  constructor
  · intro hp
    obtain ⟨s, hs, rfl⟩ := segmentExerciseSet_eq_image ▸ hp.1
    by_cases hs0 : s = 0
    · simp [hs0]
    by_cases hs1 : s = 1
    · simp [hs1]
    have hinterior : s ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_ne hs.1 (Ne.symm hs0), lt_of_le_of_ne hs.2 hs1⟩
    have hline : planePoint s 0 ∈ openSegment ℝ (planePoint 0 0) (planePoint 1 0) := by
      simpa only [mul_one] using planePoint_in_horizontal_openSegment (r := 1) hinterior
    exact (hs0 (planePoint_eq_iff.mp (hp.2 hends.1 hends.2 hline)).1.symm).elim
  · intro hp
    rcases mem_insert_iff.mp hp with hp | hp
    · subst p
      have hvalid : segmentExerciseSet ⊆ innerHalfspace (planePoint (-1) 0) 0 := fun x hx =>
        mem_polyhedron.mp hx 0 (Finset.mem_univ _)
      have hf := (supportFace_isExposed hvalid).isExtreme
      rw [segmentExercise_endpoint_faces.1] at hf
      exact isExtreme_singleton.mp hf
    · obtain rfl := mem_singleton_iff.mp hp
      have hvalid : segmentExerciseSet ⊆ innerHalfspace (planePoint 1 0) 1 := fun x hx =>
        mem_polyhedron.mp hx 1 (Finset.mem_univ _)
      have hf := (supportFace_isExposed hvalid).isExtreme
      rw [segmentExercise_endpoint_faces.2] at hf
      exact isExtreme_singleton.mp hf

/--
The line `y=0` supports the segment and cuts out the entire segment, so this face is not proper.
Math Workspace anchor: h-fe4d2a14c8f2f9cc
-/
theorem segmentExercise_supporting_line :
    IsSupportingHyperplane segmentExerciseSet (innerSL ℝ (planePoint 0 1)).toLinearMap 0 ∧
      supportFace segmentExerciseSet (planePoint 0 1) 0 = segmentExerciseSet ∧
      ¬ IsProperExposedFace segmentExerciseSet (supportFace segmentExerciseSet (planePoint 0 1) 0) := by
  have hvalid : segmentExerciseSet ⊆ innerHalfspace (planePoint 0 1) 0 := fun x hx =>
    mem_polyhedron.mp hx 2 (Finset.mem_univ _)
  have hwhole : supportFace segmentExerciseSet (planePoint 0 1) 0 = segmentExerciseSet := by
    refine subset_antisymm (fun _ hp => (mem_supportFace.mp hp).1) ?_
    intro p hp
    rw [← planePoint_eta p] at hp ⊢
    exact mem_supportFace.mpr ⟨hp, by simpa [inner_planePoint] using (segmentExercise_mem.mp hp).2⟩
  have hne : (supportFace segmentExerciseSet (planePoint 0 1) 0).Nonempty :=
    hwhole.symm ▸ ⟨planePoint 0 0, segmentExercise_mem.mpr ⟨⟨le_rfl, zero_le_one⟩, rfl⟩⟩
  exact ⟨isSupportingHyperplane_inner_iff.mpr ⟨planePoint_ne_zero (by norm_num), hvalid, hne⟩,
    hwhole, fun h => h.1 hwhole⟩

end

end MathLibrary.Geometry.ConvexAndDiscreteGeometry
