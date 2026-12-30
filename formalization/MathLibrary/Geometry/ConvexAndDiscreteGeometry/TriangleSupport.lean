import MathLibrary.Geometry.ConvexAndDiscreteGeometry.HalfstripSupport
import MathLibrary.Geometry.ConvexAndDiscreteGeometry.TriangleHull
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace MathLibrary.Geometry.ConvexAndDiscreteGeometry

open Set

noncomputable section

/--
The maximum of the three vertex evaluations in direction `(a,b)`.
Math Workspace anchor: h-f4a7c207e8f0c722
-/
def triangleSupportMax (a b : ℝ) : ℝ := max 0 (max (2 * a) (3 * b))

/--
All points of the triangle attaining that directional maximum.
Math Workspace anchor: h-f4a7c207e8f0c722
-/
def triangleSupportLocus (a b : ℝ) : Set (ℝ × ℝ) :=
  {p ∈ convexHull ℝ (range triangleVertex) | planarEvaluation a b p = triangleSupportMax a b}

private theorem triangle_vertex_range : range triangleVertex = ({(0, 0), (2, 0), (0, 3)} : Set (ℝ × ℝ)) := by
  ext p
  simp only [mem_range, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨i, rfl⟩
    fin_cases i <;> simp [triangleVertex]
  · rintro (rfl | rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩

private theorem triangle_vertex_max (a b : ℝ) :
    IsGreatest (planarEvaluation a b '' range triangleVertex) (triangleSupportMax a b) := by
  have hread : planarEvaluation a b '' range triangleVertex = ({0, 2 * a, 3 * b} : Set ℝ) := by
    rw [triangle_vertex_range, image_insert_eq, image_pair]
    simp [planarEvaluation_apply, mul_comm]
  rw [hread]
  constructor
  · simp only [mem_insert_iff, mem_singleton_iff, triangleSupportMax]
    rcases le_total 0 (max (2 * a) (3 * b)) with h | h
    · rw [max_eq_right h]
      rcases le_total (2 * a) (3 * b) with hab | hab
      · exact Or.inr (Or.inr (max_eq_right hab))
      · exact Or.inr (Or.inl (max_eq_left hab))
    · exact Or.inl (max_eq_left h)
  · intro x hx
    simp only [mem_insert_iff, mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl
    · exact le_max_left _ _
    · exact (le_max_left _ _).trans (le_max_right _ _)
    · exact (le_max_right _ _).trans (le_max_right _ _)

/--
The support value of the triangle is `max {0, 2a, 3b}` in every direction.
Math Workspace anchor: h-f4a7c207e8f0c722
-/
theorem triangle_support_value (a b : ℝ) :
    supportValue (convexHull ℝ (range triangleVertex)) (planarEvaluation a b) =
      (triangleSupportMax a b : EReal) :=
  (supportValue_convexHull ⟨triangleVertex 0, mem_range_self _⟩ (planarEvaluation a b)).trans
    (supportValue_eq_of_isGreatest (triangle_vertex_max a b))

private theorem triangle_locus_eq_hull (a b : ℝ) : triangleSupportLocus a b =
    convexHull ℝ {p | (p = (0, 0) ∧ 0 = triangleSupportMax a b) ∨
      (p = (2, 0) ∧ 2 * a = triangleSupportMax a b) ∨
      (p = (0, 3) ∧ 3 * b = triangleSupportMax a b)} := by
  have h := triangle_vertex_max a b
  rw [triangleSupportLocus, convexHull_level_eq fun p hp => h.2 ⟨p, hp, rfl⟩]
  congr 1
  ext p
  rw [triangle_vertex_range]
  simp only [mem_setOf_eq, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨rfl | rfl | rfl, hp⟩
    · exact Or.inl ⟨rfl, by simpa [planarEvaluation_apply] using hp⟩
    · exact Or.inr (Or.inl ⟨rfl, by simpa [planarEvaluation_apply, mul_comm] using hp⟩)
    · exact Or.inr (Or.inr ⟨rfl, by simpa [planarEvaluation_apply, mul_comm] using hp⟩)
  · rintro (⟨rfl, hp⟩ | ⟨rfl, hp⟩ | ⟨rfl, hp⟩)
    · exact ⟨Or.inl rfl, by simpa [planarEvaluation_apply] using hp⟩
    · exact ⟨Or.inr (Or.inl rfl), by simpa [planarEvaluation_apply, mul_comm] using hp⟩
    · exact ⟨Or.inr (Or.inr rfl), by simpa [planarEvaluation_apply, mul_comm] using hp⟩

/--
If zero is the unique maximum, the supporting line meets just the first vertex.
Math Workspace anchor: h-f4a7c207e8f0c722
-/
theorem triangle_support_locus_A {a b : ℝ} (ha : 2 * a < 0) (hb : 3 * b < 0) :
    triangleSupportLocus a b = {(0, 0)} := by
  have hm : triangleSupportMax a b = 0 := by
    exact max_eq_left (max_le ha.le hb.le)
  rw [triangle_locus_eq_hull, ← convexHull_singleton (𝕜 := ℝ) ((0, 0) : ℝ × ℝ)]
  congr 1
  ext p
  simp [hm, ha.ne, hb.ne]

/--
If `2a` is the unique maximum, the supporting line meets just the second vertex.
Math Workspace anchor: h-f4a7c207e8f0c722
-/
theorem triangle_support_locus_B {a b : ℝ} (ha : 0 < 2 * a) (hab : 3 * b < 2 * a) :
    triangleSupportLocus a b = {(2, 0)} := by
  have hm : triangleSupportMax a b = 2 * a := by
    simp [triangleSupportMax, max_eq_left hab.le, max_eq_right ha.le]
  rw [triangle_locus_eq_hull, ← convexHull_singleton (𝕜 := ℝ) ((2, 0) : ℝ × ℝ)]
  congr 1
  ext p
  simp [hm, ha.ne, hab.ne]

/--
If `3b` is the unique maximum, the supporting line meets just the third vertex.
Math Workspace anchor: h-f4a7c207e8f0c722
-/
theorem triangle_support_locus_C {a b : ℝ} (hb : 0 < 3 * b) (hab : 2 * a < 3 * b) :
    triangleSupportLocus a b = {(0, 3)} := by
  have hm : triangleSupportMax a b = 3 * b := by
    simp [triangleSupportMax, max_eq_right hab.le, max_eq_right hb.le]
  rw [triangle_locus_eq_hull, ← convexHull_singleton (𝕜 := ℝ) ((0, 3) : ℝ × ℝ)]
  congr 1
  ext p
  simp [hm, hb.ne, hab.ne]

/--
A tie between zero and `2a` above `3b` gives the entire edge `AB`.
Math Workspace anchor: h-f4a7c207e8f0c722
-/
theorem triangle_support_locus_AB {a b : ℝ} (ha : 2 * a = 0) (hb : 3 * b < 0) :
    triangleSupportLocus a b = segment ℝ (0, 0) (2, 0) := by
  have hm : triangleSupportMax a b = 0 := by
    simp [triangleSupportMax, ha, max_eq_left hb.le]
  rw [triangle_locus_eq_hull, ← convexHull_pair]
  congr 1
  ext p
  simp [hm, ha, hb.ne]

/--
A tie between zero and `3b` above `2a` gives the entire edge `AC`.
Math Workspace anchor: h-f4a7c207e8f0c722
-/
theorem triangle_support_locus_AC {a b : ℝ} (hb : 3 * b = 0) (ha : 2 * a < 0) :
    triangleSupportLocus a b = segment ℝ (0, 0) (0, 3) := by
  have hm : triangleSupportMax a b = 0 := by
    simp [triangleSupportMax, hb, max_eq_right ha.le]
  rw [triangle_locus_eq_hull, ← convexHull_pair]
  congr 1
  ext p
  simp [hm, hb, ha.ne]

/--
A positive tie between `2a` and `3b` gives the entire edge `BC`.
Math Workspace anchor: h-f4a7c207e8f0c722
-/
theorem triangle_support_locus_BC {a b : ℝ} (hab : 2 * a = 3 * b) (ha : 0 < 2 * a) :
    triangleSupportLocus a b = segment ℝ (2, 0) (0, 3) := by
  have hm : triangleSupportMax a b = 2 * a := by
    simp [triangleSupportMax, ← hab, max_eq_right ha.le]
  rw [triangle_locus_eq_hull, ← convexHull_pair]
  congr 1
  ext p
  simp [hm, ← hab, ha.ne]

/--
All three vertex evaluations agree exactly in the zero direction.
Math Workspace anchor: h-f4a7c207e8f0c722
-/
theorem triangle_three_way_tie_iff {a b : ℝ} : 2 * a = 0 ∧ 3 * b = 0 ↔ a = 0 ∧ b = 0 := by
  constructor
  · rintro ⟨ha, hb⟩
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨rfl, rfl⟩
    norm_num

/--
Every triangle point attains the support value in the zero direction.
Math Workspace anchor: h-f4a7c207e8f0c722
-/
theorem triangle_support_locus_zero : triangleSupportLocus 0 0 = convexHull ℝ (range triangleVertex) := by
  ext p
  simp [triangleSupportLocus, triangleSupportMax, planarEvaluation_apply]

/--
The two directions from the example give a single vertex and the sloping edge, respectively.
Math Workspace anchor: h-f4a7c207e8f0c722
-/
theorem triangle_support_examples :
    supportValue (convexHull ℝ (range triangleVertex)) (planarEvaluation 1 1) = ((3 : ℝ) : EReal) ∧
    triangleSupportLocus 1 1 = {(0, 3)} ∧
    supportValue (convexHull ℝ (range triangleVertex)) (planarEvaluation 3 2) = ((6 : ℝ) : EReal) ∧
    triangleSupportLocus 3 2 = segment ℝ (2, 0) (0, 3) := by
  refine ⟨?_, triangle_support_locus_C (by norm_num) (by norm_num), ?_,
    triangle_support_locus_BC (by norm_num) (by norm_num)⟩
  · rw [triangle_support_value]
    norm_num [triangleSupportMax]
  · rw [triangle_support_value]
    norm_num [triangleSupportMax]

/--
The halfspace in the direction `(3,2)` is given by the same inequality as the triangle's slope.
Math Workspace anchor: h-f4a7c207e8f0c722
-/
theorem triangle_sloping_halfspace (p : ℝ × ℝ) :
    planarEvaluation 3 2 p ≤ 6 ↔ p.1 / 2 + p.2 / 3 ≤ 1 := by
  rw [planarEvaluation_apply]
  constructor <;> intro h <;> linarith

end

end MathLibrary.Geometry.ConvexAndDiscreteGeometry
