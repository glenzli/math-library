import Mathlib.Analysis.Convex.Combination
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace MathLibrary.Geometry.ConvexAndDiscreteGeometry

open Set
open scoped BigOperators

noncomputable section

/--
The three vertices of Example 1.4 in the order `A`, `B`, `C`.
Math Workspace anchor: h-3c6393abfb4afc23
-/
def triangleVertex : Fin 3 → ℝ × ℝ := ![(0, 0), (2, 0), (0, 3)]

/--
The coordinates of the weights of a point relative to the three given vertices.
Math Workspace anchor: h-3c6393abfb4afc23
-/
def triangleWeights (p : ℝ × ℝ) : Fin 3 → ℝ := ![1 - p.1 / 2 - p.2 / 3, p.1 / 2, p.2 / 3]

private theorem triangle_sum (w : Fin 3 → ℝ) :
    (∑ i, w i • triangleVertex i) = (2 * w 1, 3 * w 2) := by
  ext <;> simp [triangleVertex, Fin.sum_univ_succ, smul_eq_mul] <;> ring

/--
For weights summing to one, the weighted point determines all three weights.
Math Workspace anchor: h-3c6393abfb4afc23
-/
theorem triangle_coefficients_iff {p : ℝ × ℝ} {w : Fin 3 → ℝ} (hsum : ∑ i, w i = 1) :
    (∑ i, w i • triangleVertex i) = p ↔ w = triangleWeights p := by
  rw [triangle_sum]
  constructor
  · intro hp
    have hx : 2 * w 1 = p.1 := congrArg Prod.fst hp
    have hy : 3 * w 2 = p.2 := congrArg Prod.snd hp
    have hs : w 0 + w 1 + w 2 = 1 := by simpa [Fin.sum_univ_succ, add_assoc] using hsum
    funext i
    fin_cases i <;> simp [triangleWeights] <;> linarith
  · rintro rfl
    ext <;> simp [triangleWeights] <;> ring

/--
The hull of `A`, `B`, `C` is the region where the three weights are nonnegative.
Math Workspace anchor: h-3c6393abfb4afc23
-/
theorem triangle_hull : convexHull ℝ (range triangleVertex) =
    {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 / 2 + p.2 / 3 ≤ 1} := by
  apply Subset.antisymm (convexHull_min ?_ ?_) ?_
  · rintro _ ⟨i, rfl⟩
    fin_cases i <;> norm_num [triangleVertex]
  · intro p hp q hq a b ha hb hab
    obtain ⟨hp₁, hp₂, hp₃⟩ := hp
    obtain ⟨hq₁, hq₂, hq₃⟩ := hq
    change 0 ≤ a * p.1 + b * q.1 ∧ 0 ≤ a * p.2 + b * q.2 ∧
      (a * p.1 + b * q.1) / 2 + (a * p.2 + b * q.2) / 3 ≤ 1
    refine ⟨by positivity, by positivity, ?_⟩
    calc
      _ = a * (p.1 / 2 + p.2 / 3) + b * (q.1 / 2 + q.2 / 3) := by ring
      _ ≤ a * 1 + b * 1 := add_le_add (mul_le_mul_of_nonneg_left hp₃ ha)
        (mul_le_mul_of_nonneg_left hq₃ hb)
      _ = 1 := by simpa using hab
  · intro p hp
    obtain ⟨hx, hy, hxy⟩ := hp
    have hsum : ∑ i, triangleWeights p i = 1 := by
      simp [triangleWeights, Fin.sum_univ_succ]
    refine mem_convexHull_of_exists_fintype (triangleWeights p) triangleVertex ?_ hsum
      mem_range_self ((triangle_coefficients_iff hsum).mpr rfl)
    intro i
    fin_cases i <;> simp [triangleWeights] <;> linarith

/--
The union of the three segments obtained by mixing pairs of original vertices.
Math Workspace anchor: h-3c6393abfb4afc23
-/
def triangleEdges : Set (ℝ × ℝ) :=
  segment ℝ (0, 0) (2, 0) ∪ segment ℝ (0, 0) (0, 3) ∪ segment ℝ (2, 0) (0, 3)

/--
A triangle point belongs to the edge union exactly when a barycentric coordinate is zero.
Math Workspace anchor: h-3c6393abfb4afc23
-/
theorem triangle_edges_iff {p : ℝ × ℝ} : p ∈ triangleEdges ↔
    p ∈ convexHull ℝ (range triangleVertex) ∧ ∃ i, triangleWeights p i = 0 := by
  rcases p with ⟨x, y⟩
  have hzero : (∃ i, triangleWeights (x, y) i = 0) ↔
      y = 0 ∨ x = 0 ∨ x / 2 + y / 3 = 1 := by
    constructor
    · rintro ⟨i, hi⟩
      fin_cases i
      · right
        right
        simp [triangleWeights] at hi
        linarith
      · right
        left
        simpa [triangleWeights] using hi
      · left
        simpa [triangleWeights] using hi
    · rintro (hy | hx | hxy)
      · exact ⟨2, by simp [triangleWeights, hy]⟩
      · exact ⟨1, by simp [triangleWeights, hx]⟩
      · refine ⟨0, ?_⟩
        simp [triangleWeights]
        linarith
  rw [triangle_hull, hzero]
  change ((x, y) ∈ segment ℝ (0, 0) (2, 0) ∪ segment ℝ (0, 0) (0, 3) ∪
      segment ℝ (2, 0) (0, 3)) ↔
    (0 ≤ x ∧ 0 ≤ y ∧ x / 2 + y / 3 ≤ 1) ∧ (y = 0 ∨ x = 0 ∨ x / 2 + y / 3 = 1)
  simp only [mem_union, segment, mem_setOf_eq, Prod.smul_mk, Prod.mk_add_mk, Prod.mk.injEq,
    smul_eq_mul, mul_zero, zero_add, add_zero]
  constructor
  · rintro ((⟨a, b, ha, hb, hab, hx, hy⟩ | ⟨a, b, ha, hb, hab, hx, hy⟩) |
      ⟨a, b, ha, hb, hab, hx, hy⟩)
    · exact ⟨⟨by linarith, by linarith, by linarith⟩, Or.inl hy.symm⟩
    · exact ⟨⟨by linarith, by linarith, by linarith⟩, Or.inr (Or.inl hx.symm)⟩
    · exact ⟨⟨by linarith, by linarith, by linarith⟩, Or.inr (Or.inr (by linarith))⟩
  · rintro ⟨⟨hx, hy, hxy⟩, h | h | h⟩
    · exact Or.inl (Or.inl ⟨1 - x / 2, x / 2, by linarith, by linarith, by ring,
        by ring, h.symm⟩)
    · exact Or.inl (Or.inr ⟨1 - y / 3, y / 3, by linarith, by linarith, by ring,
        h.symm, by ring⟩)
    · exact Or.inr ⟨x / 2, y / 3, by linarith, by linarith, h, by ring, by ring⟩

/--
Mixing the midpoint of `AB` with `C` gives the stated point outside the three edges.
Math Workspace anchor: h-3c6393abfb4afc23
-/
theorem triangle_two_step_witness :
    (1 / 2 : ℝ) • ((0, 0) : ℝ × ℝ) + (1 / 2 : ℝ) • ((2, 0) : ℝ × ℝ) = (1, 0) ∧
    (1, 0) ∈ triangleEdges ∧ (0, 3) ∈ triangleEdges ∧
    (2 / 3 : ℝ) • ((1, 0) : ℝ × ℝ) + (1 / 3 : ℝ) • ((0, 3) : ℝ × ℝ) = (2 / 3, 1) ∧
    (∀ i, triangleWeights (2 / 3, 1) i = 1 / 3) ∧
    ((2 / 3, 1) : ℝ × ℝ) ∈ convexHull ℝ (range triangleVertex) ∧
    ((2 / 3, 1) : ℝ × ℝ) ∉ triangleEdges ∧ ¬ Convex ℝ triangleEdges := by
  have hm : (1, 0) ∈ triangleEdges := by
    exact Or.inl (Or.inl ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num,
      by norm_num [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]⟩)
  have hc : (0, 3) ∈ triangleEdges :=
    Or.inl (Or.inr (right_mem_segment ℝ ((0, 0) : ℝ × ℝ) (0, 3)))
  have hw (i : Fin 3) : triangleWeights (2 / 3, 1) i = 1 / 3 := by
    fin_cases i <;> norm_num [triangleWeights]
  have hp : ((2 / 3, 1) : ℝ × ℝ) ∈ convexHull ℝ (range triangleVertex) := by
    rw [triangle_hull]
    norm_num
  have hn : ((2 / 3, 1) : ℝ × ℝ) ∉ triangleEdges := by
    rintro hp'
    obtain ⟨i, hi⟩ := (triangle_edges_iff.mp hp').2
    rw [hw i] at hi
    norm_num at hi
  have heq : (2 / 3 : ℝ) • ((1, 0) : ℝ × ℝ) + (1 / 3 : ℝ) • ((0, 3) : ℝ × ℝ) =
      (2 / 3, 1) := by norm_num [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
  refine ⟨?_, hm, hc, heq, hw, hp, hn, fun hconv => hn ?_⟩
  · norm_num [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
  · rw [← heq]
    exact hconv hm hc (by norm_num) (by norm_num) (by norm_num)

end

end MathLibrary.Geometry.ConvexAndDiscreteGeometry
