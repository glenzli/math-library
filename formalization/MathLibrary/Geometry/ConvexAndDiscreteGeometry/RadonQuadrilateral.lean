import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

namespace MathLibrary.Geometry.ConvexAndDiscreteGeometry

open Set

noncomputable section

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/--
The signed doubled area of the triangle in the indicated vertex order.
Math Workspace anchor: h-af781f17981bcc36
-/
def planarTurn (a b c : Plane) : ℝ :=
  (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0)

private theorem turn_ratio_mem_Ioo {a b : ℝ} (h : (0 < a ∧ 0 < b) ∨ (a < 0 ∧ b < 0)) :
    a / (a + b) ∈ Ioo (0 : ℝ) 1 := by
  rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · exact ⟨div_pos ha (add_pos ha hb), (div_lt_iff₀ (add_pos ha hb)).mpr (by linarith)⟩
  · exact ⟨div_pos_of_neg_of_neg ha (add_neg ha hb),
      (div_lt_iff_of_neg (add_neg ha hb)).mpr (by linarith)⟩

/--
The diagonals in a cyclically ordered convex quadrilateral meet in their interiors.
The convexity hypothesis is that the four consecutive signed turns have one strict sign.
Math Workspace anchor: h-af781f17981bcc36
-/
theorem radon_quadrilateral_diagonal_interiors (a b c d : Plane)
    (h : (0 < planarTurn a b c ∧ 0 < planarTurn b c d ∧ 0 < planarTurn c d a ∧ 0 < planarTurn d a b) ∨
      (planarTurn a b c < 0 ∧ planarTurn b c d < 0 ∧ planarTurn c d a < 0 ∧ planarTurn d a b < 0)) :
    (openSegment ℝ a c ∩ openSegment ℝ b d).Nonempty := by
  let Δ := planarTurn a b c + planarTurn c d a
  let s := planarTurn d a b / Δ
  let t := planarTurn a b c / Δ
  have hsum : planarTurn d a b + planarTurn b c d = Δ := by
    dsimp only [Δ, planarTurn]
    ring
  have hΔ : Δ ≠ 0 := by
    rcases h with ⟨h₁, _, h₃, _⟩ | ⟨h₁, _, h₃, _⟩
    · exact (add_pos h₁ h₃).ne'
    · exact (add_neg h₁ h₃).ne
  have hs : s ∈ Ioo (0 : ℝ) 1 := by
    change planarTurn d a b / Δ ∈ Ioo (0 : ℝ) 1
    rw [← hsum]
    exact turn_ratio_mem_Ioo (h.elim (fun p => Or.inl ⟨p.2.2.2, p.2.1⟩)
      (fun p => Or.inr ⟨p.2.2.2, p.2.1⟩))
  have ht : t ∈ Ioo (0 : ℝ) 1 := turn_ratio_mem_Ioo
    (h.elim (fun p => Or.inl ⟨p.1, p.2.2.1⟩) (fun p => Or.inr ⟨p.1, p.2.2.1⟩))
  have heq : AffineMap.lineMap a c s = AffineMap.lineMap b d t := by
    rw [AffineMap.lineMap_apply_module', AffineMap.lineMap_apply_module']
    apply PiLp.ext
    intro i
    fin_cases i
    · change s * (c 0 - a 0) + a 0 = t * (d 0 - b 0) + b 0
      dsimp only [s, t]
      field_simp [hΔ]
      dsimp only [Δ, planarTurn]
      ring
    · change s * (c 1 - a 1) + a 1 = t * (d 1 - b 1) + b 1
      dsimp only [s, t]
      field_simp [hΔ]
      dsimp only [Δ, planarTurn]
      ring
  refine ⟨AffineMap.lineMap a c s, lineMap_mem_openSegment ℝ a c hs, ?_⟩
  rw [heq]
  exact lineMap_mem_openSegment ℝ b d ht

/--
The endpoint pairs of the two diagonals give the Radon hull intersection.
Math Workspace anchor: h-af781f17981bcc36
-/
theorem radon_quadrilateral_opposite_vertices (a b c d : Plane)
    (h : (0 < planarTurn a b c ∧ 0 < planarTurn b c d ∧ 0 < planarTurn c d a ∧ 0 < planarTurn d a b) ∨
      (planarTurn a b c < 0 ∧ planarTurn b c d < 0 ∧ planarTurn c d a < 0 ∧ planarTurn d a b < 0)) :
    (convexHull ℝ ({a, c} : Set Plane) ∩ convexHull ℝ ({b, d} : Set Plane)).Nonempty := by
  rw [convexHull_pair, convexHull_pair]
  exact (radon_quadrilateral_diagonal_interiors a b c d h).mono
    (inter_subset_inter (openSegment_subset_segment ℝ a c) (openSegment_subset_segment ℝ b d))

/--
If one point belongs to the hull of the three others, its singleton group meets that hull
at exactly the given point.
Math Workspace anchor: h-af781f17981bcc36
-/
theorem radon_singleton_in_triangle (a b c p : Plane) (hp : p ∈ convexHull ℝ ({a, b, c} : Set Plane)) :
    convexHull ℝ ({p} : Set Plane) ∩ convexHull ℝ ({a, b, c} : Set Plane) = {p} := by
  rw [convexHull_singleton, singleton_inter_of_mem hp]

end

end MathLibrary.Geometry.ConvexAndDiscreteGeometry
