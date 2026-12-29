import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Convex.StrictConvexBetween
import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.AffineSpace.Simplex.Basic
import Mathlib.Topology.Order.Compact

namespace MathLibrary.GeometricMeasureTheory

open Filter Metric Set
open scoped BigOperators Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The length of the three actual straight edges from `x` to the triangle vertices. -/
noncomputable def steiner_three_star_cost (s : Affine.Simplex ℝ E 2) (x : E) : ℝ :=
  ∑ i : Fin 3, dist x (s.points i)

private theorem steiner_combo_sub (x y p : E) {a b : ℝ} (hab : a + b = 1) :
    (a • x + b • y) - p = a • (x - p) + b • (y - p) := by
  rw [smul_sub, smul_sub, ← add_sub_add_comm, ← add_smul, hab, one_smul]

private theorem steiner_dist_combo_le (x y p : E) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    dist (a • x + b • y) p ≤ a * dist x p + b * dist y p := by
  calc
    _ = ‖a • (x - p) + b • (y - p)‖ := by rw [dist_eq_norm, steiner_combo_sub x y p hab]
    _ ≤ ‖a • (x - p)‖ + ‖b • (y - p)‖ := norm_add_le _ _
    _ = _ := by simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg ha, abs_of_nonneg hb, dist_eq_norm]

private theorem steiner_not_sameRay_of_outside_line {x y p : E} (hxy : x ≠ y)
    (hp : p ∉ affineSpan ℝ ({x, y} : Set E)) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ¬ SameRay ℝ (a • (x - p)) (b • (y - p)) := by
  intro hRay
  have hRay' : SameRay ℝ (x - p) (y - p) := by
    simpa only [smul_smul, inv_mul_cancel₀ ha.ne', inv_mul_cancel₀ hb.ne', one_smul] using
      (hRay.pos_smul_left (inv_pos.mpr ha)).pos_smul_right (inv_pos.mpr hb)
  have hBetween := wbtw_total_of_sameRay_vsub_left
    (show SameRay ℝ (x -ᵥ p) (y -ᵥ p) from hRay')
  apply hp
  rcases hBetween with h | h
  · exact h.collinear.mem_affineSpan_of_mem_of_ne (p₁ := x) (p₂ := y) (p₃ := p)
      (by simp) (by simp) (by simp) hxy
  · exact h.collinear.mem_affineSpan_of_mem_of_ne (p₁ := x) (p₂ := y) (p₃ := p)
      (by simp) (by simp) (by simp) hxy

private theorem steiner_dist_combo_lt {x y p : E} (hxy : x ≠ y) (hp : p ∉ affineSpan ℝ ({x, y} : Set E))
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) :
    dist (a • x + b • y) p < a * dist x p + b * dist y p := by
  calc
    _ = ‖a • (x - p) + b • (y - p)‖ := by rw [dist_eq_norm, steiner_combo_sub x y p hab]
    _ < ‖a • (x - p)‖ + ‖b • (y - p)‖ :=
      not_sameRay_iff_norm_add_lt.mp (steiner_not_sameRay_of_outside_line hxy hp ha hb)
    _ = _ := by simp only [norm_smul, Real.norm_eq_abs, abs_of_pos ha, abs_of_pos hb, dist_eq_norm]

private theorem steiner_exists_vertex_outside_line (s : Affine.Simplex ℝ E 2) (x y : E) :
    ∃ i : Fin 3, s.points i ∉ affineSpan ℝ ({x, y} : Set E) := by
  classical
  by_contra h
  have hAll (i : Fin 3) : s.points i ∈ affineSpan ℝ ({x, y} : Set E) :=
    Classical.byContradiction fun hOutside => h ⟨i, hOutside⟩
  have hNotCollinear := (affineIndependent_iff_not_collinear_of_ne
    (by decide : (0 : Fin 3) ≠ 1) (by decide : (0 : Fin 3) ≠ 2) (by decide : (1 : Fin 3) ≠ 2)).mp s.independent
  exact hNotCollinear (collinear_triple_of_mem_affineSpan_pair (hAll 0) (hAll 1) (hAll 2))

/-- Affine independence forces one of the true distance terms to be strictly
convex along each nondegenerate segment. -/
theorem steiner_three_star_cost_strictConvexOn (s : Affine.Simplex ℝ E 2) :
    StrictConvexOn ℝ (univ : Set E) (steiner_three_star_cost s) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ hxy a b ha hb hab
  obtain ⟨i, hi⟩ := steiner_exists_vertex_outside_line s x y
  simp only [steiner_three_star_cost, smul_eq_mul]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_lt_sum
    (fun j _ => steiner_dist_combo_le x y (s.points j) ha.le hb.le hab)
    ⟨i, Finset.mem_univ i, steiner_dist_combo_lt hxy hi ha hb hab⟩

theorem continuous_steiner_three_star_cost (s : Affine.Simplex ℝ E 2) :
    Continuous (steiner_three_star_cost s) := by
  unfold steiner_three_star_cost
  exact continuous_finset_sum _ fun _ _ => continuous_id.dist continuous_const

variable [FiniteDimensional ℝ E]

/-- One true distance term already forces the cost to grow without bound
outside compact subsets of the space. -/
theorem tendsto_steiner_three_star_cost_cocompact (s : Affine.Simplex ℝ E 2) :
    Tendsto (steiner_three_star_cost s) (cocompact E) atTop := by
  apply tendsto_atTop_mono _ (tendsto_dist_right_cocompact_atTop (s.points 0))
  intro x
  exact Finset.single_le_sum (f := fun i : Fin 3 => dist x (s.points i))
    (fun _ _ => dist_nonneg) (Finset.mem_univ 0)

/-- Three affinely independent vertices have a unique minimizer of the sum of
actual distances over the entire finite-dimensional real inner product space. -/
theorem existsUnique_steiner_three_star_minimizer (s : Affine.Simplex ℝ E 2) :
    ∃! x : E, ∀ y : E, steiner_three_star_cost s x ≤ steiner_three_star_cost s y := by
  obtain ⟨x, hx⟩ := (continuous_steiner_three_star_cost s).exists_forall_le
    (tendsto_steiner_three_star_cost_cocompact s)
  refine ⟨x, hx, fun y hy => ?_⟩
  have hyMin : IsMinOn (steiner_three_star_cost s) univ y := fun z _ => hy z
  have hxMin : IsMinOn (steiner_three_star_cost s) univ x := fun z _ => hx z
  exact (steiner_three_star_cost_strictConvexOn s).eq_of_isMinOn hyMin hxMin (mem_univ _) (mem_univ _)

end MathLibrary.GeometricMeasureTheory
