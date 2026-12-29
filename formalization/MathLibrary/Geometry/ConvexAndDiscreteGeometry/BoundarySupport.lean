import MathLibrary.Geometry.ConvexAndDiscreteGeometry.SupportingSeparation
import Mathlib.Topology.Sequences

namespace MathLibrary.Geometry.ConvexAndDiscreteGeometry

open Set Filter
open scoped RealInnerProductSpace Topology

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/--
Every boundary point of a nonempty closed convex set has a unit supporting normal.
Math Workspace anchor: h-006a77744656716e
-/
theorem exists_unit_supportsAt_of_mem_frontier [ProperSpace E] {C : Set E}
    (hne : C.Nonempty) (hclosed : IsClosed C) (hconvex : Convex ℝ C) {q : E}
    (hq : q ∈ frontier C) : ∃ u : E, ‖u‖ = 1 ∧ SupportsAt C q u ⟪u, q⟫ := by
  rw [frontier_eq_closure_inter_closure, hclosed.closure_eq] at hq
  obtain ⟨z, hz, hzlim⟩ := mem_closure_iff_seq_limit.mp hq.2
  let p (n : ℕ) := convexProjection hne hclosed hconvex (z n)
  let v (n : ℕ) := ‖z n - p n‖⁻¹ • (z n - p n)
  have hpdist (n : ℕ) : dist (p n) q ≤ 2 * dist (z n) q := calc
    _ ≤ dist (p n) (z n) + dist (z n) q := dist_triangle _ _ _
    _ = dist (z n) (p n) + dist (z n) q := by rw [dist_comm (p n) (z n)]
    _ ≤ dist (z n) q + dist (z n) q := by
      apply add_le_add_left
      simpa only [dist_eq_norm] using
        (isNearestPoint_iff_norm_le.mp (convexProjection_isNearest hne hclosed hconvex (z n))).2 q hq.1
    _ = _ := (two_mul _).symm
  have hplim : Tendsto p atTop (𝓝 q) := by
    apply Metric.tendsto_atTop.mpr
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hzlim (ε / 2) (half_pos hε)
    exact ⟨N, fun n hn => (hpdist n).trans_lt (by linarith [hN n hn])⟩
  have hnormal (n : ℕ) : ‖v n‖ = 1 ∧ SupportsAt C (p n) (v n) ⟪v n, p n⟫ := by
    obtain ⟨_, hunit, hsupport, _, _⟩ := projection_unit_normal hne hclosed hconvex (hz n)
    exact ⟨hunit, hsupport⟩
  have hv (n : ℕ) : v n ∈ Metric.sphere (0 : E) 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right] using (hnormal n).1
  obtain ⟨u, hu, φ, hφ, hvlim⟩ := (isCompact_sphere (0 : E) 1).tendsto_subseq hv
  have hunit : ‖u‖ = 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right] using hu
  have hnonzero : u ≠ 0 := by
    intro heq
    simp [heq] at hunit
  refine ⟨u, hunit, hq.1, hnonzero, rfl, ?_⟩
  intro x hx
  refine le_of_tendsto_of_tendsto' (hvlim.inner tendsto_const_nhds)
    (hvlim.inner (hplim.comp hφ.tendsto_atTop)) ?_
  exact fun n => (hnormal (φ n)).2.2.2.2 x hx

/--
A contact point of a supporting hyperplane belongs to the ambient boundary.
Math Workspace anchor: h-006a77744656716e
-/
theorem SupportsAt.mem_frontier {C : Set E} {q u : E} {a : ℝ}
    (h : SupportsAt C q u a) : q ∈ frontier C := by
  refine ⟨subset_closure h.1, ?_⟩
  intro hInterior
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hInterior)
  have hu : 0 < ‖u‖ := norm_pos_iff.mpr h.2.1
  let t := ε / (2 * ‖u‖)
  have ht : 0 < t := div_pos hε (mul_pos two_pos hu)
  have hsmall : q + t • u ∈ Metric.ball q ε := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos ht]
    have hscale : t * ‖u‖ = ε / 2 := by
      dsimp only [t]
      field_simp [hu.ne']
    rw [hscale]
    exact half_lt_self hε
  have hside := h.2.2.2 _ (hball hsmall)
  rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, h.2.2.1] at hside
  linarith [mul_pos ht (pow_pos hu 2)]

end

end MathLibrary.Geometry.ConvexAndDiscreteGeometry
