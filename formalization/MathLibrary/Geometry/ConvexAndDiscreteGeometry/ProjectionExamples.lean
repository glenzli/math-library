import MathLibrary.Geometry.ConvexAndDiscreteGeometry.NearestPoint
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

namespace MathLibrary.Geometry.ConvexAndDiscreteGeometry

open Set Filter
open scoped RealInnerProductSpace

noncomputable section

/--
The convex interval `(0,1]` has distance zero from the origin and no nearest point to it.
Math Workspace anchor: h-d8ac73263317a6ad
-/
theorem nearestPoint_open_unit_interval :
    Convex ℝ (Ioc (0 : ℝ) 1) ∧ ¬ IsClosed (Ioc (0 : ℝ) 1) ∧
      Metric.infDist (0 : ℝ) (Ioc 0 1) = 0 ∧ ¬ ∃ p : ℝ, IsNearestPoint (Ioc 0 1) 0 p := by
  have ht : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (nhds (0 : ℝ)) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hmem (n : ℕ) : 1 / ((n : ℝ) + 1) ∈ Ioc (0 : ℝ) 1 := by
    exact ⟨by positivity, (div_le_one (by positivity)).mpr (le_add_of_nonneg_left (Nat.cast_nonneg n))⟩
  have hnot : (0 : ℝ) ∉ Ioc 0 1 := by simp
  have hdist : Metric.infDist (0 : ℝ) (Ioc 0 1) = 0 :=
    Metric.infDist_zero_of_mem_closure (mem_closure_of_tendsto ht (Eventually.of_forall hmem))
  refine ⟨convex_Ioc _ _, fun hc => hnot (hc.mem_of_tendsto ht (Eventually.of_forall hmem)), hdist, ?_⟩
  rintro ⟨p, hp, hn⟩
  have hz : (0 : ℝ) - p = 0 := norm_eq_zero.mp (hn.trans hdist)
  exact hnot ((sub_eq_zero.mp hz).symm ▸ hp)

/--
The closed but nonconvex set `{-1,1}` has two nearest points to the origin.
Math Workspace anchor: h-d8ac73263317a6ad
-/
theorem nearestPoint_two_point_set :
    IsClosed ({(-1 : ℝ), 1} : Set ℝ) ∧ ¬ Convex ℝ ({(-1 : ℝ), 1} : Set ℝ) ∧
      Metric.infDist (0 : ℝ) {(-1 : ℝ), 1} = 1 ∧
      IsNearestPoint {(-1 : ℝ), 1} 0 (-1) ∧ IsNearestPoint {(-1 : ℝ), 1} 0 1 := by
  let C : Set ℝ := {-1, 1}
  have hneg : (-1 : ℝ) ∈ C := by simp [C]
  have hpos : (1 : ℝ) ∈ C := by simp [C]
  have hdist (y : ℝ) (hy : y ∈ C) : ‖(0 : ℝ) - y‖ = 1 := by
    simp only [C, mem_insert_iff, mem_singleton_iff] at hy
    rcases hy with rfl | rfl <;> norm_num [Real.norm_eq_abs]
  have hnear (y : ℝ) (hy : y ∈ C) : IsNearestPoint C 0 y :=
    isNearestPoint_iff_norm_le.mpr ⟨hy, fun z hz => ((hdist y hy).trans (hdist z hz).symm).le⟩
  have hclosed : IsClosed C := by
    change IsClosed (insert (-1 : ℝ) {1})
    rw [← singleton_union]
    exact isClosed_singleton.union isClosed_singleton
  refine ⟨hclosed, ?_, ?_, hnear _ hneg, hnear _ hpos⟩
  · intro hc
    have hm := hc hneg hpos (by norm_num : 0 ≤ (1 / 2 : ℝ))
      (by norm_num : 0 ≤ (1 / 2 : ℝ)) (by norm_num)
    norm_num [C, smul_eq_mul] at hm
  · exact (hnear _ hneg).2.symm.trans (hdist _ hneg)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]

/--
A point on the projection ray retains its foot for nonnegative steps, or for all steps
when the original normal is orthogonal to every feasible displacement.
Math Workspace anchor: h-970ff613cba0bcfb
-/
theorem convexProjection_ray_iff {C : Set E} (hne : C.Nonempty) (hclosed : IsClosed C)
    (hconvex : Convex ℝ C) (x : E) (t : ℝ) :
    let p := convexProjection hne hclosed hconvex x
    convexProjection hne hclosed hconvex (p + t • (x - p)) = p ↔
      0 ≤ t ∨ ∀ y ∈ C, ⟪x - p, y - p⟫ = 0 := by
  let p := convexProjection hne hclosed hconvex x
  change convexProjection hne hclosed hconvex (p + t • (x - p)) = p ↔ _
  have hp := (isNearestPoint_iff_inner_nonpos hconvex).mp
    (convexProjection_isNearest hne hclosed hconvex x)
  rw [convexProjection_eq_iff_inner_nonpos hne hclosed hconvex]
  constructor
  · intro h
    by_cases ht : 0 ≤ t
    · exact Or.inl ht
    · refine Or.inr fun y hy => le_antisymm (hp.2 y hy) ?_
      have hm := h.2 y hy
      rw [add_sub_cancel_left, real_inner_smul_left] at hm
      by_contra hn
      exact (not_lt_of_ge hm) (mul_pos_of_neg_of_neg (lt_of_not_ge ht) (lt_of_not_ge hn))
  · rintro (ht | horth)
    · refine ⟨hp.1, fun y hy => ?_⟩
      rw [add_sub_cancel_left, real_inner_smul_left]
      exact mul_nonpos_of_nonneg_of_nonpos ht (hp.2 y hy)
    · refine ⟨hp.1, fun y hy => ?_⟩
      rw [add_sub_cancel_left, real_inner_smul_left, horth y hy, mul_zero]

/--
Some negative step preserves the foot exactly in the orthogonal case.
Math Workspace anchor: h-970ff613cba0bcfb
-/
theorem convexProjection_negative_ray_iff {C : Set E} (hne : C.Nonempty) (hclosed : IsClosed C)
    (hconvex : Convex ℝ C) (x : E) :
    let p := convexProjection hne hclosed hconvex x
    (∃ t : ℝ, t < 0 ∧ convexProjection hne hclosed hconvex (p + t • (x - p)) = p) ↔
      ∀ y ∈ C, ⟪x - p, y - p⟫ = 0 := by
  constructor
  · rintro ⟨t, ht, hp⟩
    exact ((convexProjection_ray_iff hne hclosed hconvex x t).mp hp).resolve_left ht.not_ge
  · intro h
    exact ⟨-1, by norm_num, (convexProjection_ray_iff hne hclosed hconvex x (-1)).mpr (Or.inr h)⟩

/--
In the half-line example the negative unit step changes the projection from `0` to `1`.
Math Workspace anchor: h-970ff613cba0bcfb
-/
theorem convexProjection_negative_ray_example :
    let C := Ici (0 : ℝ)
    let hne : C.Nonempty := ⟨0, by simp [C]⟩
    let p := convexProjection hne isClosed_Ici (convex_Ici 0) (-1)
    let q := p + (-1 : ℝ) • ((-1 : ℝ) - p)
    p = 0 ∧ q = 1 ∧ convexProjection hne isClosed_Ici (convex_Ici 0) q = 1 ∧
      convexProjection hne isClosed_Ici (convex_Ici 0) q ≠ p := by
  let C := Ici (0 : ℝ)
  let hne : C.Nonempty := ⟨0, by simp [C]⟩
  let p := convexProjection hne isClosed_Ici (convex_Ici 0) (-1)
  let q := p + (-1 : ℝ) • ((-1 : ℝ) - p)
  change p = 0 ∧ q = 1 ∧ convexProjection hne isClosed_Ici (convex_Ici 0) q = 1 ∧
    convexProjection hne isClosed_Ici (convex_Ici 0) q ≠ p
  have hpnear : IsNearestPoint C (-1) 0 := by
    refine isNearestPoint_iff_norm_le.mpr ⟨by simp [C], fun y hy => ?_⟩
    have hneg : -1 - y ≤ 0 := by linarith [(show 0 ≤ y from hy)]
    norm_num [Real.norm_eq_abs, abs_of_nonpos hneg]
    linarith [(show 0 ≤ y from hy)]
  have hp : p = 0 :=
    (projectionOfUnique_eq_iff (existsUnique_nearestPoint hne isClosed_Ici (convex_Ici 0) (-1))).mpr hpnear
  have hq : q = 1 := by norm_num [q, hp, smul_eq_mul]
  have hproj : convexProjection hne isClosed_Ici (convex_Ici 0) q = 1 := by
    rw [hq]
    exact convexProjection_of_mem hne isClosed_Ici (convex_Ici 0) (by simp [C])
  exact ⟨hp, hq, hproj, by simp [hproj, hp]⟩

end

end MathLibrary.Geometry.ConvexAndDiscreteGeometry
