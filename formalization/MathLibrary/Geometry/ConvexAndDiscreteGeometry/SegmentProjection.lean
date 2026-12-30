import MathLibrary.Geometry.ConvexAndDiscreteGeometry.NearestPoint
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace MathLibrary.Geometry.ConvexAndDiscreteGeometry

open Set
open scoped RealInnerProductSpace

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/--
The nearest-point projection onto the closed segment from `u` to `v`.
Math Workspace anchor: h-607d61c6b484dabd
-/
def segmentProjection [ProperSpace E] (u v x : E) : E := by
  have hc : IsClosed (segment ℝ u v) := by
    rw [segment_eq_image' ℝ u v]
    exact (isCompact_Icc.image (continuous_const.add (continuous_id.smul continuous_const))).isClosed
  exact convexProjection ⟨u, left_mem_segment ℝ u v⟩ hc (convex_segment u v) x

/--
The projection parameter on the line through the segment's distinct endpoints.
Math Workspace anchor: h-607d61c6b484dabd
-/
def segmentProjectionParameter (u v x : E) : ℝ := ⟪x - u, v - u⟫ / ‖v - u‖ ^ 2

/--
Completing the square in the distance to a point on the line through the endpoints.
Math Workspace anchor: h-607d61c6b484dabd
-/
theorem segmentDistance_sq_completeSquare {u v : E} (huv : u ≠ v) (x : E) (t : ℝ) :
    let s := segmentProjectionParameter u v x
    ‖x - (u + t • (v - u))‖ ^ 2 =
      ‖x - u‖ ^ 2 - s ^ 2 * ‖v - u‖ ^ 2 + ‖v - u‖ ^ 2 * (t - s) ^ 2 := by
  let s := segmentProjectionParameter u v x
  have hn : ‖v - u‖ ≠ 0 := (norm_pos_iff.mpr (sub_ne_zero.mpr huv.symm)).ne'
  have hs : s * ‖v - u‖ ^ 2 = ⟪x - u, v - u⟫ :=
    div_mul_cancel₀ _ (pow_ne_zero _ hn)
  change ‖x - (u + t • (v - u))‖ ^ 2 =
    ‖x - u‖ ^ 2 - s ^ 2 * ‖v - u‖ ^ 2 + ‖v - u‖ ^ 2 * (t - s) ^ 2
  rw [show x - (u + t • (v - u)) = (x - u) - t • (v - u) by abel, norm_sub_sq_real,
    real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, ← hs]
  ring

private theorem clippedParameter_abs_sub_le (s t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    |min 1 (max 0 s) - s| ≤ |t - s| := by
  rcases ht with ⟨ht0, ht1⟩
  by_cases hs0 : s ≤ 0
  · rw [max_eq_left hs0, min_eq_right zero_le_one, abs_of_nonneg (sub_nonneg.mpr hs0),
      abs_of_nonneg (sub_nonneg.mpr (hs0.trans ht0))]
    exact sub_le_sub_right ht0 s
  · by_cases hs1 : 1 ≤ s
    · rw [min_eq_left (hs1.trans (le_max_right 0 s)), abs_of_nonpos (sub_nonpos.mpr hs1),
        abs_of_nonpos (sub_nonpos.mpr (ht1.trans hs1))]
      linarith
    · rw [max_eq_right (le_of_not_ge hs0), min_eq_right (le_of_not_ge hs1), sub_self, abs_zero]
      exact abs_nonneg _

/--
The segment projection clips the line projection parameter to the closed interval `[0,1]`.
Math Workspace anchor: h-607d61c6b484dabd
-/
theorem segmentProjection_formula [ProperSpace E] {u v : E} (huv : u ≠ v) (x : E) :
    let s := segmentProjectionParameter u v x
    segmentProjection u v x = u + min 1 (max 0 s) • (v - u) := by
  let s := segmentProjectionParameter u v x
  let k := min 1 (max 0 s)
  have hk : k ∈ Icc (0 : ℝ) 1 := ⟨le_min zero_le_one (le_max_left 0 s), min_le_left _ _⟩
  have hmin : IsNearestPoint (segment ℝ u v) x (u + k • (v - u)) := by
    apply isNearestPoint_iff_norm_le.mpr
    rw [segment_eq_image' ℝ u v]
    refine ⟨⟨k, hk, rfl⟩, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    have ht' : (k - s) ^ 2 ≤ (t - s) ^ 2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (clippedParameter_abs_sub_le s t ht) 2
    have hsq : ‖x - (u + k • (v - u))‖ ^ 2 ≤ ‖x - (u + t • (v - u))‖ ^ 2 := by
      rw [segmentDistance_sq_completeSquare huv x k, segmentDistance_sq_completeSquare huv x t]
      exact add_le_add (le_refl _) (mul_le_mul_of_nonneg_left ht' (sq_nonneg ‖v - u‖))
    exact nonneg_le_nonneg_of_sq_le_sq (norm_nonneg _) (by simpa only [sq] using hsq)
  unfold segmentProjection convexProjection
  exact (projectionOfUnique_eq_iff _).mpr hmin

/--
The projection hits the first endpoint, the second endpoint, or the open segment
exactly for the corresponding range of the line parameter.
Math Workspace anchor: h-607d61c6b484dabd
-/
theorem segmentProjection_cases [ProperSpace E] {u v : E} (huv : u ≠ v) (x : E) :
    let s := segmentProjectionParameter u v x
    (segmentProjection u v x = u ↔ s ≤ 0) ∧
      (segmentProjection u v x = v ↔ 1 ≤ s) ∧
      (segmentProjection u v x ∈ openSegment ℝ u v ↔ 0 < s ∧ s < 1) := by
  let s := segmentProjectionParameter u v x
  let k := min 1 (max 0 s)
  let f := fun t : ℝ => u + t • (v - u)
  have hinj : Function.Injective f := fun _ _ he =>
    smul_left_injective ℝ (sub_ne_zero.mpr huv.symm) (add_left_cancel he)
  have hproj : segmentProjection u v x = f k := segmentProjection_formula huv x
  have hleft : f 0 = u := by simp [f]
  have hright : f 1 = v := by simp [f]
  have hcases : (k = 0 ↔ s ≤ 0) ∧ (k = 1 ↔ 1 ≤ s) ∧ (k ∈ Ioo 0 1 ↔ 0 < s ∧ s < 1) := by
    by_cases hs0 : s ≤ 0
    · have hk : k = 0 := by simp [k, max_eq_left hs0]
      have hs1 : ¬ 1 ≤ s := by linarith
      norm_num [hk, hs0, hs1, not_lt_of_ge hs0, mem_Ioo]
    · by_cases hs1 : 1 ≤ s
      · have hk : k = 1 := min_eq_left (hs1.trans (le_max_right 0 s))
        norm_num [hk, hs0, hs1, not_lt_of_ge hs1, mem_Ioo]
      · have hpos : 0 < s := lt_of_not_ge hs0
        have hlt : s < 1 := lt_of_not_ge hs1
        have hk : k = s := by simp [k, max_eq_right hpos.le, min_eq_right hlt.le]
        simp [hk, hpos.ne', hlt.ne, hs0, hs1, mem_Ioo]
  refine ⟨?_, ?_, ?_⟩
  · calc
      segmentProjection u v x = u ↔ f k = f 0 := by rw [hproj, hleft]
      _ ↔ k = 0 := hinj.eq_iff
      _ ↔ s ≤ 0 := hcases.1
  · calc
      segmentProjection u v x = v ↔ f k = f 1 := by rw [hproj, hright]
      _ ↔ k = 1 := hinj.eq_iff
      _ ↔ 1 ≤ s := hcases.2.1
  · rw [hproj, openSegment_eq_image' ℝ u v]
    change f k ∈ f '' Ioo (0 : ℝ) 1 ↔ 0 < s ∧ s < 1
    rw [hinj.mem_set_image]
    exact hcases.2.2

/--
The segment with equal endpoints projects every point to the common endpoint.
Math Workspace anchor: h-607d61c6b484dabd
-/
theorem segmentProjection_same [ProperSpace E] (u x : E) : segmentProjection u u x = u := by
  have hmem : segmentProjection u u x ∈ segment ℝ u u := by
    unfold segmentProjection
    exact (convexProjection_isNearest _ _ _ _).1
  simpa only [segment_same, mem_singleton_iff] using hmem

end

end MathLibrary.Geometry.ConvexAndDiscreteGeometry
