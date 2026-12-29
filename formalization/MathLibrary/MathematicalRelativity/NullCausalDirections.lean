import MathLibrary.MathematicalRelativity.CausalConePaths
import Mathlib.Analysis.InnerProductSpace.Convex

/-! # Angular separation of future null displacements -/

namespace MathLibrary.MathematicalRelativity

open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem unit_null_direction {x : E} {T : ℝ} (hT : 0 < T) (hx : ‖x‖ = T) :
    ‖T⁻¹ • x‖ = 1 ∧ T • (T⁻¹ • x) = x := by
  constructor
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hT), hx,
      inv_mul_cancel₀ hT.ne']
  · rw [smul_smul, mul_inv_cancel₀ hT.ne', one_smul]

/-- The sum of two future null displacements in unit spatial directions has the exact
angular square from the solution.
Math Workspace anchor: h-2cde3670bb636382 -/
theorem future_null_sum_angular_square {u v : ℝ × E}
    (hu : 0 < u.1) (hv : 0 < v.1) (huNull : ‖u.2‖ = u.1) (hvNull : ‖v.2‖ = v.1) :
    ∃ n m : E, ‖n‖ = 1 ∧ ‖m‖ = 1 ∧ u.2 = u.1 • n ∧ v.2 = v.1 • m ∧
      spacetimeSquare (u + v) = 2 * u.1 * v.1 * (1 - inner ℝ n m) ∧
      (inner ℝ n m = 1 ↔ n = m) := by
  obtain ⟨hn, hu'⟩ := unit_null_direction hu huNull
  obtain ⟨hm, hv'⟩ := unit_null_direction hv hvNull
  refine ⟨u.1⁻¹ • u.2, v.1⁻¹ • v.2, hn, hm, hu'.symm, hv'.symm, ?_,
    inner_eq_one_iff_of_norm_eq_one hn hm⟩
  have hinner : inner ℝ u.2 v.2 =
      u.1 * (v.1 * inner ℝ (u.1⁻¹ • u.2) (v.1⁻¹ • v.2)) := by
    calc
      _ = inner ℝ (u.1 • (u.1⁻¹ • u.2)) (v.1 • (v.1⁻¹ • v.2)) :=
        congrArg₂ (inner ℝ) hu'.symm hv'.symm
      _ = _ := by rw [real_inner_smul_left, real_inner_smul_right]
  rw [spacetimeSquare_eq, Prod.fst_add, Prod.snd_add, norm_add_sq_real, hinner, huNull, hvNull]
  ring

/-- For a pair of future null vectors, the full spacetime rays agree exactly when the
spatial rays agree. Positivity of each time coordinate excludes the zero vector.
Math Workspace anchor: h-2cde3670bb636382 -/
theorem same_future_null_ray_iff {u v : ℝ × E}
    (hu : 0 < u.1) (hv : 0 < v.1) (huNull : ‖u.2‖ = u.1) (hvNull : ‖v.2‖ = v.1) :
    SameRay ℝ u v ↔ SameRay ℝ u.2 v.2 := by
  have hux : u.2 ≠ 0 := norm_pos_iff.mp (huNull.symm ▸ hu)
  have hvx : v.2 ≠ 0 := norm_pos_iff.mp (hvNull.symm ▸ hv)
  have hu' : u ≠ 0 := fun h => hux (congrArg Prod.snd h)
  have hv' : v ≠ 0 := fun h => hvx (congrArg Prod.snd h)
  rw [← exists_pos_left_iff_sameRay hu' hv', ← exists_pos_left_iff_sameRay hux hvx]
  constructor
  · rintro ⟨r, hr, he⟩
    exact ⟨r, hr, congrArg Prod.snd he⟩
  · rintro ⟨r, hr, he⟩
    have ht : r * u.1 = v.1 := by
      calc
        r * u.1 = ‖r • u.2‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr, huNull]
        _ = v.1 := by rw [he, hvNull]
    exact ⟨r, hr, Prod.ext ht he⟩

/-- Two nonzero future null vectors sum to a future timelike vector exactly when their
positive rays differ. The underlying strict triangle rule is provided by Mathlib.
Math Workspace anchor: h-2cde3670bb636382 -/
theorem future_null_sum_timelike_iff_different_rays {u v : ℝ × E}
    (hu : 0 < u.1) (hv : 0 < v.1) (huNull : ‖u.2‖ = u.1) (hvNull : ‖v.2‖ = v.1) :
    ‖(u + v).2‖ < (u + v).1 ↔ ¬SameRay ℝ u v := by
  rw [Prod.snd_add, Prod.fst_add, ← huNull, ← hvNull,
    same_future_null_ray_iff hu hv huNull hvNull]
  exact not_sameRay_iff_norm_add_lt.symm

/-- If the two affine future light segments through the given intermediate event point in
different spatial directions, the actual endpoint displacement is timelike. In particular,
no affine future light segment can connect those two endpoints.
Math Workspace anchor: h-2cde3670bb636382 -/
theorem turning_null_route_has_no_direct_null_segment {A B C : ℝ × E}
    (hAB : 0 < (B - A).1) (hBC : 0 < (C - B).1)
    (hABNull : ‖(B - A).2‖ = (B - A).1) (hBCNull : ‖(C - B).2‖ = (C - B).1)
    (hTurn : ¬SameRay ℝ (B - A).2 (C - B).2) :
    ‖(C - A).2‖ < (C - A).1 ∧ 0 < spacetimeSquare (C - A) ∧
      ¬∃ d : ℝ × E, 0 < d.1 ∧ ‖d.2‖ = d.1 ∧ A + d = C := by
  have hRay := (not_congr (same_future_null_ray_iff hAB hBC hABNull hBCNull)).2 hTurn
  have hStrict := (future_null_sum_timelike_iff_different_rays hAB hBC hABNull hBCNull).2 hRay
  rw [add_comm, sub_add_sub_cancel] at hStrict
  refine ⟨hStrict, ?_, ?_⟩
  · rw [spacetimeSquare_eq]
    have hSum : 0 < (C - A).1 + ‖(C - A).2‖ := by linarith [norm_nonneg (C - A).2]
    nlinarith [mul_pos (sub_pos.mpr hStrict) hSum]
  · rintro ⟨d, _, hNull, hEnd⟩
    have hEq : d = C - A := by rw [← hEnd, add_comm, add_sub_cancel_right]
    exact hStrict.ne (hEq ▸ hNull)

end MathLibrary.MathematicalRelativity
