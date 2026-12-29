import MathLibrary.MathematicalRelativity.CausalConePaths
import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Fin.VecNotation

/-! # The extremal height in a fixed planar causal interval -/

namespace MathLibrary.MathematicalRelativity

noncomputable section

private abbrev SpatialPlane := EuclideanSpace ℝ (Fin 2)

private def spatial (x y : ℝ) : SpatialPlane := WithLp.toLp 2 ![x, y]

/-- An event in one time dimension and the two-dimensional Euclidean spatial plane.
Math Workspace anchor: h-bcd397560a2d7d1d -/
def planarEvent (t x y : ℝ) : ℝ × EuclideanSpace ℝ (Fin 2) := (t, spatial x y)

private theorem spatial_sub (x y x' y' : ℝ) :
    spatial x y - spatial x' y' = spatial (x - x') (y - y') := by
  ext i
  fin_cases i <;> rfl

private theorem reflected_sum (x y : ℝ) : spatial x y + spatial (2 - x) y = spatial 2 (2 * y) := by
  ext i
  fin_cases i
  · change x + (2 - x) = 2
    ring
  · change y + y = 2 * y
    ring

private theorem spatial_sq_norm (x y : ℝ) : ‖spatial x y‖ ^ 2 = x ^ 2 + y ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  rfl

private theorem spatial_norm (x y : ℝ) : ‖spatial x y‖ = Real.sqrt (x ^ 2 + y ^ 2) := by
  rw [← spatial_sq_norm, Real.sqrt_sq (norm_nonneg _)]

/-- The two causal constraints are exactly the two Euclidean distances in the solution.
Math Workspace anchor: h-bcd397560a2d7d1d -/
theorem planar_causal_interval_iff (T X Y : ℝ) :
    (CausalPrecedes (planarEvent 0 0 0) (planarEvent T X Y) ∧
      CausalPrecedes (planarEvent T X Y) (planarEvent 6 2 0)) ↔
    Real.sqrt (X ^ 2 + Y ^ 2) ≤ T ∧ Real.sqrt ((2 - X) ^ 2 + Y ^ 2) ≤ 6 - T := by
  change ‖spatial X Y - spatial 0 0‖ ≤ T - 0 ∧
    ‖spatial 2 0 - spatial X Y‖ ≤ 6 - T ↔ _
  simp [spatial_sub, spatial_norm]

private theorem causal_lens_controls {T X Y : ℝ}
    (hA : CausalPrecedes (planarEvent 0 0 0) (planarEvent T X Y))
    (hB : CausalPrecedes (planarEvent T X Y) (planarEvent 6 2 0)) :
    ‖spatial X Y‖ ≤ T ∧ ‖spatial (2 - X) Y‖ ≤ 6 - T ∧
    ‖spatial X Y‖ + ‖spatial (2 - X) Y‖ ≤ 6 := by
  obtain ⟨ha, hb⟩ := (planar_causal_interval_iff T X Y).mp ⟨hA, hB⟩
  rw [← spatial_norm] at ha hb
  exact ⟨ha, hb, by linarith⟩

/-- Every event in the specified causal interval has absolute transverse coordinate at most `√8`.
Math Workspace anchor: h-bcd397560a2d7d1d -/
theorem causal_lens_height_bound {T X Y : ℝ}
    (hA : CausalPrecedes (planarEvent 0 0 0) (planarEvent T X Y))
    (hB : CausalPrecedes (planarEvent T X Y) (planarEvent 6 2 0)) : |Y| ≤ Real.sqrt 8 := by
  obtain ⟨_, _, hTimes⟩ := causal_lens_controls hA hB
  have hTriangle := (norm_add_le (spatial X Y) (spatial (2 - X) Y)).trans hTimes
  rw [reflected_sum] at hTriangle
  have hsq := (sq_le_sq₀ (norm_nonneg (spatial 2 (2 * Y))) (by norm_num : (0 : ℝ) ≤ 6)).2 hTriangle
  rw [spatial_sq_norm] at hsq
  exact Real.abs_le_sqrt (by nlinarith only [hsq])

private theorem causal_lens_height_equality {T X Y : ℝ}
    (hA : CausalPrecedes (planarEvent 0 0 0) (planarEvent T X Y))
    (hB : CausalPrecedes (planarEvent T X Y) (planarEvent 6 2 0)) (hHeight : |Y| = Real.sqrt 8) :
    T = 3 ∧ X = 1 := by
  have hY : Y ^ 2 = 8 := by rw [← sq_abs, hHeight, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 8)]
  have hYne : Y ≠ 0 := fun h => by norm_num [h] at hY
  let p := spatial X Y
  let q := spatial (2 - X) Y
  obtain ⟨ha, hb, hTimes⟩ := causal_lens_controls hA hB
  have hSum : ‖p + q‖ = 6 := by
    apply (sq_eq_sq₀ (norm_nonneg (p + q)) (by norm_num : (0 : ℝ) ≤ 6)).1
    rw [show p + q = spatial 2 (2 * Y) from reflected_sum X Y, spatial_sq_norm]
    nlinarith only [hY]
  have hTriangle : ‖p + q‖ = ‖p‖ + ‖q‖ :=
    le_antisymm (norm_add_le p q) (hTimes.trans_eq hSum.symm)
  have hp : p ≠ 0 := fun h => hYne (congrArg (fun z : SpatialPlane => z 1) h)
  have hq : q ≠ 0 := fun h => hYne (congrArg (fun z : SpatialPlane => z 1) h)
  obtain ⟨r, _, hr⟩ := (sameRay_iff_norm_add.mpr hTriangle).exists_pos_left hp hq
  have hrY : r * Y = Y := congrArg (fun z : SpatialPlane => z 1) hr
  have hrOne : r = 1 := mul_right_cancel₀ hYne (hrY.trans (one_mul Y).symm)
  have hrX : r * X = 2 - X := congrArg (fun z : SpatialPlane => z 0) hr
  have hX : X = 1 := by linarith [show 1 * X = 2 - X from hrOne ▸ hrX]
  have hN : ‖spatial 1 Y‖ = 3 := by
    apply (sq_eq_sq₀ (norm_nonneg (spatial 1 Y)) (by norm_num : (0 : ℝ) ≤ 3)).1
    rw [spatial_sq_norm, hY]
    norm_num
  rw [hX, hN] at ha
  norm_num [hX, hN] at hb
  exact ⟨by linarith, hX⟩

/-- The bound is attained, and exactly the two listed events attain it in the causal interval.
Math Workspace anchor: h-bcd397560a2d7d1d -/
theorem causal_lens_height_maximizers (T X Y : ℝ) :
    (CausalPrecedes (planarEvent 0 0 0) (planarEvent T X Y) ∧
      CausalPrecedes (planarEvent T X Y) (planarEvent 6 2 0) ∧ |Y| = Real.sqrt 8) ↔
    (T = 3 ∧ X = 1 ∧ (Y = Real.sqrt 8 ∨ Y = -Real.sqrt 8)) := by
  have hroot : 0 ≤ Real.sqrt (8 : ℝ) := Real.sqrt_nonneg _
  constructor
  · rintro ⟨hA, hB, hheight⟩
    obtain ⟨hT, hX⟩ := causal_lens_height_equality hA hB hheight
    exact ⟨hT, hX, (abs_eq hroot).1 hheight⟩
  · rintro ⟨rfl, rfl, hY⟩
    have hHeight := (abs_eq hroot).2 hY
    have hYsq : Y ^ 2 = 8 := by rw [← sq_abs, hHeight, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 8)]
    have hD : Real.sqrt (1 + Y ^ 2) ≤ 3 := by
      rw [Real.sqrt_le_left (by norm_num : (0 : ℝ) ≤ 3), hYsq]
      norm_num
    have hSpace : (2 : ℝ) - 1 = 1 := by norm_num
    have hTime : (6 : ℝ) - 3 = 3 := by norm_num
    obtain ⟨hA, hB⟩ := (planar_causal_interval_iff 3 1 Y).2
      (by simpa only [one_pow, hSpace, hTime] using And.intro hD hD)
    exact ⟨hA, hB, hHeight⟩

end

end MathLibrary.MathematicalRelativity
