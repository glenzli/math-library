import MathLibrary.FunctionalAnalysis.OpenMappingBallEstimates
import Mathlib.Analysis.Normed.Operator.Banach

/-!
# Quantitative open mapping and inverse estimates

The qualitative open mapping theorem and the continuous inverse construction
come from Mathlib. The bounds below use one radius constant for all balls and
for the inverse estimate.
-/

open Function Set
open scoped Pointwise

namespace MathLibrary.FunctionalAnalysis

variable {𝕜 X Y : Type*} [RCLike 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]

private theorem image_add_left_smul_ball (x : X) {r : ℝ} (hr : 0 < r) (s : ℝ) :
    (fun u : X => x + (r : 𝕜) • u) '' Metric.ball 0 s = Metric.ball x (r * s) := by
  let a : 𝕜 := (r : 𝕜)
  have ha : a ≠ 0 := RCLike.ofReal_ne_zero.mpr hr.ne'
  have hn : ‖a‖ = r := by
    change ‖(r : 𝕜)‖ = r
    rw [RCLike.norm_ofReal, abs_of_pos hr]
  have hscale : a • Metric.ball (0 : X) s = Metric.ball 0 (r * s) := by
    rw [smul_ball ha, smul_zero, hn]
  have htranslate (t : ℝ) : (fun u : X => x + u) '' Metric.ball 0 t = Metric.ball x t := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      simpa only [Metric.mem_ball, dist_eq_norm, sub_zero, add_sub_cancel_left] using hz
    · intro hy
      refine ⟨y - x, ?_, ?_⟩
      · simpa only [Metric.mem_ball, dist_eq_norm, sub_zero] using hy
      · change x + (y - x) = y
        rw [add_comm x, sub_add_cancel]
  rw [show (fun u : X => x + (r : 𝕜) • u) = (fun u : X => x + u) ∘ (fun u : X => a • u) from rfl,
    image_comp]
  change (fun u : X => x + u) '' (a • Metric.ball 0 s) = _
  rw [hscale, htranslate]

/-- A ball image is obtained from the unit ball image by dilation and translation. -/
theorem linearMap_image_ball_eq_image_unitBall (T : X →ₗ[𝕜] Y) (x : X) {r : ℝ} (hr : 0 < r) :
    T '' Metric.ball x r =
      (fun y : Y => T x + (r : 𝕜) • y) '' (T '' Metric.ball 0 1) := by
  have h := image_add_left_smul_ball (𝕜 := 𝕜) x hr 1
  rw [mul_one] at h
  rw [← h]
  simp only [image_image, map_add, map_smul]

theorem ball_subset_linearMap_image_ball (T : X →ₗ[𝕜] Y) {c : ℝ}
    (h : Metric.ball (0 : Y) c ⊆ T '' Metric.ball (0 : X) 1)
    (x : X) {r : ℝ} (hr : 0 < r) :
    Metric.ball (T x) (c * r) ⊆ T '' Metric.ball x r := by
  rw [linearMap_image_ball_eq_image_unitBall T x hr, mul_comm c r,
    ← image_add_left_smul_ball (𝕜 := 𝕜) (T x) hr c]
  exact image_mono h

/-- A surjective continuous linear map between Banach spaces is open with a uniform ball bound.

Math Workspace anchor: h-c76e923a54b17f51
-/
theorem quantitativeOpenMapping [CompleteSpace X] [CompleteSpace Y]
    (T : X →L[𝕜] Y) (hT : Surjective T) :
    IsOpenMap T ∧ ∃ c > 0, ∀ (x : X) (r : ℝ), 0 < r →
      Metric.ball (T x) (c * r) ⊆ T '' Metric.ball x r := by
  obtain ⟨ρ, hρ, hρball⟩ := exists_ball_subset_closure_image_unitBall T.toLinearMap hT
  have hunit := ball_half_subset_image_unitBall_of_subset_closure T hρ hρball
  exact ⟨T.isOpenMap hT, ρ / 2, half_pos hρ, fun x _ hr =>
    ball_subset_linearMap_image_ball T.toLinearMap hunit x hr⟩

/-- The same ball radius controls the norm of the inverse of a continuous linear equivalence. -/
theorem inverse_opNorm_le_of_unitBall_image (T : X ≃L[𝕜] Y) {c : ℝ} (hc : 0 < c)
    (h : Metric.ball (0 : Y) c ⊆ T '' Metric.ball (0 : X) 1) :
    ‖(T.symm : Y →L[𝕜] X)‖ ≤ c⁻¹ := by
  apply (T.symm : Y →L[𝕜] X).opNorm_le_bound (inv_nonneg.mpr hc.le)
  intro y
  change ‖T.symm y‖ ≤ c⁻¹ * ‖y‖
  apply le_of_forall_gt_imp_ge_of_dense
  intro r hr
  have hrpos : 0 < r := (mul_nonneg (inv_nonneg.mpr hc.le) (norm_nonneg y)).trans_lt hr
  have hscaled := ball_subset_linearMap_image_ball T.toLinearEquiv.toLinearMap h 0 hrpos
  have hy : y ∈ Metric.ball (T 0) (c * r) := by
    rw [map_zero, Metric.mem_ball, dist_zero_right, mul_comm c r]
    apply (div_lt_iff₀ hc).mp
    rwa [div_eq_inv_mul]
  obtain ⟨x, hx, hxy⟩ := hscaled hy
  change T x = y at hxy
  rw [← hxy, T.symm_apply_apply]
  exact (by simpa only [Metric.mem_ball, dist_zero_right] using hx : ‖x‖ < r).le

/-- The continuous inverse and the ball inclusion use the same positive constant.

Math Workspace anchor: h-622dfd2f50b0cc34
-/
theorem boundedInverse_and_quantitative_stability [CompleteSpace X] [CompleteSpace Y]
    (T : X →L[𝕜] Y) (hT : Bijective T) :
    ∃ (c : ℝ) (S : Y →L[𝕜] X), 0 < c ∧ LeftInverse S T ∧ RightInverse S T ∧
      (∀ (x : X) (r : ℝ), 0 < r → Metric.ball (T x) (c * r) ⊆ T '' Metric.ball x r) ∧
      ‖S‖ ≤ c⁻¹ ∧ (∀ y, ‖S y‖ ≤ c⁻¹ * ‖y‖) ∧
      ∀ y z, ‖S y - S z‖ ≤ c⁻¹ * ‖y - z‖ := by
  obtain ⟨_, c, hc, hball⟩ := quantitativeOpenMapping T hT.surjective
  let e := ContinuousLinearEquiv.ofBijective T
    (LinearMap.ker_eq_bot.mpr hT.injective) (LinearMap.range_eq_top.mpr hT.surjective)
  have he : (e : X → Y) = T := rfl
  have hunit : Metric.ball (0 : Y) c ⊆ e '' Metric.ball (0 : X) 1 := by
    simpa only [he, map_zero, mul_one] using hball (0 : X) 1 zero_lt_one
  let S : Y →L[𝕜] X := e.symm
  have hSnorm : ‖S‖ ≤ c⁻¹ := inverse_opNorm_le_of_unitBall_image e hc hunit
  have hSapp (y : Y) : ‖S y‖ ≤ c⁻¹ * ‖y‖ := S.le_of_opNorm_le hSnorm y
  refine ⟨c, S, hc, fun x => e.symm_apply_apply x, fun y => e.apply_symm_apply y,
    hball, hSnorm, hSapp, fun y z => ?_⟩
  rw [← map_sub]
  exact hSapp (y - z)

end MathLibrary.FunctionalAnalysis
