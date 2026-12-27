import MathLibrary.Analysis.ParametricSard.SphereGreatCircleDistance
import Mathlib.Analysis.InnerProductSpace.Dual

namespace MathLibrary.Analysis

open Metric
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The standard inverse stereographic chart with source pole `-q` takes zero to `q`. -/
theorem sphereDistance_stereographic_center (q : E) (hq : ‖q‖ = 1) :
    (((stereographic (v := -q) (by rwa [norm_neg])).symm (0 : (ℝ ∙ (-q))ᗮ)) : E) = q := by
  change (stereoInvFun (v := -q) (by rwa [norm_neg]) (0 : (ℝ ∙ (-q))ᗮ) : E) = q
  norm_num [stereoInvFun_apply, smul_smul]

/-- The half-squared distance in stereographic coordinates on the tangent space at `q`. -/
noncomputable def sphereHalfSquaredDistanceInChart (b q : E) (hq : ‖q‖ = 1)
    (w : (ℝ ∙ (-q))ᗮ) : ℝ :=
  sphereHalfSquaredDistance b (((stereographic (v := -q) (by rwa [norm_neg])).symm w) : E)

private theorem sphereHalfSquaredDistanceInChart_parallel_formula (q : E) (hq : ‖q‖ = 1) (c : ℝ)
    (w : (ℝ ∙ (-q))ᗮ) :
    sphereHalfSquaredDistanceInChart (c • q) q hq w =
      (1 + ‖c • q‖ ^ 2) / 2 - c * ((4 - ‖w‖ ^ 2) / (‖w‖ ^ 2 + 4)) := by
  have hNegative : ‖-q‖ = 1 := by rwa [norm_neg]
  let z := stereoInvFun hNegative w
  have hz : ‖(z : E)‖ = 1 := mem_sphere_zero_iff_norm.mp z.property
  have hOrth : ⟪(w : E), q⟫_ℝ = 0 := by
    have h := Submodule.mem_orthogonal_singleton_iff_inner_left.mp w.property
    simpa only [inner_neg_right, neg_eq_zero] using h
  have hqSelf : ⟪q, q⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hq, one_pow]
  change sphereHalfSquaredDistance (c • q) z = _
  rw [sphereHalfSquaredDistance_formula hz]
  dsimp [z]
  simp only [real_inner_smul_left, real_inner_smul_right,
    inner_add_left, inner_neg_left, hOrth, hqSelf, mul_zero, zero_add]
  ring

private theorem hasDerivAt_sphereDistance_radial (d c r : ℝ) (hr : r + 4 ≠ 0) :
    HasDerivAt (fun x : ℝ => d - c * ((4 - x) / (x + 4))) (8 * c / (r + 4) ^ 2) r := by
  have hNumerator := (hasDerivAt_const r (4 : ℝ)).sub (hasDerivAt_id' (x := r))
  have hDenominator := (hasDerivAt_id' (x := r)).add_const (4 : ℝ)
  have h := (hasDerivAt_const r d).sub ((hNumerator.div hDenominator hr).const_mul c)
  convert h using 1
  change 8 * c / (r + 4) ^ 2 = 0 - c * (((0 - 1) * (r + 4) - (4 - r) * 1) / (r + 4) ^ 2)
  ring

private theorem fderiv_fderiv_sphereDistance_radial (d c : ℝ) :
    fderiv ℝ (fderiv ℝ (fun w : E => d - c * ((4 - ‖w‖ ^ 2) / (‖w‖ ^ 2 + 4)))) 0 =
      c • (innerSL ℝ (E := E)) := by
  let L : E →L[ℝ] StrongDual ℝ E := innerSL ℝ
  let a (w : E) : ℝ := (8 * c / (‖w‖ ^ 2 + 4) ^ 2) * 2
  have hNorm (w : E) : HasFDerivAt (fun u : E => ‖u‖ ^ 2) ((2 : ℝ) • L w) w := by
    have hScalar : (2 : ℝ) • L w = (2 : ℕ) • innerSL ℝ w := by
      ext v
      change 2 * ⟪w, v⟫_ℝ = ((2 : ℕ) • innerSL ℝ w) v
      simp only [two_smul, ContinuousLinearMap.add_apply, innerSL_apply_apply]
      ring
    rw [hScalar]
    exact (hasStrictFDerivAt_norm_sq w).hasFDerivAt
  have hFirst : fderiv ℝ (fun w : E => d - c * ((4 - ‖w‖ ^ 2) / (‖w‖ ^ 2 + 4))) =
      fun w => a w • L w := by
    funext w
    have h : HasFDerivAt (fun w : E => d - c * ((4 - ‖w‖ ^ 2) / (‖w‖ ^ 2 + 4)))
        ((8 * c / (‖w‖ ^ 2 + 4) ^ 2) • ((2 : ℝ) • L w)) w :=
      (hasDerivAt_sphereDistance_radial d c (‖w‖ ^ 2) (by positivity)).comp_hasFDerivAt
        (f := fun u : E => ‖u‖ ^ 2) w (hNorm w)
    rw [h.fderiv, smul_smul]
  have hCoefficient : DifferentiableAt ℝ a 0 := by
    have hNormAt := (hNorm 0).differentiableAt
    have hPower : DifferentiableAt ℝ (fun w : E => (‖w‖ ^ 2 + 4) ^ 2) 0 :=
      (hNormAt.add_const (4 : ℝ)).pow 2
    have hNonzero : (‖(0 : E)‖ ^ 2 + 4) ^ 2 ≠ 0 := by positivity
    have hInverse : DifferentiableAt ℝ (fun w : E => ((‖w‖ ^ 2 + 4) ^ 2)⁻¹) 0 :=
      hPower.inv hNonzero
    simpa only [a, div_eq_mul_inv] using (hInverse.const_mul (8 * c)).mul_const (2 : ℝ)
  have hValue : a 0 = c := by
    norm_num [a]
    ring
  have hSecond : HasFDerivAt (fun w => a w • L w) (c • L) 0 := by
    simpa only [hValue, map_zero, ContinuousLinearMap.smulRight_zero, add_zero] using
      hCoefficient.hasFDerivAt.smul L.hasFDerivAt
  rw [hFirst, hSecond.fderiv]
  rfl

theorem sphereHalfSquaredDistance_chartHessian_of_critical {b q : E} (hq : ‖q‖ = 1)
    (hCritical : ∀ v, ⟪q, v⟫_ℝ = 0 → fderiv ℝ (sphereHalfSquaredDistance b) q v = 0) :
    fderiv ℝ (fderiv ℝ (sphereHalfSquaredDistanceInChart b q hq)) 0 =
      ⟪q, b⟫_ℝ • (innerSL ℝ (E := (ℝ ∙ (-q))ᗮ)) := by
  let c := ⟪q, b⟫_ℝ
  have hParallel := (sphereHalfSquaredDistance_tangent_critical_iff_parallel b q hq).mp hCritical
  change b = c • q at hParallel
  have hFormula := funext (sphereHalfSquaredDistanceInChart_parallel_formula q hq c)
  have hHessian : fderiv ℝ (fderiv ℝ (sphereHalfSquaredDistanceInChart (c • q) q hq)) 0 =
      c • (innerSL ℝ (E := (ℝ ∙ (-q))ᗮ)) := by
    rw [hFormula]
    exact fderiv_fderiv_sphereDistance_radial (E := (ℝ ∙ (-q))ᗮ) _ _
  rwa [← hParallel] at hHessian

theorem sphereHalfSquaredDistance_chartHessian_diagonal {b q : E} (hq : ‖q‖ = 1)
    (hCritical : ∀ v, ⟪q, v⟫_ℝ = 0 → fderiv ℝ (sphereHalfSquaredDistance b) q v = 0)
    (w : (ℝ ∙ (-q))ᗮ) :
    iteratedFDeriv ℝ 2 (sphereHalfSquaredDistanceInChart b q hq) 0 (fun _ => w) =
      ⟪q, b⟫_ℝ * ‖w‖ ^ 2 := by
  rw [iteratedFDeriv_two_apply]
  have h := sphereHalfSquaredDistance_chartHessian_of_critical (b := b) (q := q) hq hCritical
  refine (congrArg (fun f => f w w) h).trans ?_
  change ⟪q, b⟫_ℝ * ⟪w, w⟫_ℝ = ⟪q, b⟫_ℝ * ‖w‖ ^ 2
  rw [real_inner_self_eq_norm_sq]

/-- Math Workspace anchor: h-c9088fd09192915e
-/
theorem sphereHalfSquaredDistance_chartHessian_agrees_greatCircle {b q : E} (hq : ‖q‖ = 1)
    (hCritical : ∀ v, ⟪q, v⟫_ℝ = 0 → fderiv ℝ (sphereHalfSquaredDistance b) q v = 0)
    (w : (ℝ ∙ (-q))ᗮ) (hw : ‖w‖ = 1) :
    iteratedFDeriv ℝ 2 (sphereHalfSquaredDistanceInChart b q hq) 0 (fun _ => w) =
      deriv (deriv (fun t => sphereHalfSquaredDistance b (sphereGreatCircle q (w : E) t))) 0 := by
  have hOrth : ⟪q, (w : E)⟫_ℝ = 0 := by
    have h := Submodule.mem_orthogonal_singleton_iff_inner_right.mp w.property
    simpa only [inner_neg_left, neg_eq_zero] using h
  rw [sphereHalfSquaredDistance_chartHessian_diagonal hq hCritical, hw, one_pow, mul_one]
  exact (sphereGreatCircle_distance_secondDeriv_zero b (v := (w : E)) hq hw hOrth).symm

theorem sphereHalfSquaredDistance_chartHessian_definite_at_poles {b q : E} (hb : b ≠ 0)
    (hq : ‖q‖ = 1)
    (hCritical : ∀ v, ⟪q, v⟫_ℝ = 0 → fderiv ℝ (sphereHalfSquaredDistance b) q v = 0) :
    (q = ‖b‖⁻¹ • b ∧ ∀ w : (ℝ ∙ (-q))ᗮ, w ≠ 0 →
      0 < iteratedFDeriv ℝ 2 (sphereHalfSquaredDistanceInChart b q hq) 0 (fun _ => w)) ∨
    (q = -(‖b‖⁻¹ • b) ∧ ∀ w : (ℝ ∙ (-q))ᗮ, w ≠ 0 →
      iteratedFDeriv ℝ 2 (sphereHalfSquaredDistanceInChart b q hq) 0 (fun _ => w) < 0) := by
  rcases (sphereHalfSquaredDistance_tangent_critical_iff_poles hb hq).mp hCritical with hp | hp
  · left
    refine ⟨hp, fun w hw => ?_⟩
    have hCoeff : ⟪q, b⟫_ℝ = ‖b‖ := by rw [hp, (inner_sphereDistance_poles hb).1]
    rw [sphereHalfSquaredDistance_chartHessian_diagonal hq hCritical, hCoeff]
    exact mul_pos (norm_pos_iff.mpr hb) (pow_pos (norm_pos_iff.mpr hw) 2)
  · right
    refine ⟨hp, fun w hw => ?_⟩
    have hCoeff : ⟪q, b⟫_ℝ = -‖b‖ := by rw [hp, (inner_sphereDistance_poles hb).2]
    rw [sphereHalfSquaredDistance_chartHessian_diagonal hq hCritical, hCoeff]
    exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr (norm_pos_iff.mpr hb)) (pow_pos (norm_pos_iff.mpr hw) 2)

/-- Math Workspace anchor: h-c9088fd09192915e
-/
theorem sphereHalfSquaredDistance_chartHessian_bijective [FiniteDimensional ℝ E] {b q : E}
    (hb : b ≠ 0) (hq : ‖q‖ = 1)
    (hCritical : ∀ v, ⟪q, v⟫_ℝ = 0 → fderiv ℝ (sphereHalfSquaredDistance b) q v = 0) :
    Function.Bijective (fderiv ℝ (fderiv ℝ (sphereHalfSquaredDistanceInChart b q hq)) 0) := by
  rw [sphereHalfSquaredDistance_chartHessian_of_critical hq hCritical]
  let T := (ℝ ∙ (-q))ᗮ
  let c := ⟪q, b⟫_ℝ
  have hComplete : CompleteSpace T := completeSpace_coe_iff_isComplete.mpr T.complete_of_finiteDimensional
  let riesz := @InnerProductSpace.toDual ℝ T _ _ _ hComplete
  have hc : c ≠ 0 := by
    intro hz
    have h := (sphereHalfSquaredDistance_tangent_critical_iff_parallel b q hq).mp hCritical
    change b = c • q at h
    apply hb
    rwa [hz, zero_smul] at h
  have hDual : Function.Bijective (innerSL ℝ (E := T)) := by
    have hMaps : ((innerSL ℝ (E := T)) : T → StrongDual ℝ T) = riesz := by
      funext v
      ext w
      rfl
    rw [hMaps]
    exact riesz.bijective
  constructor
  · intro x y h
    apply hDual.1
    change c • innerSL ℝ x = c • innerSL ℝ y at h
    have hCancel := congrArg (fun ℓ : StrongDual ℝ T => c⁻¹ • ℓ) h
    exact (inv_smul_smul₀ hc _).symm.trans (hCancel.trans (inv_smul_smul₀ hc _))
  · intro g
    obtain ⟨x, hx⟩ := hDual.2 (c⁻¹ • g)
    refine ⟨x, ?_⟩
    change c • innerSL ℝ x = g
    exact (congrArg (fun ℓ : StrongDual ℝ T => c • ℓ) hx).trans (smul_inv_smul₀ hc g)

end MathLibrary.Analysis
