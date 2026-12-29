import MathLibrary.FunctionalAnalysis.IntegralFunctionals
import MathLibrary.FunctionalAnalysis.Volterra
import Mathlib.Analysis.Normed.Operator.Mul

/-!
# The dual norm of integration against a continuous weight

Example 3.6 uses regularized conjugate weights to approach the norm. Exercise
3.3 reduces possible equality for its signed weight to a real function.
-/

open MeasureTheory Set

namespace MathLibrary.FunctionalAnalysis

variable {𝕜 : Type*} [RCLike 𝕜]

private noncomputable def extendWeightCoordinate (f : C(unitInterval, 𝕜)) (t : ℝ) : 𝕜 :=
  f (projIcc 0 1 zero_le_one t)

private theorem continuous_extendWeightCoordinate (f : C(unitInterval, 𝕜)) :
    Continuous (extendWeightCoordinate f) :=
  f.continuous.comp continuous_projIcc

/-- Integration against a continuous weight on the closed unit interval.

Math Workspace anchor: h-d32999cf2167dd0e
-/
noncomputable def unitIntervalWeightedFunctional (w : C(unitInterval, 𝕜)) :
    C(unitInterval, 𝕜) →L[𝕜] 𝕜 :=
  (ContinuousMap.evalCLM 𝕜 (1 : unitInterval)).comp
    ((volterra 𝕜).comp (ContinuousLinearMap.mul 𝕜 C(unitInterval, 𝕜) w))

theorem unitIntervalWeightedFunctional_apply (w f : C(unitInterval, 𝕜)) :
    unitIntervalWeightedFunctional w f =
      ∫ t in (0 : ℝ)..1, w (projIcc 0 1 zero_le_one t) * f (projIcc 0 1 zero_le_one t) :=
  rfl

/-- The real and imaginary parts agree with the coordinatewise Darboux integrals.

Math Workspace anchor: h-d32999cf2167dd0e
-/
theorem unitIntervalWeightedFunctional_eq_darboux_parts (w f : C(unitInterval, 𝕜)) :
    RCLike.re (unitIntervalWeightedFunctional w f) =
      Analysis.Darboux.orientedIntegral
        (fun t => RCLike.re (w (projIcc 0 1 zero_le_one t) * f (projIcc 0 1 zero_le_one t))) 0 1 ∧
    RCLike.im (unitIntervalWeightedFunctional w f) =
      Analysis.Darboux.orientedIntegral
        (fun t => RCLike.im (w (projIcc 0 1 zero_le_one t) * f (projIcc 0 1 zero_le_one t))) 0 1 :=
  volterra_apply_darboux_parts (w * f) 1

/-- The integral of the pointwise norm of the weight. -/
noncomputable def unitIntervalWeightNormIntegral (w : C(unitInterval, 𝕜)) : ℝ :=
  ∫ t in (0 : ℝ)..1, ‖w (projIcc 0 1 zero_le_one t)‖

private theorem norm_unitIntervalWeightedFunctional_apply_le (w f : C(unitInterval, 𝕜)) :
    ‖unitIntervalWeightedFunctional w f‖ ≤ unitIntervalWeightNormIntegral w * ‖f‖ := by
  rw [unitIntervalWeightedFunctional_apply]
  have hw := continuous_extendWeightCoordinate w
  have hf := continuous_extendWeightCoordinate f
  change ‖∫ t in (0 : ℝ)..1, extendWeightCoordinate w t * extendWeightCoordinate f t‖ ≤ _
  calc
    _ ≤ ∫ t in (0 : ℝ)..1, ‖extendWeightCoordinate w t * extendWeightCoordinate f t‖ :=
      intervalIntegral.norm_integral_le_integral_norm zero_le_one
    _ ≤ ∫ t in (0 : ℝ)..1, ‖extendWeightCoordinate w t‖ * ‖f‖ := by
      refine intervalIntegral.integral_mono_on zero_le_one
        ((hw.mul hf).norm.intervalIntegrable _ _) ((hw.norm.mul_const ‖f‖).intervalIntegrable _ _)
        fun t _ => ?_
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm (projIcc 0 1 zero_le_one t)) (norm_nonneg _)
    _ = _ := intervalIntegral.integral_mul_const _ _

/-- The original continuous norming functions, with a positive addition to the denominator.

Math Workspace anchor: h-d32999cf2167dd0e
-/
noncomputable def unitIntervalRegularizedPhase (w : C(unitInterval, 𝕜)) (ε : ℝ) (hε : 0 < ε) :
    C(unitInterval, 𝕜) :=
  ⟨fun t => starRingEnd 𝕜 (w t) / ((‖w t‖ + ε : ℝ) : 𝕜),
    (RCLike.continuous_conj.comp w.continuous).div
      (RCLike.continuous_ofReal.comp (w.continuous.norm.add continuous_const))
      (fun t => RCLike.ofReal_ne_zero.mpr (by positivity))⟩

theorem norm_unitIntervalRegularizedPhase_le (w : C(unitInterval, 𝕜)) {ε : ℝ} (hε : 0 < ε) :
    ‖unitIntervalRegularizedPhase w ε hε‖ ≤ 1 := by
  refine (ContinuousMap.norm_le _ zero_le_one).2 fun t => ?_
  change ‖starRingEnd 𝕜 (w t) / ((‖w t‖ + ε : ℝ) : 𝕜)‖ ≤ 1
  rw [norm_div, RCLike.norm_conj, RCLike.norm_ofReal, abs_of_pos (by positivity)]
  exact (div_le_one (by positivity)).2 (le_add_of_nonneg_right hε.le)

theorem unitIntervalWeightedFunctional_regularizedPhase (w : C(unitInterval, 𝕜)) {ε : ℝ}
    (hε : 0 < ε) :
    unitIntervalWeightedFunctional w (unitIntervalRegularizedPhase w ε hε) =
      ((∫ t in (0 : ℝ)..1, ‖w (projIcc 0 1 zero_le_one t)‖ ^ 2 /
        (‖w (projIcc 0 1 zero_le_one t)‖ + ε) : ℝ) : 𝕜) := by
  rw [unitIntervalWeightedFunctional_apply, ← RCLike.intervalIntegral_ofReal]
  apply intervalIntegral.integral_congr
  intro t _
  let z := w (projIcc 0 1 zero_le_one t)
  change z * (starRingEnd 𝕜 z / ((‖z‖ + ε : ℝ) : 𝕜)) =
    ((‖z‖ ^ 2 / (‖z‖ + ε) : ℝ) : 𝕜)
  rw [← mul_div_assoc, RCLike.mul_conj, ← RCLike.ofReal_pow, ← RCLike.ofReal_div]

/-- The regularized phase gives a real nonnegative value and the textbook integral error bound.

Math Workspace anchor: h-d32999cf2167dd0e
-/
theorem unitIntervalRegularizedPhase_error (w : C(unitInterval, 𝕜)) {ε : ℝ} (hε : 0 < ε) :
    let v := RCLike.re (unitIntervalWeightedFunctional w (unitIntervalRegularizedPhase w ε hε))
    0 ≤ v ∧
      unitIntervalWeightNormIntegral w - v =
        (∫ t in (0 : ℝ)..1, ε * ‖w (projIcc 0 1 zero_le_one t)‖ /
          (‖w (projIcc 0 1 zero_le_one t)‖ + ε)) ∧
      0 ≤ unitIntervalWeightNormIntegral w - v ∧ unitIntervalWeightNormIntegral w - v ≤ ε := by
  let m (t : ℝ) := ‖extendWeightCoordinate w t‖
  have hm : Continuous m := (continuous_extendWeightCoordinate w).norm
  have hden (t : ℝ) : 0 < m t + ε := add_pos_of_nonneg_of_pos (norm_nonneg _) hε
  have hratio : Continuous (fun t => m t ^ 2 / (m t + ε)) :=
    (hm.pow 2).div (hm.add continuous_const) fun t => (hden t).ne'
  have herror : Continuous (fun t => ε * m t / (m t + ε)) :=
    (continuous_const.mul hm).div (hm.add continuous_const) fun t => (hden t).ne'
  have heq : unitIntervalWeightNormIntegral w - (∫ t in (0 : ℝ)..1, m t ^ 2 / (m t + ε)) =
      ∫ t in (0 : ℝ)..1, ε * m t / (m t + ε) := by
    change (∫ t in (0 : ℝ)..1, m t) - (∫ t in (0 : ℝ)..1, m t ^ 2 / (m t + ε)) = _
    rw [← intervalIntegral.integral_sub (hm.intervalIntegrable _ _) (hratio.intervalIntegrable _ _)]
    apply intervalIntegral.integral_congr
    intro t _
    field_simp [(hden t).ne']
    ring
  dsimp only
  rw [unitIntervalWeightedFunctional_regularizedPhase w hε, RCLike.ofReal_re]
  let v := ∫ t in (0 : ℝ)..1, m t ^ 2 / (m t + ε)
  let error := ∫ t in (0 : ℝ)..1, ε * m t / (m t + ε)
  change 0 ≤ v ∧ unitIntervalWeightNormIntegral w - v = error ∧
    0 ≤ unitIntervalWeightNormIntegral w - v ∧ unitIntervalWeightNormIntegral w - v ≤ ε
  change unitIntervalWeightNormIntegral w - v = error at heq
  rw [heq]
  refine ⟨intervalIntegral.integral_nonneg zero_le_one
    (fun t _ => div_nonneg (sq_nonneg (m t)) (hden t).le), rfl, ?_, ?_⟩
  · exact intervalIntegral.integral_nonneg zero_le_one fun t _ =>
      div_nonneg (mul_nonneg hε.le (norm_nonneg (extendWeightCoordinate w t))) (hden t).le
  · calc
      _ ≤ ∫ _ in (0 : ℝ)..1, ε := by
        refine intervalIntegral.integral_mono_on zero_le_one (herror.intervalIntegrable _ _)
          (continuous_const.intervalIntegrable _ _) fun t _ => ?_
        exact (div_le_iff₀ (hden t)).2 (mul_le_mul_of_nonneg_left
          (le_add_of_nonneg_right hε.le) hε.le)
      _ = _ := by simp

/-- The functional has operator norm equal to the integral of the pointwise norm of its weight.

Math Workspace anchor: h-d32999cf2167dd0e
-/
theorem norm_unitIntervalWeightedFunctional (w : C(unitInterval, 𝕜)) :
    ‖unitIntervalWeightedFunctional w‖ = unitIntervalWeightNormIntegral w := by
  apply le_antisymm
  · refine (unitIntervalWeightedFunctional w).opNorm_le_bound ?_
      (norm_unitIntervalWeightedFunctional_apply_le w)
    exact intervalIntegral.integral_nonneg zero_le_one fun _ _ => norm_nonneg _
  · by_contra! h
    let ε := (unitIntervalWeightNormIntegral w - ‖unitIntervalWeightedFunctional w‖) / 2
    have hε : 0 < ε := by dsimp [ε]; linarith
    let f := unitIntervalRegularizedPhase w ε hε
    have hupper : RCLike.re (unitIntervalWeightedFunctional w f) ≤
        ‖unitIntervalWeightedFunctional w‖ :=
      (RCLike.re_le_norm _).trans (by
        simpa only [mul_one] using (unitIntervalWeightedFunctional w).le_opNorm_of_le
          (norm_unitIntervalRegularizedPhase_le w hε))
    have herror := (unitIntervalRegularizedPhase_error w hε).2.2.2
    change unitIntervalWeightNormIntegral w - RCLike.re (unitIntervalWeightedFunctional w f) ≤ ε
      at herror
    dsimp [ε] at herror
    linarith

/-- Ordinary integration has norm one, attained by the constant function one.

Math Workspace anchor: h-d32999cf2167dd0e
-/
theorem unitIntervalWeightedFunctional_one (𝕜 : Type*) [RCLike 𝕜] :
    ‖unitIntervalWeightedFunctional (1 : C(unitInterval, 𝕜))‖ = 1 ∧
      unitIntervalWeightedFunctional (1 : C(unitInterval, 𝕜)) 1 = 1 := by
  constructor
  · rw [norm_unitIntervalWeightedFunctional]
    change (∫ _ in (0 : ℝ)..1, ‖(1 : 𝕜)‖) = 1
    simp
  · change (∫ _ in (0 : ℝ)..1, (1 : 𝕜) * 1) = 1
    simp

/-- The signed weight `2t - 1` regarded as scalar-valued.

Math Workspace anchor: h-354ac82a94a8d0d1
-/
noncomputable def unitIntervalSignedWeight (𝕜 : Type*) [RCLike 𝕜] : C(unitInterval, 𝕜) :=
  ⟨fun t => ((unitIntervalWeight (t : ℝ) : ℝ) : 𝕜),
    RCLike.continuous_ofReal.comp (((continuous_const.mul continuous_subtype_val).sub continuous_const))⟩

theorem norm_unitIntervalSignedWeightFunctional (𝕜 : Type*) [RCLike 𝕜] :
    ‖unitIntervalWeightedFunctional (unitIntervalSignedWeight 𝕜)‖ = 1 / 2 := by
  rw [norm_unitIntervalWeightedFunctional, ← integral_abs_unitIntervalWeight]
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le zero_le_one] at ht
  change ‖((unitIntervalWeight (projIcc 0 1 zero_le_one t) : ℝ) : 𝕜)‖ = |unitIntervalWeight t|
  rw [RCLike.norm_ofReal, projIcc_of_mem zero_le_one ht]

/-- The real part of a continuous scalar-valued function. -/
noncomputable def unitIntervalRealPart (f : C(unitInterval, 𝕜)) : C(unitInterval, ℝ) :=
  ⟨fun t => RCLike.re (f t), RCLike.continuous_re.comp f.continuous⟩

theorem norm_unitIntervalRealPart_le (f : C(unitInterval, 𝕜)) : ‖unitIntervalRealPart f‖ ≤ ‖f‖ :=
  (ContinuousMap.norm_le _ (norm_nonneg _)).2 fun t =>
    (RCLike.norm_re_le_norm _).trans (f.norm_coe_le_norm t)

theorem unitIntervalSignedWeightFunctional_realPart (f : C(unitInterval, 𝕜)) :
    RCLike.re (unitIntervalWeightedFunctional (unitIntervalSignedWeight 𝕜) f) =
      unitIntervalWeightedIntegral (unitIntervalRealPart f) := by
  let W := unitIntervalSignedWeight 𝕜
  have hcont : Continuous (fun t : ℝ => extendWeightCoordinate W t * extendWeightCoordinate f t) :=
    (continuous_extendWeightCoordinate W).mul (continuous_extendWeightCoordinate f)
  have h := hcont.intervalIntegrable (μ := volume) 0 1
  rw [unitIntervalWeightedFunctional_apply, unitIntervalWeightedIntegral_apply]
  change (RCLike.reCLM : 𝕜 →L[ℝ] ℝ)
    (∫ t in (0 : ℝ)..1, extendWeightCoordinate W t * extendWeightCoordinate f t) = _
  rw [← (RCLike.reCLM : 𝕜 →L[ℝ] ℝ).intervalIntegral_comp_comm h]
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le zero_le_one] at ht
  change RCLike.re (((unitIntervalWeight (projIcc 0 1 zero_le_one t) : ℝ) : 𝕜) *
    f (projIcc 0 1 zero_le_one t)) = unitIntervalWeight t * RCLike.re (f (projIcc 0 1 zero_le_one t))
  rw [RCLike.re_ofReal_mul, projIcc_of_mem zero_le_one ht]

/-- No function in the closed unit ball attains the signed-weight functional's norm.

Math Workspace anchor: h-354ac82a94a8d0d1
-/
theorem unitIntervalSignedWeightFunctional_not_attained (𝕜 : Type*) [RCLike 𝕜] :
    ¬ ∃ f : C(unitInterval, 𝕜), ‖f‖ ≤ 1 ∧
      ‖unitIntervalWeightedFunctional (unitIntervalSignedWeight 𝕜) f‖ =
        ‖unitIntervalWeightedFunctional (unitIntervalSignedWeight 𝕜)‖ := by
  rintro ⟨f, hf, hfL⟩
  let L := unitIntervalWeightedFunctional (unitIntervalSignedWeight 𝕜)
  let z := L f
  have hz : ‖z‖ = 1 / 2 := hfL.trans (norm_unitIntervalSignedWeightFunctional 𝕜)
  let c : 𝕜 := starRingEnd 𝕜 z / ((‖z‖ : ℝ) : 𝕜)
  have hc : ‖c‖ = 1 := by
    change ‖starRingEnd 𝕜 z / ((‖z‖ : ℝ) : 𝕜)‖ = _
    rw [norm_div, RCLike.norm_conj, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg z), hz]
    norm_num
  let g := c • f
  have hg : ‖g‖ ≤ 1 := by simpa only [g, norm_smul, hc, one_mul] using hf
  have hgL : L g = ((1 / 2 : ℝ) : 𝕜) := by
    change L (c • f) = _
    rw [map_smul, smul_eq_mul]
    change (starRingEnd 𝕜 z / ((‖z‖ : ℝ) : 𝕜)) * z = _
    rw [div_mul_eq_mul_div, RCLike.conj_mul, ← RCLike.ofReal_pow, ← RCLike.ofReal_div, hz]
    norm_num
  let u := unitIntervalRealPart g
  have hu : ‖u‖ ≤ 1 := (norm_unitIntervalRealPart_le g).trans hg
  have huL : unitIntervalWeightedIntegral u = 1 / 2 := by
    rw [← unitIntervalSignedWeightFunctional_realPart g]
    change RCLike.re (L g) = _
    rw [hgL, RCLike.ofReal_re]
  have hbound := unitIntervalWeightedIntegral.le_opNorm u
  rw [huL, norm_unitIntervalWeightedIntegral, Real.norm_eq_abs, abs_of_nonneg (by norm_num)] at hbound
  have hunit : ‖u‖ = 1 := le_antisymm hu (by linarith)
  exact unitIntervalWeightedIntegral_norm_not_attained ⟨u, hunit, by
    rw [huL, norm_unitIntervalWeightedIntegral, Real.norm_eq_abs, abs_of_nonneg (by norm_num)]⟩

end MathLibrary.FunctionalAnalysis
