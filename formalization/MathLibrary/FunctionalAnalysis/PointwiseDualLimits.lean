import MathLibrary.FunctionalAnalysis.IntegralFunctionals
import MathLibrary.FunctionalAnalysis.OperatorCompleteness
import MathLibrary.FunctionalAnalysis.PolynomialEndpointSlope
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Pointwise limits of difference quotients and evaluations

Example 3.9 takes right difference quotients of polynomial restrictions.
Exercise 3.2 compares pointwise convergence of evaluations with norm convergence.
-/

open Filter Set
open scoped Topology

namespace MathLibrary.FunctionalAnalysis

variable {𝕜 : Type*} [RCLike 𝕜]

/-- The step `1 / (n + 1)` enumerates the positive reciprocal steps in the book. -/
noncomputable def unitIntervalReciprocalPoint (n : ℕ) : unitInterval :=
  ⟨1 / ((n : ℝ) + 1), by positivity,
    (div_le_one (by positivity)).2 (le_add_of_nonneg_left (Nat.cast_nonneg n))⟩

theorem unitIntervalReciprocalPoint_pos (n : ℕ) : 0 < (unitIntervalReciprocalPoint n : ℝ) := by
  change 0 < 1 / ((n : ℝ) + 1)
  positivity

theorem unitIntervalReciprocalPoint_ne_zero (n : ℕ) : unitIntervalReciprocalPoint n ≠ 0 := by
  intro h
  have hpos := unitIntervalReciprocalPoint_pos n
  rw [h] at hpos
  exact (lt_irrefl (0 : ℝ)) hpos

theorem unitIntervalReciprocalPoint_tendsto : Tendsto unitIntervalReciprocalPoint atTop (𝓝 0) :=
  tendsto_subtype_rng.2 (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))

/-- The difference of two point evaluations on the closed unit interval. -/
noncomputable def unitIntervalEvalDifference (𝕜 : Type*) [RCLike 𝕜] (s t : unitInterval) :
    C(unitInterval, 𝕜) →L[𝕜] 𝕜 :=
  ContinuousMap.evalCLM 𝕜 s - ContinuousMap.evalCLM 𝕜 t

private noncomputable def evaluationRampFraction (s t : unitInterval) (hst : s < t)
    (u : unitInterval) : ℝ :=
  (((projIcc (s : ℝ) (t : ℝ) hst.le (u : ℝ)) : ℝ) - (s : ℝ)) / ((t : ℝ) - (s : ℝ))

/-- The textbook function that is one up to `s`, affine to `t`, and minus one afterwards.

Math Workspace anchor: h-213389a9e716cb2e
-/
noncomputable def unitIntervalEvaluationRamp (𝕜 : Type*) [RCLike 𝕜]
    (s t : unitInterval) (hst : s < t) : C(unitInterval, 𝕜) := by
  have hp : Continuous fun u : unitInterval =>
      ((projIcc (s : ℝ) (t : ℝ) hst.le (u : ℝ)) : ℝ) :=
    continuous_subtype_val.comp (continuous_projIcc.comp continuous_subtype_val)
  have hc : Continuous (evaluationRampFraction s t hst) :=
    (hp.sub continuous_const).div_const _
  exact ⟨fun u => ((1 - 2 * evaluationRampFraction s t hst u : ℝ) : 𝕜),
    RCLike.continuous_ofReal.comp (continuous_const.sub (continuous_const.mul hc))⟩

theorem unitIntervalEvaluationRamp_values (𝕜 : Type*) [RCLike 𝕜]
    (s t : unitInterval) (hst : s < t) (u : unitInterval) :
    (u ≤ s → unitIntervalEvaluationRamp 𝕜 s t hst u = 1) ∧
    (s ≤ u → u ≤ t → unitIntervalEvaluationRamp 𝕜 s t hst u =
      ((1 - 2 * (((u : ℝ) - (s : ℝ)) / ((t : ℝ) - (s : ℝ))) : ℝ) : 𝕜)) ∧
    (t ≤ u → unitIntervalEvaluationRamp 𝕜 s t hst u = -1) := by
  refine ⟨fun hu => ?_, fun hsu hut => ?_, fun hu => ?_⟩
  · change ((1 - 2 * evaluationRampFraction s t hst u : ℝ) : 𝕜) = 1
    have hu' : (u : ℝ) ≤ (s : ℝ) := hu
    rw [evaluationRampFraction, projIcc_of_le_left _ hu']
    simp
  · change ((1 - 2 * evaluationRampFraction s t hst u : ℝ) : 𝕜) = _
    rw [evaluationRampFraction, projIcc_of_mem _ (show (u : ℝ) ∈ Icc (s : ℝ) (t : ℝ) from ⟨hsu, hut⟩)]
  · change ((1 - 2 * evaluationRampFraction s t hst u : ℝ) : 𝕜) = -1
    have hu' : (t : ℝ) ≤ (u : ℝ) := hu
    rw [evaluationRampFraction, projIcc_of_right_le _ hu']
    change ((1 - 2 * (((t : ℝ) - (s : ℝ)) / ((t : ℝ) - (s : ℝ))) : ℝ) : 𝕜) = -1
    have hst' : (s : ℝ) < (t : ℝ) := hst
    have hd : (t : ℝ) - (s : ℝ) ≠ 0 := (sub_pos.mpr hst').ne'
    rw [div_self hd]
    norm_num

theorem norm_unitIntervalEvaluationRamp (𝕜 : Type*) [RCLike 𝕜]
    (s t : unitInterval) (hst : s < t) :
    ‖unitIntervalEvaluationRamp 𝕜 s t hst‖ = 1 := by
  apply le_antisymm
  · refine (ContinuousMap.norm_le _ zero_le_one).2 fun u => ?_
    let r := projIcc (s : ℝ) (t : ℝ) hst.le (u : ℝ)
    have hd : 0 < (t : ℝ) - (s : ℝ) := sub_pos.mpr hst
    have h₀ : 0 ≤ evaluationRampFraction s t hst u :=
      div_nonneg (sub_nonneg.mpr r.property.1) hd.le
    have h₁ : evaluationRampFraction s t hst u ≤ 1 :=
      (div_le_one hd).2 (sub_le_sub_right r.property.2 _)
    change ‖((1 - 2 * evaluationRampFraction s t hst u : ℝ) : 𝕜)‖ ≤ 1
    rw [RCLike.norm_ofReal]
    exact abs_le.2 ⟨by linarith, by linarith⟩
  · have h := (unitIntervalEvaluationRamp 𝕜 s t hst).norm_coe_le_norm s
    rw [(unitIntervalEvaluationRamp_values 𝕜 s t hst s).1 le_rfl, norm_one] at h
    exact h

private theorem norm_unitIntervalEvalDifference_of_lt (𝕜 : Type*) [RCLike 𝕜]
    {s t : unitInterval} (hst : s < t) : ‖unitIntervalEvalDifference 𝕜 s t‖ = 2 := by
  apply le_antisymm
  · let Es : C(unitInterval, 𝕜) →L[𝕜] 𝕜 := ContinuousMap.evalCLM 𝕜 s
    let Et : C(unitInterval, 𝕜) →L[𝕜] 𝕜 := ContinuousMap.evalCLM 𝕜 t
    change ‖Es - Et‖ ≤ 2
    have hs : ‖Es‖ = 1 := norm_unitIntervalEval 𝕜 s
    have ht : ‖Et‖ = 1 := norm_unitIntervalEval 𝕜 t
    exact (norm_sub_le Es Et).trans_eq (by rw [hs, ht]; norm_num)
  · let f := unitIntervalEvaluationRamp 𝕜 s t hst
    have he : unitIntervalEvalDifference 𝕜 s t f = 2 := by
      change f s - f t = 2
      rw [(unitIntervalEvaluationRamp_values 𝕜 s t hst s).1 le_rfl,
        (unitIntervalEvaluationRamp_values 𝕜 s t hst t).2.2 le_rfl]
      norm_num
    have h := (unitIntervalEvalDifference 𝕜 s t).le_opNorm f
    rw [he, RCLike.norm_two, norm_unitIntervalEvaluationRamp 𝕜 s t hst, mul_one] at h
    exact h

/-- Distinct point evaluations are at operator-norm distance two.

Math Workspace anchor: h-213389a9e716cb2e
-/
theorem norm_unitIntervalEvalDifference (𝕜 : Type*) [RCLike 𝕜] (s t : unitInterval) :
    ‖unitIntervalEvalDifference 𝕜 s t‖ = if s = t then 0 else 2 := by
  rcases lt_trichotomy s t with hst | rfl | hts
  · rw [if_neg hst.ne, norm_unitIntervalEvalDifference_of_lt 𝕜 hst]
  · rw [if_pos rfl]
    let E : C(unitInterval, 𝕜) →L[𝕜] 𝕜 := ContinuousMap.evalCLM 𝕜 s
    change ‖E - E‖ = 0
    rw [sub_self E]
    exact @norm_zero (C(unitInterval, 𝕜) →L[𝕜] 𝕜) inferInstance
  · rw [if_neg hts.ne']
    let Es : C(unitInterval, 𝕜) →L[𝕜] 𝕜 := ContinuousMap.evalCLM 𝕜 s
    let Et : C(unitInterval, 𝕜) →L[𝕜] 𝕜 := ContinuousMap.evalCLM 𝕜 t
    exact (norm_sub_rev Es Et).trans (norm_unitIntervalEvalDifference_of_lt 𝕜 hts)

/-- Evaluations at the reciprocal points converge pointwise to evaluation at zero.

Math Workspace anchor: h-213389a9e716cb2e
-/
theorem unitIntervalReciprocalEval_pointwise (f : C(unitInterval, 𝕜)) :
    Tendsto (fun n => (ContinuousMap.evalCLM 𝕜 (unitIntervalReciprocalPoint n)) f) atTop
      (𝓝 ((ContinuousMap.evalCLM 𝕜 (0 : unitInterval)) f)) :=
  (f.continuous.tendsto 0).comp unitIntervalReciprocalPoint_tendsto

theorem norm_unitIntervalReciprocalEval_sub_zero (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) :
    ‖(ContinuousMap.evalCLM 𝕜 (unitIntervalReciprocalPoint n) : C(unitInterval, 𝕜) →L[𝕜] 𝕜) -
      ContinuousMap.evalCLM 𝕜 0‖ = 2 := by
  change ‖unitIntervalEvalDifference 𝕜 (unitIntervalReciprocalPoint n) 0‖ = _
  rw [norm_unitIntervalEvalDifference, if_neg (unitIntervalReciprocalPoint_ne_zero n)]

/-- No operator-norm limit exists, since only the zero-point evaluation could be a limit.

Math Workspace anchor: h-213389a9e716cb2e
-/
theorem unitIntervalReciprocalEval_no_norm_limit (𝕜 : Type*) [RCLike 𝕜] :
    ¬ ∃ L : C(unitInterval, 𝕜) →L[𝕜] 𝕜,
      Tendsto (fun n => ContinuousMap.evalCLM 𝕜 (unitIntervalReciprocalPoint n)) atTop (𝓝 L) := by
  rintro ⟨L, hL⟩
  have hL0 : L = ContinuousMap.evalCLM 𝕜 (0 : unitInterval) := by
    ext f
    have hA := ((ContinuousLinearMap.apply 𝕜 𝕜 f).continuous.tendsto L).comp hL
    exact tendsto_nhds_unique hA (unitIntervalReciprocalEval_pointwise f)
  subst L
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop (α := C(unitInterval, 𝕜) →L[𝕜] 𝕜)).mp hL 1 zero_lt_one
  have h := hN N le_rfl
  let E : C(unitInterval, 𝕜) →L[𝕜] 𝕜 := ContinuousMap.evalCLM 𝕜 (unitIntervalReciprocalPoint N)
  let E₀ : C(unitInterval, 𝕜) →L[𝕜] 𝕜 := ContinuousMap.evalCLM 𝕜 0
  change dist E E₀ < 1 at h
  rw [dist_eq_norm E E₀] at h
  have hnorm : ‖E - E₀‖ = 2 := norm_unitIntervalReciprocalEval_sub_zero 𝕜 N
  rw [hnorm] at h
  norm_num at h

/-- The continuous linear right difference quotient on the polynomial restriction subspace.

Math Workspace anchor: h-2ad728a1f22afd3c
-/
noncomputable def endpointPolynomialDifferenceQuotient (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) :
    endpointPolynomialRestrictions 𝕜 →L[𝕜] 𝕜 :=
  ((n + 1 : ℕ) : 𝕜) •
    ((unitIntervalEvalDifference 𝕜 (unitIntervalReciprocalPoint n) 0).comp
      (endpointPolynomialRestrictions 𝕜).subtypeL)

theorem endpointPolynomialDifferenceQuotient_apply (n : ℕ) (p : endpointPolynomialRestrictions 𝕜) :
    endpointPolynomialDifferenceQuotient 𝕜 n p =
      ((n + 1 : ℕ) : 𝕜) * (p.val (unitIntervalReciprocalPoint n) - p.val 0) :=
  rfl

theorem norm_endpointPolynomialDifferenceQuotient_apply_le (n : ℕ)
    (p : endpointPolynomialRestrictions 𝕜) :
    ‖endpointPolynomialDifferenceQuotient 𝕜 n p‖ ≤ 2 * ((n : ℝ) + 1) * ‖p‖ := by
  rw [endpointPolynomialDifferenceQuotient_apply, norm_mul, RCLike.norm_natCast, Nat.cast_add, Nat.cast_one]
  have h := (norm_sub_le _ _).trans (add_le_add
    (p.val.norm_coe_le_norm (unitIntervalReciprocalPoint n)) (p.val.norm_coe_le_norm 0))
  change ‖p.val (unitIntervalReciprocalPoint n) - p.val 0‖ ≤ ‖p‖ + ‖p‖ at h
  calc
    _ ≤ ((n : ℝ) + 1) * (‖p‖ + ‖p‖) := mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by ring

/-- Use the ordinary operator norm on the dual of the polynomial restriction subspace. -/
noncomputable instance instNormedAddCommGroupEndpointPolynomialDual :
    NormedAddCommGroup (endpointPolynomialRestrictions 𝕜 →L[𝕜] 𝕜) :=
  @ContinuousLinearMap.toNormedAddCommGroup 𝕜 𝕜 (endpointPolynomialRestrictions 𝕜) 𝕜
    inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance
    (RingHom.id 𝕜) inferInstance

/-- The right difference quotient converges on each polynomial to its endpoint slope.

Math Workspace anchor: h-2ad728a1f22afd3c
-/
theorem endpointPolynomialDifferenceQuotient_pointwise (p : endpointPolynomialRestrictions 𝕜) :
    Tendsto (fun n => endpointPolynomialDifferenceQuotient 𝕜 n p) atTop
      (𝓝 (polynomialEndpointSlope 𝕜 p)) := by
  have hstep : Tendsto (fun n => (unitIntervalReciprocalPoint n : ℝ)) atTop
      (𝓝[Icc (0 : ℝ) 1 \ {0}] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ),
      Eventually.of_forall fun n => ⟨(unitIntervalReciprocalPoint n).property,
        (unitIntervalReciprocalPoint_pos n).ne'⟩⟩
  have h := (hasDerivWithinAt_iff_tendsto_slope.1 (polynomialEndpointSlope_hasDerivWithinAt p)).comp hstep
  refine h.congr' (Eventually.of_forall fun n => ?_)
  change slope (fun t : ℝ => p.val (projIcc 0 1 zero_le_one t)) 0
    (unitIntervalReciprocalPoint n : ℝ) = endpointPolynomialDifferenceQuotient 𝕜 n p
  rw [slope_def_module, sub_zero, endpointPolynomialDifferenceQuotient_apply,
    projIcc_of_mem zero_le_one (unitIntervalReciprocalPoint n).property, projIcc_left]
  change (((1 / ((n : ℝ) + 1)) : ℝ)⁻¹ •
    (p.val (unitIntervalReciprocalPoint n) - p.val 0)) = _
  rw [one_div, inv_inv, Algebra.smul_def, RCLike.algebraMap_eq_ofReal,
    RCLike.ofReal_add, RCLike.ofReal_natCast, RCLike.ofReal_one, Nat.cast_add, Nat.cast_one]

/-- A Cauchy sequence in the dual would have a continuous limit, unlike this pointwise limit.

Math Workspace anchor: h-2ad728a1f22afd3c
-/
theorem endpointPolynomialDifferenceQuotient_not_cauchy (𝕜 : Type*) [RCLike 𝕜] :
    ¬ CauchySeq (endpointPolynomialDifferenceQuotient 𝕜) := by
  intro h
  letI : CompleteSpace (endpointPolynomialRestrictions 𝕜 →L[𝕜] 𝕜) :=
    ContinuousLinearMap.instCompleteSpace (E := endpointPolynomialRestrictions 𝕜)
      (F := 𝕜) (σ := RingHom.id 𝕜)
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete h
  have heq : (fun p : endpointPolynomialRestrictions 𝕜 => L p) =
      (fun p => polynomialEndpointSlope 𝕜 p) := by
    funext p
    have hA := ((ContinuousLinearMap.apply 𝕜 𝕜 p).continuous.tendsto L).comp hL
    exact tendsto_nhds_unique hA (endpointPolynomialDifferenceQuotient_pointwise p)
  have hc : ContinuousAt (fun p : endpointPolynomialRestrictions 𝕜 => L p) 0 :=
    L.continuous.continuousAt
  rw [heq] at hc
  exact polynomialEndpointSlope_not_continuousAt_zero 𝕜 hc

end MathLibrary.FunctionalAnalysis
