import MathLibrary.FunctionalAnalysis.PolynomialLimits
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Analysis.Normed.Group.Submodule
import Mathlib.Analysis.Normed.Lp.ProdLp
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.RCLike.Basic

/-!
# Endpoint differentiation on polynomial restrictions

Example 3.7 uses the supremum norm of the restriction to the unit interval.
Exercise 3.4 adds the supremum norm of the derivative to this norm.
-/

open Filter Set
open scoped Polynomial Topology

namespace MathLibrary.FunctionalAnalysis

variable {𝕜 : Type*} [RCLike 𝕜]

/-- Restrict a polynomial with real or complex coefficients to the real unit interval.

Math Workspace anchor: h-43e2d38716e63e66
-/
noncomputable def endpointPolynomialRestriction (𝕜 : Type*) [RCLike 𝕜] :
    𝕜[X] →ₗ[𝕜] C(unitInterval, 𝕜) where
  toFun p := ⟨fun t => p.eval ((t : ℝ) : 𝕜),
    p.continuous.comp (RCLike.continuous_ofReal.comp continuous_subtype_val)⟩
  map_add' p q := by
    ext t
    exact Polynomial.eval_add
  map_smul' c p := by
    ext t
    exact Polynomial.eval_smul c p ((t : ℝ) : 𝕜)

theorem endpointPolynomialRestriction_apply (p : 𝕜[X]) (t : unitInterval) :
    endpointPolynomialRestriction 𝕜 p t = p.eval ((t : ℝ) : 𝕜) :=
  rfl

private theorem polynomial_eq_zero_of_unitInterval (p : 𝕜[X])
    (hp : ∀ t : unitInterval, p.eval ((t : ℝ) : 𝕜) = 0) : p = 0 := by
  apply p.eq_zero_of_infinite_isRoot
  have hinf : (Icc (0 : ℝ) 1).Infinite := Icc_infinite zero_lt_one
  refine (hinf.image (f := fun t : ℝ => (t : 𝕜)) RCLike.ofReal_injective.injOn).mono ?_
  rintro _ ⟨t, ht, rfl⟩
  exact hp ⟨t, ht⟩

theorem endpointPolynomialRestriction_injective (𝕜 : Type*) [RCLike 𝕜] :
    Function.Injective (endpointPolynomialRestriction 𝕜) := by
  intro p q h
  apply sub_eq_zero.mp
  apply polynomial_eq_zero_of_unitInterval
  intro t
  rw [Polynomial.eval_sub]
  exact sub_eq_zero.mpr (DFunLike.congr_fun h t)

/-- The actual polynomial restriction subspace with its inherited supremum norm.

Math Workspace anchor: h-43e2d38716e63e66
-/
noncomputable def endpointPolynomialRestrictions (𝕜 : Type*) [RCLike 𝕜] :
    Submodule 𝕜 C(unitInterval, 𝕜) :=
  (endpointPolynomialRestriction 𝕜).range

noncomputable def endpointPolynomialOf (p : 𝕜[X]) : endpointPolynomialRestrictions 𝕜 :=
  ⟨endpointPolynomialRestriction 𝕜 p, ⟨p, rfl⟩⟩

private noncomputable def endpointPolynomialEquiv (𝕜 : Type*) [RCLike 𝕜] :
    𝕜[X] ≃ₗ[𝕜] endpointPolynomialRestrictions 𝕜 :=
  LinearEquiv.ofInjective (endpointPolynomialRestriction 𝕜) (endpointPolynomialRestriction_injective 𝕜)

/-- The derivative on restrictions, computed using the unique polynomial representative.

Math Workspace anchor: h-43e2d38716e63e66
-/
noncomputable def endpointRestrictedDerivative (𝕜 : Type*) [RCLike 𝕜] :
    endpointPolynomialRestrictions 𝕜 →ₗ[𝕜] C(unitInterval, 𝕜) :=
  (endpointPolynomialRestriction 𝕜).comp
    (Polynomial.derivative.comp (endpointPolynomialEquiv 𝕜).symm.toLinearMap)

theorem endpointRestrictedDerivative_of (p : 𝕜[X]) :
    endpointRestrictedDerivative 𝕜 (endpointPolynomialOf p) =
      endpointPolynomialRestriction 𝕜 p.derivative := by
  have h : (endpointPolynomialEquiv 𝕜).symm (endpointPolynomialOf p) = p :=
    (endpointPolynomialEquiv 𝕜).symm_apply_apply p
  exact congrArg (fun q : 𝕜[X] => endpointPolynomialRestriction 𝕜 q.derivative) h

/-- The textbook functional taking the right derivative at zero.

Math Workspace anchor: h-43e2d38716e63e66
-/
noncomputable def polynomialEndpointSlope (𝕜 : Type*) [RCLike 𝕜] :
    endpointPolynomialRestrictions 𝕜 →ₗ[𝕜] 𝕜 :=
  (ContinuousMap.evalCLM 𝕜 (0 : unitInterval)).toLinearMap.comp (endpointRestrictedDerivative 𝕜)

theorem polynomialEndpointSlope_of (p : 𝕜[X]) :
    polynomialEndpointSlope 𝕜 (endpointPolynomialOf p) = p.derivative.eval 0 := by
  change endpointRestrictedDerivative 𝕜 (endpointPolynomialOf p) (0 : unitInterval) = _
  rw [endpointRestrictedDerivative_of, endpointPolynomialRestriction_apply]
  exact congrArg p.derivative.eval RCLike.ofReal_zero

/-- At the left endpoint the functional agrees with the derivative within the closed interval.

Math Workspace anchor: h-43e2d38716e63e66
-/
theorem polynomialEndpointSlope_hasDerivWithinAt (f : endpointPolynomialRestrictions 𝕜) :
    HasDerivWithinAt (fun t : ℝ => f.val (projIcc 0 1 zero_le_one t))
      (polynomialEndpointSlope 𝕜 f) (Icc 0 1) 0 := by
  obtain ⟨p, hp⟩ := f.property
  have hf : endpointPolynomialOf p = f := Subtype.ext hp
  rw [← hf, polynomialEndpointSlope_of]
  let e : ℝ →L[ℝ] 𝕜 := RCLike.ofRealCLM
  have h₁ := (p.hasDerivAt (e (0 : ℝ))).hasFDerivAt.restrictScalars ℝ
  have h₂ : HasDerivAt (e : ℝ → 𝕜) (e 1) 0 := e.hasFDerivAt.hasDerivAt
  have hpoly : HasDerivAt (fun t : ℝ => p.eval (t : 𝕜)) (p.derivative.eval 0) 0 := by
    have h := h₁.comp_hasDerivAt 0 h₂
    change HasDerivAt (fun t : ℝ => p.eval (t : 𝕜))
      (((1 : ℝ) : 𝕜) • p.derivative.eval (((0 : ℝ) : 𝕜))) (0 : ℝ) at h
    simpa only [RCLike.ofReal_one, RCLike.ofReal_zero, one_smul] using h
  refine hpoly.hasDerivWithinAt.congr (fun t ht => ?_) ?_
  · rw [projIcc_of_mem zero_le_one ht]
    rfl
  · rw [projIcc_of_mem zero_le_one (show (0 : ℝ) ∈ Icc 0 1 from ⟨le_rfl, zero_le_one⟩)]
    rfl

/-- The polynomial `(1 - X)^n` used to test the endpoint slope.

Math Workspace anchor: h-43e2d38716e63e66
-/
noncomputable def endpointPowerPolynomial (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) : 𝕜[X] :=
  (1 - Polynomial.X) ^ n

theorem endpointPowerPolynomial_eval (n : ℕ) (z : 𝕜) :
    (endpointPowerPolynomial 𝕜 n).eval z = (1 - z) ^ n := by
  simp [endpointPowerPolynomial]

theorem endpointPowerPolynomial_derivative_eval (n : ℕ) (z : 𝕜) :
    (endpointPowerPolynomial 𝕜 (n + 1)).derivative.eval z =
      -((n + 1 : ℕ) : 𝕜) * (1 - z) ^ n := by
  rw [endpointPowerPolynomial, Polynomial.derivative_pow_succ]
  simp [mul_comm]
  ring

private theorem norm_one_sub_unitInterval_pow_le (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) (t : unitInterval) :
    ‖(1 - ((t : ℝ) : 𝕜)) ^ n‖ ≤ 1 := by
  rw [norm_pow, ← RCLike.ofReal_one, ← RCLike.ofReal_sub, RCLike.norm_ofReal,
    abs_of_nonneg (sub_nonneg.mpr t.property.2)]
  simpa only [one_pow] using
    pow_le_pow_left₀ (sub_nonneg.mpr t.property.2) (sub_le_self 1 t.property.1) n

/-- The original powers have supremum norm one and endpoint slope minus the degree.

Math Workspace anchor: h-43e2d38716e63e66
-/
theorem endpointPowerPolynomial_norm_and_slope (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) :
    ‖endpointPolynomialOf (endpointPowerPolynomial 𝕜 (n + 1))‖ = 1 ∧
    polynomialEndpointSlope 𝕜 (endpointPolynomialOf (endpointPowerPolynomial 𝕜 (n + 1))) =
      -((n + 1 : ℕ) : 𝕜) := by
  constructor
  · change ‖endpointPolynomialRestriction 𝕜 (endpointPowerPolynomial 𝕜 (n + 1))‖ = 1
    apply le_antisymm
    · refine (ContinuousMap.norm_le _ zero_le_one).2 fun t => ?_
      rw [endpointPolynomialRestriction_apply, endpointPowerPolynomial_eval]
      exact norm_one_sub_unitInterval_pow_le 𝕜 _ t
    · have h := (endpointPolynomialRestriction 𝕜 (endpointPowerPolynomial 𝕜 (n + 1))).norm_coe_le_norm
        (0 : unitInterval)
      rw [endpointPolynomialRestriction_apply, endpointPowerPolynomial_eval] at h
      change ‖(1 - ((0 : ℝ) : 𝕜)) ^ (n + 1)‖ ≤ _ at h
      simpa only [RCLike.ofReal_zero, sub_zero, one_pow, norm_one] using h
  · rw [polynomialEndpointSlope_of, endpointPowerPolynomial_derivative_eval, sub_zero, one_pow, mul_one]

theorem polynomialEndpointSlope_unbounded (𝕜 : Type*) [RCLike 𝕜] :
    ¬ ∃ C : ℝ, 0 ≤ C ∧ ∀ p, ‖polynomialEndpointSlope 𝕜 p‖ ≤ C * ‖p‖ := by
  rintro ⟨C, _, hC⟩
  obtain ⟨n, hn⟩ := exists_nat_gt C
  have h := hC (endpointPolynomialOf (endpointPowerPolynomial 𝕜 (n + 1)))
  obtain ⟨hnorm, hslope⟩ := endpointPowerPolynomial_norm_and_slope 𝕜 n
  rw [hnorm, hslope, mul_one, norm_neg, RCLike.norm_natCast, Nat.cast_add, Nat.cast_one] at h
  linarith

theorem polynomialEndpointSlope_not_continuousAt_zero (𝕜 : Type*) [RCLike 𝕜] :
    ¬ ContinuousAt (polynomialEndpointSlope 𝕜) 0 := by
  intro h
  let p (n : ℕ) := endpointPolynomialOf (endpointPowerPolynomial 𝕜 (n + 1))
  let u (n : ℕ) : endpointPolynomialRestrictions 𝕜 :=
    ((1 / ((n : ℝ) + 1) : ℝ) : 𝕜) • p n
  have hnorm (n : ℕ) : ‖u n‖ = 1 / ((n : ℝ) + 1) := by
    have h := (endpointPowerPolynomial_norm_and_slope 𝕜 n).1
    change ‖endpointPolynomialRestriction 𝕜 (endpointPowerPolynomial 𝕜 (n + 1))‖ = 1 at h
    change ‖((1 / ((n : ℝ) + 1) : ℝ) : 𝕜) •
      endpointPolynomialRestriction 𝕜 (endpointPowerPolynomial 𝕜 (n + 1))‖ = _
    rw [norm_smul, h, mul_one, RCLike.norm_ofReal, abs_of_nonneg (by positivity)]
  have hslope (n : ℕ) : polynomialEndpointSlope 𝕜 (u n) = -1 := by
    change polynomialEndpointSlope 𝕜 (((1 / ((n : ℝ) + 1) : ℝ) : 𝕜) • p n) = _
    have hcast : (n : 𝕜) + 1 = (((n : ℝ) + 1 : ℝ) : 𝕜) := by
      rw [RCLike.ofReal_add, RCLike.ofReal_natCast, RCLike.ofReal_one]
    rw [map_smul, smul_eq_mul, (endpointPowerPolynomial_norm_and_slope 𝕜 n).2, mul_neg,
      Nat.cast_add, Nat.cast_one, hcast, ← RCLike.ofReal_mul,
      one_div, inv_mul_cancel₀ (by positivity), RCLike.ofReal_one]
  have hnormt : Tendsto (fun n => ‖u n‖) atTop (𝓝 0) := by
    simpa only [hnorm] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hu : Tendsto u atTop (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.2 hnormt
  have hcomp : Tendsto (fun n => polynomialEndpointSlope 𝕜 (u n)) atTop (𝓝 0) := by
    simpa only [map_zero] using h.tendsto.comp hu
  have hlim : Tendsto (fun _ : ℕ => (-1 : 𝕜)) atTop (𝓝 0) := by
    exact hcomp.congr' (Eventually.of_forall hslope)
  exact (neg_ne_zero.mpr one_ne_zero) (tendsto_nhds_unique tendsto_const_nhds hlim)

/-- The geometric partial sums with coefficients lifted from the real polynomial of example 1.12.

Math Workspace anchor: h-43e2d38716e63e66
-/
noncomputable def endpointGeometricPolynomial (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) : 𝕜[X] :=
  ((2 : ℝ) • geometricPartialPolynomial n).map (algebraMap ℝ 𝕜)

private theorem endpointGeometricPolynomial_eval_scaled (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) (t : ℝ) :
    (endpointGeometricPolynomial 𝕜 n).eval (t : 𝕜) =
      ((2 * (geometricPartialPolynomial n).eval t : ℝ) : 𝕜) := by
  rw [← RCLike.algebraMap_eq_ofReal]
  change (((2 : ℝ) • geometricPartialPolynomial n).map (algebraMap ℝ 𝕜)).eval
      (algebraMap ℝ 𝕜 t) = algebraMap ℝ 𝕜 (2 * (geometricPartialPolynomial n).eval t)
  simp only [Polynomial.eval_map_apply, Polynomial.eval_smul, smul_eq_mul]

theorem endpointGeometricPolynomial_eval (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) (t : ℝ) :
    (endpointGeometricPolynomial 𝕜 n).eval (t : 𝕜) =
      ((∑ k ∈ Finset.range (n + 1), (t / 2) ^ k : ℝ) : 𝕜) := by
  rw [endpointGeometricPolynomial_eval_scaled, geometricPartialPolynomial_eval, Finset.mul_sum]
  apply congrArg (fun r : ℝ => (r : 𝕜))
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [div_pow, pow_succ (2 : ℝ) k]
  field_simp

/-- The geometric sums converge to `1 / (1 - t/2)` on the unit interval.

Math Workspace anchor: h-43e2d38716e63e66
-/
noncomputable def endpointGeometricLimit (𝕜 : Type*) [RCLike 𝕜] : C(unitInterval, 𝕜) :=
  ⟨fun t => ((1 / (1 - (t : ℝ) / 2) : ℝ) : 𝕜),
    RCLike.continuous_ofReal.comp (continuous_const.div
      (continuous_const.sub (continuous_subtype_val.div_const _))
      (fun t => ne_of_gt (by linarith [t.property.2] : 0 < 1 - (t : ℝ) / 2)))⟩

theorem endpointGeometricPolynomial_norm_error_le (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) :
    ‖endpointGeometricLimit 𝕜 - endpointPolynomialRestriction 𝕜
      (endpointGeometricPolynomial 𝕜 n)‖ ≤ (1 / 2 : ℝ) ^ n := by
  refine (ContinuousMap.norm_le _ (by positivity)).2 fun t => ?_
  change ‖((1 / (1 - (t : ℝ) / 2) : ℝ) : 𝕜) -
    (endpointGeometricPolynomial 𝕜 n).eval ((t : ℝ) : 𝕜)‖ ≤ _
  have hscale : 1 / (1 - (t : ℝ) / 2) = 2 * reciprocalLimit t := by
    change 1 / (1 - (t : ℝ) / 2) = 2 * (1 / (2 - (t : ℝ)))
    have h : (2 : ℝ) - (t : ℝ) ≠ 0 := by linarith [t.property.2]
    have h' : 1 - (t : ℝ) / 2 ≠ 0 := by linarith [t.property.2]
    field_simp [h, h']
  rw [hscale, endpointGeometricPolynomial_eval_scaled, ← RCLike.ofReal_sub,
    RCLike.norm_ofReal, ← mul_sub, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  have ht := ((reciprocalLimit - restrictPolynomial (geometricPartialPolynomial n)).norm_coe_le_norm t).trans
    (geometricPartialPolynomial_norm_error_le n)
  change |reciprocalLimit t - (geometricPartialPolynomial n).eval (t : ℝ)| ≤ _ at ht
  calc
    _ ≤ 2 * (1 / 2 : ℝ) ^ (n + 1) := mul_le_mul_of_nonneg_left ht (by norm_num)
    _ = _ := by rw [pow_succ]; ring

theorem endpointGeometricPolynomial_tendsto (𝕜 : Type*) [RCLike 𝕜] :
    Tendsto (fun n => endpointPolynomialRestriction 𝕜 (endpointGeometricPolynomial 𝕜 n)) atTop
      (𝓝 (endpointGeometricLimit 𝕜)) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero (g := fun n => (1 / 2 : ℝ) ^ n)
    (fun _ => dist_nonneg) (fun n => ?_) ?_
  · rw [dist_eq_norm, norm_sub_rev]
    exact endpointGeometricPolynomial_norm_error_le 𝕜 n
  · exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

/-- Multiplication by `1 - X/2` would force a polynomial identity that fails at two.

Math Workspace anchor: h-43e2d38716e63e66
-/
theorem endpointGeometricLimit_not_mem (𝕜 : Type*) [RCLike 𝕜] :
    endpointGeometricLimit 𝕜 ∉ endpointPolynomialRestrictions 𝕜 := by
  rintro ⟨p, hp⟩
  let q : 𝕜[X] := (1 - Polynomial.C (1 / 2) * Polynomial.X) * p - 1
  have hpoly : q = 0 := polynomial_eq_zero_of_unitInterval q fun t => by
    have heval := DFunLike.congr_fun hp t
    change p.eval ((t : ℝ) : 𝕜) = ((1 / (1 - (t : ℝ) / 2) : ℝ) : 𝕜) at heval
    have hs : 1 - (1 / 2 : 𝕜) * ((t : ℝ) : 𝕜) = ((1 - (t : ℝ) / 2 : ℝ) : 𝕜) := by
      push_cast
      ring
    simp only [q, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_one,
      Polynomial.eval_C, Polynomial.eval_X, hs, heval, ← RCLike.ofReal_mul]
    rw [mul_one_div_cancel (by linarith [t.property.2] : 1 - (t : ℝ) / 2 ≠ 0),
      RCLike.ofReal_one, sub_self]
  have htwo := congrArg (Polynomial.eval (2 : 𝕜)) hpoly
  norm_num [q] at htwo

theorem endpointGeometricRestrictions_cauchy (𝕜 : Type*) [RCLike 𝕜] :
    CauchySeq (fun n => endpointPolynomialOf (endpointGeometricPolynomial 𝕜 n)) := by
  refine Metric.cauchySeq_iff.mpr fun ε hε => ?_
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (endpointGeometricPolynomial_tendsto 𝕜) (ε / 2)
    (by positivity)
  refine ⟨N, fun m hm n hn => ?_⟩
  let f (k : ℕ) := endpointPolynomialRestriction 𝕜 (endpointGeometricPolynomial 𝕜 k)
  change dist (f m) (f n) < ε
  have h := dist_triangle (f m) (endpointGeometricLimit 𝕜) (f n)
  rw [dist_comm (endpointGeometricLimit 𝕜)] at h
  linarith [hN m hm, hN n hn]

/-- The textbook Cauchy sequence has no limit in the restriction subspace.

Math Workspace anchor: h-43e2d38716e63e66
-/
theorem endpointGeometricRestrictions_no_limit (𝕜 : Type*) [RCLike 𝕜] :
    ¬ ∃ f : endpointPolynomialRestrictions 𝕜, Tendsto
      (fun n => endpointPolynomialOf (endpointGeometricPolynomial 𝕜 n)) atTop (𝓝 f) := by
  rintro ⟨f, hf⟩
  have h := (continuous_subtype_val.tendsto f).comp hf
  have heq : f.val = endpointGeometricLimit 𝕜 :=
    tendsto_nhds_unique h (endpointGeometricPolynomial_tendsto 𝕜)
  exact endpointGeometricLimit_not_mem 𝕜 (heq ▸ f.property)

theorem endpointPolynomialRestrictions_not_complete (𝕜 : Type*) [RCLike 𝕜] :
    ¬ CompleteSpace (endpointPolynomialRestrictions 𝕜) := by
  intro h
  letI := h
  exact endpointGeometricRestrictions_no_limit 𝕜
    (cauchySeq_tendsto_of_complete (endpointGeometricRestrictions_cauchy 𝕜))

private noncomputable def endpointPolynomialGraphLinear (𝕜 : Type*) [RCLike 𝕜] :
    𝕜[X] →ₗ[𝕜] WithLp 1 (C(unitInterval, 𝕜) × C(unitInterval, 𝕜)) :=
  (WithLp.linearEquiv 1 𝕜 _).symm.toLinearMap.comp
    ((endpointPolynomialRestriction 𝕜).prod ((endpointPolynomialRestriction 𝕜).comp Polynomial.derivative))

/-- The same polynomial restrictions with the sum of the two coordinate supremum norms.

Math Workspace anchor: h-7ea2f5815daf3d23
-/
noncomputable def endpointPolynomialGraph (𝕜 : Type*) [RCLike 𝕜] :
    Submodule 𝕜 (WithLp 1 (C(unitInterval, 𝕜) × C(unitInterval, 𝕜))) :=
  (endpointPolynomialGraphLinear 𝕜).range

noncomputable def endpointPolynomialGraphOf (p : 𝕜[X]) : endpointPolynomialGraph 𝕜 :=
  ⟨endpointPolynomialGraphLinear 𝕜 p, ⟨p, rfl⟩⟩

theorem norm_endpointPolynomialGraph (p : endpointPolynomialGraph 𝕜) :
    ‖p‖ = ‖p.val.fst‖ + ‖p.val.snd‖ :=
  WithLp.prod_norm_eq_of_L1 p.val

/-- The same endpoint slope, now continuous for the graph norm.

Math Workspace anchor: h-7ea2f5815daf3d23
-/
noncomputable def polynomialEndpointSlopeGraph (𝕜 : Type*) [RCLike 𝕜] :
    endpointPolynomialGraph 𝕜 →L[𝕜] 𝕜 :=
  (ContinuousMap.evalCLM 𝕜 (0 : unitInterval)).comp
    ((WithLp.sndL 1 𝕜 _ _).comp (endpointPolynomialGraph 𝕜).subtypeL)

theorem polynomialEndpointSlopeGraph_of (p : 𝕜[X]) :
    polynomialEndpointSlopeGraph 𝕜 (endpointPolynomialGraphOf p) =
      polynomialEndpointSlope 𝕜 (endpointPolynomialOf p) := by
  rw [polynomialEndpointSlope_of]
  change endpointPolynomialRestriction 𝕜 p.derivative (0 : unitInterval) = _
  rw [endpointPolynomialRestriction_apply]
  exact congrArg p.derivative.eval RCLike.ofReal_zero

/-- Use the ordinary operator norm for functionals on the polynomial graph subspace. -/
noncomputable instance instNormedAddCommGroupEndpointPolynomialGraphOperators :
    NormedAddCommGroup (endpointPolynomialGraph 𝕜 →L[𝕜] 𝕜) :=
  @ContinuousLinearMap.toNormedAddCommGroup 𝕜 𝕜 (endpointPolynomialGraph 𝕜) 𝕜
    inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance
    (RingHom.id 𝕜) inferInstance

theorem endpointPowerPolynomial_derivative_norm (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) :
    ‖endpointPolynomialRestriction 𝕜 (endpointPowerPolynomial 𝕜 (n + 1)).derivative‖ = (n : ℝ) + 1 := by
  apply le_antisymm
  · refine (ContinuousMap.norm_le _ (by positivity)).2 fun t => ?_
    rw [endpointPolynomialRestriction_apply, endpointPowerPolynomial_derivative_eval,
      norm_mul, norm_neg, RCLike.norm_natCast, Nat.cast_add, Nat.cast_one]
    exact mul_le_of_le_one_right (by positivity) (norm_one_sub_unitInterval_pow_le 𝕜 n t)
  · have h := ContinuousMap.norm_coe_le_norm
      (endpointPolynomialRestriction 𝕜 (endpointPowerPolynomial 𝕜 (n + 1)).derivative) (0 : unitInterval)
    rw [endpointPolynomialRestriction_apply, endpointPowerPolynomial_derivative_eval] at h
    change ‖-((n + 1 : ℕ) : 𝕜) * (1 - ((0 : ℝ) : 𝕜)) ^ n‖ ≤ _ at h
    rw [RCLike.ofReal_zero, sub_zero, one_pow, mul_one, norm_neg, RCLike.norm_natCast,
      Nat.cast_add, Nat.cast_one] at h
    exact h

theorem endpointPowerPolynomial_graph_norm (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) :
    ‖endpointPolynomialGraphOf (endpointPowerPolynomial 𝕜 (n + 1))‖ = 1 + ((n : ℝ) + 1) := by
  rw [norm_endpointPolynomialGraph]
  change ‖endpointPolynomialOf (endpointPowerPolynomial 𝕜 (n + 1))‖ +
    ‖endpointPolynomialRestriction 𝕜 (endpointPowerPolynomial 𝕜 (n + 1)).derivative‖ = _
  rw [(endpointPowerPolynomial_norm_and_slope 𝕜 n).1, endpointPowerPolynomial_derivative_norm]

/-- The original powers divided by their graph norms.

Math Workspace anchor: h-7ea2f5815daf3d23
-/
noncomputable def normalizedEndpointPower (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) :
    endpointPolynomialGraph 𝕜 :=
  ((1 / ((n : ℝ) + 2) : ℝ) : 𝕜) • endpointPolynomialGraphOf (endpointPowerPolynomial 𝕜 (n + 1))

theorem normalizedEndpointPower_norm_and_slope (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) :
    ‖normalizedEndpointPower 𝕜 n‖ = 1 ∧
      ‖polynomialEndpointSlopeGraph 𝕜 (normalizedEndpointPower 𝕜 n)‖ =
        ((n : ℝ) + 1) / ((n : ℝ) + 2) := by
  have hpos : 0 < (n : ℝ) + 2 := by positivity
  constructor
  · let p := endpointPolynomialGraphOf (endpointPowerPolynomial 𝕜 (n + 1))
    change ‖((1 / ((n : ℝ) + 2) : ℝ) : 𝕜) • p.val‖ = 1
    rw [norm_smul, RCLike.norm_ofReal, abs_of_pos (one_div_pos.mpr hpos)]
    change (1 / ((n : ℝ) + 2)) * ‖p‖ = 1
    rw [endpointPowerPolynomial_graph_norm]
    field_simp
    ring
  · rw [normalizedEndpointPower, map_smul, norm_smul, RCLike.norm_ofReal,
      abs_of_pos (one_div_pos.mpr hpos), polynomialEndpointSlopeGraph_of,
      (endpointPowerPolynomial_norm_and_slope 𝕜 n).2, norm_neg, RCLike.norm_natCast,
      Nat.cast_add, Nat.cast_one, one_div, div_eq_mul_inv, mul_comm]

theorem normalizedEndpointPower_slope_tendsto_one (𝕜 : Type*) [RCLike 𝕜] :
    Tendsto (fun n => ‖polynomialEndpointSlopeGraph 𝕜 (normalizedEndpointPower 𝕜 n)‖) atTop (𝓝 1) := by
  have hzero : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 2)) atTop (𝓝 0) := by
    have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
    change Tendsto (fun n : ℕ => 1 / (((n + 1 : ℕ) : ℝ) + 1)) atTop (𝓝 0) at h
    simpa only [Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two] using h
  have hratio (n : ℕ) : ((n : ℝ) + 1) / ((n : ℝ) + 2) = 1 - 1 / ((n : ℝ) + 2) := by
    field_simp
    ring
  simpa only [fun n => (normalizedEndpointPower_norm_and_slope 𝕜 n).2, hratio, sub_zero] using
    (tendsto_const_nhds (x := (1 : ℝ))).sub hzero

/-- The exact dual norm of the slope functional for the graph norm.

Math Workspace anchor: h-7ea2f5815daf3d23
-/
theorem norm_polynomialEndpointSlopeGraph (𝕜 : Type*) [RCLike 𝕜] :
    ‖polynomialEndpointSlopeGraph 𝕜‖ = 1 := by
  apply le_antisymm
  · have hbound (p : endpointPolynomialGraph 𝕜) : ‖polynomialEndpointSlopeGraph 𝕜 p‖ ≤ 1 * ‖p‖ := by
      rw [one_mul, norm_endpointPolynomialGraph]
      exact (p.val.snd.norm_coe_le_norm 0).trans (le_add_of_nonneg_left (norm_nonneg _))
    exact @ContinuousLinearMap.opNorm_le_bound 𝕜 𝕜 (endpointPolynomialGraph 𝕜) 𝕜
      inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance
      (RingHom.id 𝕜) (polynomialEndpointSlopeGraph 𝕜) 1 zero_le_one hbound
  · refine le_of_tendsto (normalizedEndpointPower_slope_tendsto_one 𝕜) (Eventually.of_forall fun n => ?_)
    have h := @ContinuousLinearMap.le_opNorm 𝕜 𝕜 (endpointPolynomialGraph 𝕜) 𝕜
      inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance
      (RingHom.id 𝕜) inferInstance (polynomialEndpointSlopeGraph 𝕜) (normalizedEndpointPower 𝕜 n)
    simpa only [(normalizedEndpointPower_norm_and_slope 𝕜 n).1, mul_one] using h

/-- There is no uniform bound of the graph norm by the supremum norm of the function. -/
theorem endpointPolynomialGraph_no_sup_comparison (𝕜 : Type*) [RCLike 𝕜] :
    ¬ ∃ M : ℝ, ∀ p : endpointPolynomialGraph 𝕜, ‖p‖ ≤ M * ‖p.val.fst‖ := by
  rintro ⟨M, hM⟩
  obtain ⟨n, hn⟩ := exists_nat_gt M
  have h := hM (endpointPolynomialGraphOf (endpointPowerPolynomial 𝕜 (n + 1)))
  change ‖endpointPolynomialGraphOf (endpointPowerPolynomial 𝕜 (n + 1))‖ ≤
    M * ‖endpointPolynomialOf (endpointPowerPolynomial 𝕜 (n + 1))‖ at h
  rw [endpointPowerPolynomial_graph_norm, (endpointPowerPolynomial_norm_and_slope 𝕜 n).1, mul_one] at h
  linarith

end MathLibrary.FunctionalAnalysis
