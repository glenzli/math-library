import MathLibrary.FunctionalAnalysis.PointwiseDualLimits
import MathLibrary.FunctionalAnalysis.Volterra

/-!
# Interval averages and endpoint evaluation

Lean index `j` corresponds to the positive integer `j + 1` in the text.
The averages use the existing primitive and the endpoint extension.
-/

open Filter MeasureTheory Set
open scoped Topology

namespace MathLibrary.FunctionalAnalysis

local notation "IntervalFunction" => C(unitInterval, ℝ)
local notation "endpointEval" =>
  (ContinuousMap.evalCLM ℝ (0 : unitInterval) : IntervalFunction →L[ℝ] ℝ)

/-- Average a continuous function over the interval from zero to `b`. -/
noncomputable def intervalPrefixAverage (b : unitInterval) : IntervalFunction →L[ℝ] ℝ :=
  (b : ℝ)⁻¹ • ((ContinuousMap.evalCLM ℝ b).comp (volterra ℝ))

theorem intervalPrefixAverage_apply (b : unitInterval) (f : IntervalFunction) :
    intervalPrefixAverage b f = (∫ t in (0 : ℝ)..(b : ℝ), extendUnitInterval f t) / (b : ℝ) := by
  change (b : ℝ)⁻¹ * volterra ℝ f b = _
  rw [volterra_apply, div_eq_inv_mul]
  rfl

theorem intervalPrefixAverage_apply_darboux (b : unitInterval) (f : IntervalFunction) :
    intervalPrefixAverage b f =
      Analysis.Darboux.orientedIntegral (extendUnitInterval f) 0 (b : ℝ) / (b : ℝ) := by
  rw [intervalPrefixAverage_apply, Analysis.Darboux.orientedIntegral_eq_intervalIntegral_of_continuousOn
    (continuous_extendUnitInterval f).continuousOn]

private theorem norm_intervalIntegral_div_le_of_bound {b M : ℝ} (hb : 0 < b) (g : ℝ → ℝ)
    (hg : ∀ t ∈ Icc 0 b, ‖g t‖ ≤ M) :
    ‖(∫ t in (0 : ℝ)..b, g t) / b‖ ≤ M := by
  rw [norm_div, Real.norm_eq_abs b, abs_of_pos hb, div_le_iff₀ hb]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (f := g) (C := M)
    (a := 0) (b := b) fun t ht => by
      rw [uIoc_of_le hb.le] at ht
      exact hg t (Ioc_subset_Icc_self ht)
  simpa only [sub_zero, abs_of_pos hb] using h

theorem intervalPrefixAverage_apply_norm_le {b : unitInterval} (hb : 0 < (b : ℝ))
    (f : IntervalFunction) : ‖intervalPrefixAverage b f‖ ≤ ‖f‖ := by
  rw [intervalPrefixAverage_apply]
  apply norm_intervalIntegral_div_le_of_bound hb
  intro t _
  exact f.norm_coe_le_norm (projIcc 0 1 zero_le_one t)

theorem intervalPrefixAverage_const_one {b : unitInterval} (hb : 0 < (b : ℝ)) :
    intervalPrefixAverage b (1 : IntervalFunction) = 1 := by
  rw [intervalPrefixAverage_apply]
  simp [extendUnitInterval, intervalIntegral.integral_const, smul_eq_mul, hb.ne']

theorem intervalPrefixAverage_norm {b : unitInterval} (hb : 0 < (b : ℝ)) :
    ‖intervalPrefixAverage b‖ = 1 := by
  apply le_antisymm
  · exact (intervalPrefixAverage b).opNorm_le_bound zero_le_one fun f => by
      simpa only [one_mul] using intervalPrefixAverage_apply_norm_le hb f
  · have h := (intervalPrefixAverage b).le_opNorm (1 : IntervalFunction)
    rw [intervalPrefixAverage_const_one hb, norm_one, norm_one, mul_one] at h
    exact h

theorem intervalPrefixAverage_sub_eval_apply {b : unitInterval} (hb : 0 < (b : ℝ))
    (f : IntervalFunction) :
    (intervalPrefixAverage b - endpointEval) f =
      (∫ t in (0 : ℝ)..(b : ℝ), extendUnitInterval f t - f 0) / (b : ℝ) := by
  change intervalPrefixAverage b f - f 0 = _
  rw [intervalPrefixAverage_apply, intervalIntegral.integral_sub
    ((continuous_extendUnitInterval f).intervalIntegrable 0 b) (continuous_const.intervalIntegrable 0 b),
    intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  field_simp [hb.ne']

private theorem intervalPrefixAverage_sub_eval_norm_le_of_bound {b : unitInterval} (hb : 0 < (b : ℝ))
    (f : IntervalFunction) {M : ℝ} (hM : ∀ t ∈ Icc 0 (b : ℝ), ‖extendUnitInterval f t - f 0‖ ≤ M) :
    ‖(intervalPrefixAverage b - endpointEval) f‖ ≤ M := by
  rw [intervalPrefixAverage_sub_eval_apply hb]
  exact norm_intervalIntegral_div_le_of_bound hb _ hM

theorem intervalPrefixAverage_sub_eval_norm_le_sup {b : unitInterval} (hb : 0 < (b : ℝ))
    (f : IntervalFunction) :
    ‖(intervalPrefixAverage b - endpointEval) f‖ ≤
      sSup ((fun t : ℝ => ‖extendUnitInterval f t - f 0‖) '' Icc 0 (b : ℝ)) := by
  apply intervalPrefixAverage_sub_eval_norm_le_of_bound hb
  intro t ht
  exact le_csSup
    (isCompact_Icc.bddAbove_image ((continuous_extendUnitInterval f).sub continuous_const).norm.continuousOn)
    (mem_image_of_mem _ ht)

/-- The average used in the exercise at the positive reciprocal steps. -/
noncomputable def reciprocalIntervalAverage (j : ℕ) : IntervalFunction →L[ℝ] ℝ :=
  intervalPrefixAverage (unitIntervalReciprocalPoint j)

theorem reciprocalIntervalAverage_apply (j : ℕ) (f : IntervalFunction) :
    reciprocalIntervalAverage j f =
      ((j : ℝ) + 1) * (∫ t in (0 : ℝ)..(1 / ((j : ℝ) + 1)), extendUnitInterval f t) := by
  rw [reciprocalIntervalAverage, intervalPrefixAverage_apply]
  change (∫ t in (0 : ℝ)..(1 / ((j : ℝ) + 1)), extendUnitInterval f t) / (1 / ((j : ℝ) + 1)) = _
  rw [one_div, div_inv_eq_mul, mul_comm]

/-- The averages converge pointwise to evaluation at zero.

Math Workspace anchor: h-f82b5552f8a9a35c
-/
theorem reciprocalIntervalAverage_tendsto (f : IntervalFunction) :
    Tendsto (fun j => reciprocalIntervalAverage j f) atTop (𝓝 (f 0)) := by
  refine Metric.tendsto_atTop.mpr fun ε hε => ?_
  obtain ⟨δ, hδ, hcont⟩ := Metric.continuousAt_iff.mp
    ((continuous_extendUnitInterval f).continuousAt (x := (0 : ℝ))) (ε / 2) (half_pos hε)
  have hsteps : Tendsto (fun j => (unitIntervalReciprocalPoint j : ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hsteps δ hδ
  refine ⟨N, fun j hj => ?_⟩
  have hb : 0 < (unitIntervalReciprocalPoint j : ℝ) := unitIntervalReciprocalPoint_pos j
  have hlt : (unitIntervalReciprocalPoint j : ℝ) < δ := by
    simpa only [Real.dist_eq, sub_zero, abs_of_pos hb] using hN j hj
  rw [dist_eq_norm]
  change ‖(intervalPrefixAverage (unitIntervalReciprocalPoint j) - endpointEval) f‖ < ε
  refine (intervalPrefixAverage_sub_eval_norm_le_of_bound hb f ?_).trans_lt (half_lt_self hε)
  intro t ht
  have hsmall : dist t 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
    exact ht.2.trans_lt hlt
  have h := hcont hsmall
  rw [show extendUnitInterval f 0 = f 0 from extendUnitInterval_apply_coe f 0, dist_eq_norm] at h
  exact h.le

/-- The textbook ramp, rising from minus one at zero to one at `a`. -/
noncomputable def intervalAverageRamp (a : unitInterval) (ha : 0 < (a : ℝ)) : IntervalFunction :=
  -unitIntervalEvaluationRamp ℝ 0 a ha

theorem intervalAverageRamp_left {a : unitInterval} (ha : 0 < (a : ℝ))
    (u : unitInterval) (hu : (u : ℝ) ≤ (a : ℝ)) :
    intervalAverageRamp a ha u = 2 * (u : ℝ) / (a : ℝ) - 1 := by
  change -unitIntervalEvaluationRamp ℝ 0 a ha u = _
  rw [(unitIntervalEvaluationRamp_values ℝ 0 a ha u).2.1 u.property.1 hu]
  change -(1 - 2 * (((u : ℝ) - 0) / ((a : ℝ) - 0))) = _
  simp only [sub_zero]
  ring

theorem intervalAverageRamp_right {a : unitInterval} (ha : 0 < (a : ℝ))
    (u : unitInterval) (hu : (a : ℝ) ≤ (u : ℝ)) : intervalAverageRamp a ha u = 1 := by
  change -unitIntervalEvaluationRamp ℝ 0 a ha u = 1
  rw [(unitIntervalEvaluationRamp_values ℝ 0 a ha u).2.2 hu, neg_neg]

theorem intervalAverageRamp_apply {a : unitInterval} (ha : 0 < (a : ℝ)) (u : unitInterval) :
    intervalAverageRamp a ha u = min (2 * (u : ℝ) / (a : ℝ) - 1) 1 := by
  by_cases h : (u : ℝ) ≤ (a : ℝ)
  · rw [intervalAverageRamp_left ha u h, min_eq_left]
    have hquot : 2 * (u : ℝ) / (a : ℝ) ≤ 2 := (div_le_iff₀ ha).mpr (by linarith)
    linarith
  · rw [intervalAverageRamp_right ha u (le_of_not_ge h), min_eq_right]
    have hquot : 2 ≤ 2 * (u : ℝ) / (a : ℝ) := (le_div_iff₀ ha).mpr (by linarith [le_of_not_ge h])
    linarith

theorem intervalAverageRamp_zero {a : unitInterval} (ha : 0 < (a : ℝ)) :
    intervalAverageRamp a ha 0 = -1 := by
  rw [intervalAverageRamp_left ha 0 ha.le]
  change 2 * 0 / (a : ℝ) - 1 = -1
  simp

theorem intervalAverageRamp_norm {a : unitInterval} (ha : 0 < (a : ℝ)) :
    ‖intervalAverageRamp a ha‖ = 1 := by
  rw [intervalAverageRamp, norm_neg, norm_unitIntervalEvaluationRamp]

theorem intervalAverageRamp_integral {a b : unitInterval} (ha : 0 < (a : ℝ))
    (hab : (a : ℝ) ≤ (b : ℝ)) :
    (∫ t in (0 : ℝ)..(b : ℝ), extendUnitInterval (intervalAverageRamp a ha) t) = (b : ℝ) - (a : ℝ) := by
  let f := intervalAverageRamp a ha
  have hc := continuous_extendUnitInterval f
  have hleft : (∫ t in (0 : ℝ)..(a : ℝ), extendUnitInterval f t) = 0 := by
    calc
      _ = ∫ t in (0 : ℝ)..(a : ℝ), 2 * t / (a : ℝ) - 1 := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [uIcc_of_le ha.le] at ht
        let u : unitInterval := ⟨t, ht.1, ht.2.trans a.property.2⟩
        change extendUnitInterval f (u : ℝ) = _
        rw [extendUnitInterval_apply_coe]
        exact intervalAverageRamp_left ha u ht.2
      _ = 0 := by
        have haff : Continuous (fun t : ℝ => 2 * t / (a : ℝ)) :=
          (continuous_const.mul continuous_id).div_const _
        rw [intervalIntegral.integral_sub (haff.intervalIntegrable 0 a) (continuous_const.intervalIntegrable 0 a),
          intervalIntegral.integral_div, intervalIntegral.integral_const_mul, integral_id,
          intervalIntegral.integral_const, smul_eq_mul]
        field_simp [ha.ne']
        ring
  have hright : (∫ t in (a : ℝ)..(b : ℝ), extendUnitInterval f t) = (b : ℝ) - (a : ℝ) := by
    calc
      _ = ∫ _ in (a : ℝ)..(b : ℝ), (1 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [uIcc_of_le hab] at ht
        let u : unitInterval := ⟨t, ha.le.trans ht.1, ht.2.trans b.property.2⟩
        change extendUnitInterval f (u : ℝ) = 1
        rw [extendUnitInterval_apply_coe]
        exact intervalAverageRamp_right ha u ht.1
      _ = _ := by rw [intervalIntegral.integral_const, smul_eq_mul, mul_one]
  change (∫ t in (0 : ℝ)..(b : ℝ), extendUnitInterval f t) = _
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 a)
    (hc.intervalIntegrable a b), hleft, hright, zero_add]

theorem intervalPrefixAverage_sub_eval_ramp {a b : unitInterval} (ha : 0 < (a : ℝ))
    (hab : (a : ℝ) ≤ (b : ℝ)) :
    (intervalPrefixAverage b - endpointEval) (intervalAverageRamp a ha) = 2 - (a : ℝ) / (b : ℝ) := by
  change intervalPrefixAverage b (intervalAverageRamp a ha) - intervalAverageRamp a ha 0 = _
  rw [intervalPrefixAverage_apply, intervalAverageRamp_integral ha hab, intervalAverageRamp_zero ha,
    sub_div, div_self (ha.trans_le hab).ne']
  ring

theorem intervalPrefixAverage_sub_eval_norm {b : unitInterval} (hb : 0 < (b : ℝ)) :
    ‖intervalPrefixAverage b - endpointEval‖ = 2 := by
  apply le_antisymm
  · calc
      ‖intervalPrefixAverage b - endpointEval‖ ≤ ‖intervalPrefixAverage b‖ + ‖endpointEval‖ :=
        norm_sub_le (intervalPrefixAverage b) endpointEval
      _ = 2 := by
        rw [intervalPrefixAverage_norm hb, norm_unitIntervalEval ℝ 0]
        norm_num
  · by_contra! h
    let D := intervalPrefixAverage b - endpointEval
    change ‖D‖ < 2 at h
    let r : ℝ := (b : ℝ) * (2 - ‖D‖) / 2
    have hr : 0 < r := by
      dsimp [r]
      exact div_pos (mul_pos hb (sub_pos.mpr h)) (by norm_num)
    have hrb : r ≤ (b : ℝ) := by
      dsimp [r]
      nlinarith only [mul_nonneg hb.le (norm_nonneg D)]
    let a : unitInterval := ⟨r, hr.le, hrb.trans b.property.2⟩
    have hab : (a : ℝ) ≤ (b : ℝ) := hrb
    have hratio : (a : ℝ) / (b : ℝ) = (2 - ‖D‖) / 2 := by
      dsimp [a, r]
      field_simp [hb.ne']
    have hbound := D.le_opNorm (intervalAverageRamp a hr)
    rw [intervalAverageRamp_norm hr, mul_one, Real.norm_eq_abs] at hbound
    have heval : D (intervalAverageRamp a hr) = 2 - (a : ℝ) / (b : ℝ) :=
      intervalPrefixAverage_sub_eval_ramp hr hab
    rw [heval, hratio] at hbound
    linarith [le_abs_self (2 - (2 - ‖D‖) / 2)]

private theorem not_intervalPrefixAverage_neg_one_at_endpoint_one {b : unitInterval} (hb : 0 < (b : ℝ))
    (f : IntervalFunction) (hf : ‖f‖ ≤ 1) (hzero : f 0 = 1)
    (haverage : intervalPrefixAverage b f = -1) : False := by
  rw [intervalPrefixAverage_apply, div_eq_iff hb.ne', neg_one_mul] at haverage
  have hint : (∫ t in (0 : ℝ)..(b : ℝ), extendUnitInterval f t + 1) = 0 := by
    rw [intervalIntegral.integral_add ((continuous_extendUnitInterval f).intervalIntegrable 0 b)
      (continuous_const.intervalIntegrable 0 b), haverage, intervalIntegral.integral_const,
      sub_zero, smul_eq_mul, mul_one, neg_add_cancel]
  have hnonneg (t : ℝ) (_ : t ∈ Icc 0 (b : ℝ)) : 0 ≤ extendUnitInterval f t + 1 := by
    have h := (f.norm_coe_le_norm (projIcc 0 1 zero_le_one t)).trans hf
    change ‖extendUnitInterval f t‖ ≤ 1 at h
    rw [Real.norm_eq_abs] at h
    linarith [(abs_le.mp h).1]
  have hz := eqOn_zero_of_nonneg_intervalIntegral_eq_zero hb
    ((continuous_extendUnitInterval f).add continuous_const).continuousOn hnonneg hint
    (show (0 : ℝ) ∈ Icc 0 (b : ℝ) from ⟨le_rfl, hb.le⟩)
  change extendUnitInterval f 0 + 1 = 0 at hz
  rw [show extendUnitInterval f 0 = f 0 from extendUnitInterval_apply_coe f 0, hzero] at hz
  norm_num at hz

/-- The distance two between the readouts is not attained on the closed unit ball.

Math Workspace anchor: h-8a7c5b0c37f49706
-/
theorem intervalPrefixAverage_sub_eval_lt_two {b : unitInterval} (hb : 0 < (b : ℝ))
    (f : IntervalFunction) (hf : ‖f‖ ≤ 1) : ‖(intervalPrefixAverage b - endpointEval) f‖ < 2 := by
  have havg := (intervalPrefixAverage_apply_norm_le hb f).trans hf
  have hzero := (f.norm_coe_le_norm 0).trans hf
  rw [Real.norm_eq_abs] at havg hzero
  change ‖intervalPrefixAverage b f - f 0‖ < 2
  rw [Real.norm_eq_abs]
  by_contra! h
  rcases le_total 0 (intervalPrefixAverage b f - f 0) with hpos | hneg
  · rw [abs_of_nonneg hpos] at h
    apply not_intervalPrefixAverage_neg_one_at_endpoint_one hb (-f) (by simpa only [norm_neg] using hf)
    · change -(f 0) = 1
      linarith [(abs_le.mp havg).2, (abs_le.mp hzero).1]
    · rw [map_neg]
      linarith [(abs_le.mp havg).2, (abs_le.mp hzero).1]
  · rw [abs_of_nonpos hneg] at h
    exact not_intervalPrefixAverage_neg_one_at_endpoint_one hb f hf
      (by linarith [(abs_le.mp havg).1, (abs_le.mp hzero).2])
      (by linarith [(abs_le.mp havg).1, (abs_le.mp hzero).2])

theorem reciprocalIntervalAverage_norms_and_nonattainment (j : ℕ) :
    ‖endpointEval‖ = 1 ∧ ‖reciprocalIntervalAverage j‖ = 1 ∧
      ‖reciprocalIntervalAverage j - endpointEval‖ = 2 ∧
      ∀ f : IntervalFunction, ‖f‖ ≤ 1 → ‖(reciprocalIntervalAverage j - endpointEval) f‖ < 2 := by
  have hb := unitIntervalReciprocalPoint_pos j
  exact ⟨norm_unitIntervalEval ℝ 0, intervalPrefixAverage_norm hb, intervalPrefixAverage_sub_eval_norm hb,
    intervalPrefixAverage_sub_eval_lt_two hb⟩

end MathLibrary.FunctionalAnalysis
