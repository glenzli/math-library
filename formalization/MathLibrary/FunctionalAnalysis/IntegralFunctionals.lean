import MathLibrary.FunctionalAnalysis.IntegralNorm
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.RCLike.Basic

/-!
# Evaluation and weighted integration on the unit interval

Example 2.7 attains the norm of evaluation on a constant function. Exercise 2.4
uses a weighted integral whose norm is approached by continuous ramps.
-/

open Filter MeasureTheory Set
open scoped Topology

namespace MathLibrary.FunctionalAnalysis

/-- Point evaluation has norm one, attained at the constant function one.

Math Workspace anchor: h-ad48887a20938351
-/
theorem norm_unitIntervalEval (𝕜 : Type*) [RCLike 𝕜] (a : unitInterval) :
    ‖(ContinuousMap.evalCLM 𝕜 a : C(unitInterval, 𝕜) →L[𝕜] 𝕜)‖ = 1 := by
  let E : C(unitInterval, 𝕜) →L[𝕜] 𝕜 := ContinuousMap.evalCLM 𝕜 a
  change ‖E‖ = 1
  apply le_antisymm
  · exact E.opNorm_le_bound zero_le_one fun f => by
      simpa only [one_mul] using f.norm_coe_le_norm a
  · have h := E.le_opNorm (1 : C(unitInterval, 𝕜))
    change ‖(1 : 𝕜)‖ ≤ ‖E‖ * ‖(1 : C(unitInterval, 𝕜))‖ at h
    simpa only [norm_one, mul_one] using h

/-- The weight appearing in exercise 2.4. -/
def unitIntervalWeight (t : ℝ) : ℝ := 2 * t - 1

private theorem continuous_unitIntervalWeight : Continuous unitIntervalWeight :=
  (continuous_const.mul continuous_id).sub continuous_const

private theorem integral_unitIntervalWeight (a b : ℝ) :
    (∫ t in a..b, unitIntervalWeight t) = b ^ 2 - a ^ 2 - (b - a) := by
  have hmul : Continuous (fun t : ℝ => 2 * t) := continuous_const.mul continuous_id
  have hconst : Continuous (fun _ : ℝ => (1 : ℝ)) := continuous_const
  change (∫ t in a..b, 2 * t - 1) = _
  rw [intervalIntegral.integral_sub (hmul.intervalIntegrable a b) (hconst.intervalIntegrable a b),
    intervalIntegral.integral_const_mul,
    integral_id, intervalIntegral.integral_const, smul_eq_mul, mul_one]
  ring

/-- The absolute weight has integral one half.

Math Workspace anchor: h-89e4155bd0083282
-/
theorem integral_abs_unitIntervalWeight :
    (∫ t in (0 : ℝ)..1, |unitIntervalWeight t|) = 1 / 2 := by
  have hw := continuous_unitIntervalWeight.abs
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hw.intervalIntegrable 0 (1 / 2 : ℝ)) (hw.intervalIntegrable (1 / 2 : ℝ) 1)]
  have hleft : (∫ t in (0 : ℝ)..(1 / 2), |unitIntervalWeight t|) =
      ∫ t in (0 : ℝ)..(1 / 2), -unitIntervalWeight t := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at ht
    have h : t ≤ (1 / 2 : ℝ) := ht.2
    exact abs_of_nonpos (by unfold unitIntervalWeight; linarith)
  have hright : (∫ t in (1 / 2 : ℝ)..1, |unitIntervalWeight t|) =
      ∫ t in (1 / 2 : ℝ)..1, unitIntervalWeight t := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1)] at ht
    have h : (1 / 2 : ℝ) ≤ t := ht.1
    exact abs_of_nonneg (by unfold unitIntervalWeight; linarith)
  rw [hleft, hright, intervalIntegral.integral_neg, integral_unitIntervalWeight,
    integral_unitIntervalWeight]
  norm_num

private theorem continuous_weightedIntegrand (f : C(unitInterval, ℝ)) :
    Continuous (fun t => unitIntervalWeight t * extendUnitInterval f t) :=
  continuous_unitIntervalWeight.mul (continuous_extendUnitInterval f)

private theorem norm_weightedIntegral_le (f : C(unitInterval, ℝ)) :
    ‖∫ t in (0 : ℝ)..1, unitIntervalWeight t * extendUnitInterval f t‖ ≤ (1 / 2) * ‖f‖ := by
  calc
    _ ≤ ∫ t in (0 : ℝ)..1, ‖unitIntervalWeight t * extendUnitInterval f t‖ :=
      intervalIntegral.norm_integral_le_integral_norm zero_le_one
    _ ≤ ∫ t in (0 : ℝ)..1, |unitIntervalWeight t| * ‖f‖ := by
      refine intervalIntegral.integral_mono_on zero_le_one
        ((continuous_weightedIntegrand f).norm.intervalIntegrable _ _)
        ((continuous_unitIntervalWeight.abs.mul_const ‖f‖).intervalIntegrable _ _) fun t _ => ?_
      simp only [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm (projIcc 0 1 zero_le_one t)) (abs_nonneg _)
    _ = _ := by rw [intervalIntegral.integral_mul_const, integral_abs_unitIntervalWeight]

/-- The bounded linear functional obtained by integrating against `2t - 1`.

Math Workspace anchor: h-89e4155bd0083282
-/
noncomputable def unitIntervalWeightedIntegral : C(unitInterval, ℝ) →L[ℝ] ℝ := by
  let L : C(unitInterval, ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun f => ∫ t in (0 : ℝ)..1, unitIntervalWeight t * extendUnitInterval f t
      map_add' := fun f g => by
        change (∫ t in (0 : ℝ)..1, unitIntervalWeight t *
          (extendUnitInterval f t + extendUnitInterval g t)) = _
        simp only [mul_add]
        exact intervalIntegral.integral_add ((continuous_weightedIntegrand f).intervalIntegrable _ _)
          ((continuous_weightedIntegrand g).intervalIntegrable _ _)
      map_smul' := fun c f => by
        change (∫ t in (0 : ℝ)..1, unitIntervalWeight t * (c * extendUnitInterval f t)) =
          c * (∫ t in (0 : ℝ)..1, unitIntervalWeight t * extendUnitInterval f t)
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun _ _ => by ring }
  exact L.mkContinuous (1 / 2) norm_weightedIntegral_le

theorem unitIntervalWeightedIntegral_apply (f : C(unitInterval, ℝ)) :
    unitIntervalWeightedIntegral f = ∫ t in (0 : ℝ)..1, unitIntervalWeight t * extendUnitInterval f t :=
  rfl

theorem unitIntervalWeightedIntegral_eq_darboux (f : C(unitInterval, ℝ)) :
    unitIntervalWeightedIntegral f =
      Analysis.Darboux.orientedIntegral (fun t => unitIntervalWeight t * extendUnitInterval f t) 0 1 :=
  (Analysis.Darboux.orientedIntegral_eq_intervalIntegral_of_continuousOn
    (continuous_weightedIntegrand f).continuousOn).symm

/-- The continuous three-piece ramp from the textbook solution.

Math Workspace anchor: h-89e4155bd0083282
-/
noncomputable def weightedIntegralRamp (δ : ℝ) : C(unitInterval, ℝ) :=
  ⟨fun t => max (-1) (min 1 (((t : ℝ) - 1 / 2) / δ)),
    continuous_const.max (continuous_const.min ((continuous_subtype_val.sub continuous_const).div_const _))⟩

theorem weightedIntegralRamp_left {δ : ℝ} (hδ : 0 < δ) {t : unitInterval}
    (ht : (t : ℝ) ≤ 1 / 2 - δ) : weightedIntegralRamp δ t = -1 := by
  have h : ((t : ℝ) - 1 / 2) / δ ≤ -1 := (div_le_iff₀ hδ).2 (by linarith)
  exact max_eq_left ((min_le_right _ _).trans h)

theorem weightedIntegralRamp_middle {δ : ℝ} (hδ : 0 < δ) {t : unitInterval}
    (hl : 1 / 2 - δ ≤ (t : ℝ)) (hr : (t : ℝ) ≤ 1 / 2 + δ) :
    weightedIntegralRamp δ t = ((t : ℝ) - 1 / 2) / δ := by
  have h₁ : -1 ≤ ((t : ℝ) - 1 / 2) / δ := (le_div_iff₀ hδ).2 (by linarith)
  have h₂ : ((t : ℝ) - 1 / 2) / δ ≤ 1 := (div_le_iff₀ hδ).2 (by linarith)
  change max (-1) (min 1 (((t : ℝ) - 1 / 2) / δ)) = _
  rw [min_eq_right h₂, max_eq_right h₁]

theorem weightedIntegralRamp_right {δ : ℝ} (hδ : 0 < δ) {t : unitInterval}
    (ht : 1 / 2 + δ ≤ (t : ℝ)) : weightedIntegralRamp δ t = 1 := by
  have h : 1 ≤ ((t : ℝ) - 1 / 2) / δ := (le_div_iff₀ hδ).2 (by linarith)
  change max (-1) (min 1 (((t : ℝ) - 1 / 2) / δ)) = _
  rw [min_eq_left h, max_eq_right (by norm_num)]

theorem norm_weightedIntegralRamp {δ : ℝ} (hδ : 0 < δ) (hhalf : δ < 1 / 2) :
    ‖weightedIntegralRamp δ‖ = 1 := by
  apply le_antisymm
  · refine (ContinuousMap.norm_le _ zero_le_one).2 fun t => ?_
    rw [Real.norm_eq_abs]
    exact abs_le.2 ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  · have h := (weightedIntegralRamp δ).norm_coe_le_norm (1 : unitInterval)
    have ht : (1 / 2 : ℝ) + δ ≤ ((1 : unitInterval) : ℝ) := by
      change (1 / 2 : ℝ) + δ ≤ 1
      linarith
    simpa only [weightedIntegralRamp_right hδ ht, norm_one] using h

private noncomputable def weightedIntegralGap (f : C(unitInterval, ℝ)) (t : ℝ) : ℝ :=
  |unitIntervalWeight t| - unitIntervalWeight t * extendUnitInterval f t

private theorem continuous_weightedIntegralGap (f : C(unitInterval, ℝ)) :
    Continuous (weightedIntegralGap f) :=
  continuous_unitIntervalWeight.abs.sub (continuous_weightedIntegrand f)

private theorem weightedIntegralGap_nonneg {f : C(unitInterval, ℝ)} (hf : ‖f‖ ≤ 1) (t : ℝ) :
    0 ≤ weightedIntegralGap f t := by
  apply sub_nonneg.mpr
  calc
    _ ≤ |unitIntervalWeight t * extendUnitInterval f t| := le_abs_self _
    _ = |unitIntervalWeight t| * |extendUnitInterval f t| := abs_mul _ _
    _ ≤ _ := mul_le_of_le_one_right (abs_nonneg _)
      ((f.norm_coe_le_norm (projIcc 0 1 zero_le_one t)).trans hf)

private theorem integral_weightedIntegralGap (f : C(unitInterval, ℝ)) :
    (∫ t in (0 : ℝ)..1, weightedIntegralGap f t) = 1 / 2 - unitIntervalWeightedIntegral f := by
  unfold weightedIntegralGap
  rw [intervalIntegral.integral_sub (continuous_unitIntervalWeight.abs.intervalIntegrable _ _)
    ((continuous_weightedIntegrand f).intervalIntegrable _ _), integral_abs_unitIntervalWeight,
    unitIntervalWeightedIntegral_apply]

/-- The ramp agrees with the sign of the weight outside its middle interval, which bounds the gap.

Math Workspace anchor: h-89e4155bd0083282
-/
theorem weightedIntegralRamp_error {δ : ℝ} (hδ : 0 < δ) (hhalf : δ < 1 / 2) :
    0 ≤ 1 / 2 - unitIntervalWeightedIntegral (weightedIntegralRamp δ) ∧
      1 / 2 - unitIntervalWeightedIntegral (weightedIntegralRamp δ) ≤ 4 * δ ^ 2 := by
  let f := weightedIntegralRamp δ
  let a := (1 / 2 : ℝ) - δ
  let b := (1 / 2 : ℝ) + δ
  have h0a : 0 ≤ a := by dsimp [a]; linarith
  have hab : a ≤ b := by dsimp [a, b]; linarith
  have hb1 : b ≤ 1 := by dsimp [b]; linarith
  have hc := continuous_weightedIntegralGap f
  rw [← integral_weightedIntegralGap]
  refine ⟨intervalIntegral.integral_nonneg zero_le_one fun _ _ =>
    weightedIntegralGap_nonneg (norm_weightedIntegralRamp hδ hhalf).le _, ?_⟩
  have hleft : (∫ t in (0 : ℝ)..a, weightedIntegralGap f t) = 0 := by
    calc
      _ = ∫ _ in (0 : ℝ)..a, (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [uIcc_of_le h0a] at ht
        have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1, ht.2.trans (hab.trans hb1)⟩
        have htleft : t ≤ (1 / 2 : ℝ) - δ := ht.2
        have hw : unitIntervalWeight t ≤ 0 := by unfold unitIntervalWeight; linarith
        change |unitIntervalWeight t| - unitIntervalWeight t * extendUnitInterval f t = 0
        rw [extendUnitInterval, projIcc_of_mem zero_le_one ht',
          show f ⟨t, ht'⟩ = -1 from weightedIntegralRamp_left hδ htleft, abs_of_nonpos hw]
        ring
      _ = _ := by simp
  have hright : (∫ t in b..(1 : ℝ), weightedIntegralGap f t) = 0 := by
    calc
      _ = ∫ _ in b..(1 : ℝ), (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [uIcc_of_le hb1] at ht
        have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨(h0a.trans hab).trans ht.1, ht.2⟩
        have htright : (1 / 2 : ℝ) + δ ≤ t := ht.1
        have hw : 0 ≤ unitIntervalWeight t := by unfold unitIntervalWeight; linarith
        change |unitIntervalWeight t| - unitIntervalWeight t * extendUnitInterval f t = 0
        rw [extendUnitInterval, projIcc_of_mem zero_le_one ht',
          show f ⟨t, ht'⟩ = 1 from weightedIntegralRamp_right hδ htright, abs_of_nonneg hw]
        ring
      _ = _ := by simp
  have hmid : (∫ t in a..b, weightedIntegralGap f t) ≤ 4 * δ ^ 2 := by
    calc
      _ ≤ ∫ _ in a..b, 2 * δ := by
        refine intervalIntegral.integral_mono_on hab (hc.intervalIntegrable _ _)
          (continuous_const.intervalIntegrable _ _) fun t ht => ?_
        have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨h0a.trans ht.1, ht.2.trans hb1⟩
        have htleft : (1 / 2 : ℝ) - δ ≤ t := ht.1
        have htright : t ≤ (1 / 2 : ℝ) + δ := ht.2
        have hprod : 0 ≤ unitIntervalWeight t * extendUnitInterval f t := by
          rw [extendUnitInterval, projIcc_of_mem zero_le_one ht',
            show f ⟨t, ht'⟩ = (t - 1 / 2) / δ from weightedIntegralRamp_middle hδ htleft htright]
          calc
            0 ≤ 2 * ((t - 1 / 2) ^ 2 / δ) := by positivity
            _ = _ := by unfold unitIntervalWeight; ring
        exact (sub_le_self _ hprod).trans (abs_le.2 (by
          unfold unitIntervalWeight
          constructor <;> linarith))
      _ = _ := by rw [intervalIntegral.integral_const, smul_eq_mul]; dsimp [a, b]; ring
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 a)
    (hc.intervalIntegrable a 1), ← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable a b) (hc.intervalIntegrable b 1), hleft, hright, zero_add, add_zero]
  exact hmid

/-- The exact norm follows by making the width of the transition interval tend to zero.

Math Workspace anchor: h-89e4155bd0083282
-/
theorem norm_unitIntervalWeightedIntegral : ‖unitIntervalWeightedIntegral‖ = 1 / 2 := by
  apply le_antisymm
  · exact unitIntervalWeightedIntegral.opNorm_le_bound (by norm_num) norm_weightedIntegral_le
  · let δ : ℕ → ℝ := fun n => (1 / 4) * (1 / ((n : ℝ) + 1))
    have hδ : Tendsto δ atTop (𝓝 0) := by
      simpa only [mul_zero] using
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (1 / 4)
    have hlim : Tendsto (fun n => (1 / 2 : ℝ) - 4 * (δ n) ^ 2) atTop (𝓝 (1 / 2)) := by
      simpa using tendsto_const_nhds.sub ((hδ.pow 2).const_mul (4 : ℝ))
    refine le_of_tendsto hlim (Eventually.of_forall fun n => ?_)
    have hn : 0 < δ n := by dsimp [δ]; positivity
    have hn' : δ n < 1 / 2 := by
      have hle : 1 / ((n : ℝ) + 1) ≤ 1 :=
        div_le_self zero_le_one (by linarith [Nat.cast_nonneg (α := ℝ) n])
      dsimp [δ]
      linarith
    have hL := unitIntervalWeightedIntegral.le_opNorm (weightedIntegralRamp (δ n))
    rw [norm_weightedIntegralRamp hn hn', mul_one, Real.norm_eq_abs] at hL
    have herror := (weightedIntegralRamp_error hn hn').2
    linarith [le_abs_self (unitIntervalWeightedIntegral (weightedIntegralRamp (δ n)))]

private theorem weightedIntegral_not_pos_max (f : C(unitInterval, ℝ)) (hf : ‖f‖ = 1)
    (hL : unitIntervalWeightedIntegral f = 1 / 2) : False := by
  have hint : (∫ t in (0 : ℝ)..1, weightedIntegralGap f t) = 0 := by
    rw [integral_weightedIntegralGap, hL, sub_self]
  have hz := eqOn_zero_of_nonneg_intervalIntegral_eq_zero zero_lt_one
    (continuous_weightedIntegralGap f).continuousOn (fun t _ => weightedIntegralGap_nonneg hf.le t)
    hint
  have hleft : EqOn (extendUnitInterval f) (fun _ => -1) (Ioo 0 (1 / 2)) := by
    intro t ht
    have htr : t < (1 / 2 : ℝ) := ht.2
    have hzero := hz ⟨ht.1.le, htr.le.trans (by norm_num)⟩
    have hw : unitIntervalWeight t < 0 := by unfold unitIntervalWeight; linarith
    change |unitIntervalWeight t| - unitIntervalWeight t * extendUnitInterval f t = 0 at hzero
    rw [abs_of_neg hw] at hzero
    have hprod : unitIntervalWeight t * (extendUnitInterval f t + 1) = 0 := by
      rw [mul_add, mul_one]
      linarith
    linarith [(mul_eq_zero.mp hprod).resolve_left hw.ne]
  have hright : EqOn (extendUnitInterval f) (fun _ => 1) (Ioo (1 / 2) 1) := by
    intro t ht
    have htl : (1 / 2 : ℝ) < t := ht.1
    have hzero := hz ⟨(by norm_num : (0 : ℝ) ≤ 1 / 2).trans htl.le, ht.2.le⟩
    have hw : 0 < unitIntervalWeight t := by unfold unitIntervalWeight; linarith
    change |unitIntervalWeight t| - unitIntervalWeight t * extendUnitInterval f t = 0 at hzero
    rw [abs_of_pos hw] at hzero
    have hprod : unitIntervalWeight t * (extendUnitInterval f t - 1) = 0 := by
      rw [mul_sub, mul_one]
      linarith
    linarith [(mul_eq_zero.mp hprod).resolve_left hw.ne']
  have h₁ := hleft.closure (continuous_extendUnitInterval f) continuous_const
  have h₂ := hright.closure (continuous_extendUnitInterval f) continuous_const
  rw [closure_Ioo (by norm_num : (0 : ℝ) ≠ 1 / 2)] at h₁
  rw [closure_Ioo (by norm_num : (1 / 2 : ℝ) ≠ 1)] at h₂
  have hl : extendUnitInterval f (1 / 2) = -1 := h₁ (by constructor <;> norm_num)
  have hr : extendUnitInterval f (1 / 2) = 1 := h₂ (by constructor <;> norm_num)
  linarith

/-- No continuous unit vector attains the norm of the weighted integral.

Math Workspace anchor: h-89e4155bd0083282
-/
theorem unitIntervalWeightedIntegral_norm_not_attained :
    ¬ ∃ f : C(unitInterval, ℝ), ‖f‖ = 1 ∧
      ‖unitIntervalWeightedIntegral f‖ = ‖unitIntervalWeightedIntegral‖ := by
  rintro ⟨f, hf, hL⟩
  rw [norm_unitIntervalWeightedIntegral, Real.norm_eq_abs] at hL
  rcases le_total 0 (unitIntervalWeightedIntegral f) with hpos | hneg
  · exact weightedIntegral_not_pos_max f hf (by simpa only [abs_of_nonneg hpos] using hL)
  · refine weightedIntegral_not_pos_max (-f) (by simpa only [norm_neg] using hf) ?_
    rw [map_neg]
    simpa only [abs_of_nonpos hneg] using hL

end MathLibrary.FunctionalAnalysis
