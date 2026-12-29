import MathLibrary.GeometricMeasureTheory.FractionalIntervalPerimeter.FractionalIntervalLocal
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

noncomputable section

namespace MathLibrary.GeometricMeasureTheory

open Filter MeasureTheory Set
open scoped ENNReal Topology symmDiff

local notation "χ" => Set.indicator (Ioo (0 : ℝ) 1) (fun _ : ℝ => (1 : ℝ))

/-- The actual signed difference quotient of the indicator of the open unit interval. -/
def unitIntervalBVDifferenceQuotient (r x : ℝ) : ℝ :=
  (χ (x + r) - χ x) / r

/-- The distributional variation of the actual unit interval indicator is two. -/
theorem unit_interval_bv_test_variation :
    (⨆ φ : {φ : ℝ → ℝ // RealPerimeterAdmissible φ},
      ENNReal.ofReal (∫ x : ℝ, χ x * deriv φ.val x)) = 2 := by
  rw [← real_test_perimeter_interval (L := 1) (by norm_num), realTestPerimeter]
  congr 1
  funext φ
  rw [← integral_indicator measurableSet_Ioo]
  apply congrArg ENNReal.ofReal
  apply integral_congr_ae
  refine Eventually.of_forall fun x => ?_
  by_cases hx : x ∈ Ioo (0 : ℝ) 1 <;> simp [Set.indicator, hx]

theorem integrable_unit_interval_bv_difference_quotient (r : ℝ) :
    Integrable (unitIntervalBVDifferenceQuotient r) volume := by
  have hχ : Measurable χ := measurable_const.indicator measurableSet_Ioo
  have hShift : Measurable (fun x : ℝ => χ (x + r)) :=
    hχ.comp (measurable_id.add measurable_const)
  have hMeas : AEStronglyMeasurable (fun x : ℝ => χ (x + r) - χ x) volume :=
    (hShift.sub hχ).aestronglyMeasurable
  have hInt : Integrable (fun x : ℝ => χ (x + r) - χ x) volume :=
    (integrable_norm_iff hMeas).mp (by simpa only [Real.norm_eq_abs] using
      fractional_interval_translation_abs_integrable 1 r)
  exact hInt.div_const r

/-- The genuine element of Lebesgue L¹ presented by the signed quotient. -/
def unitIntervalBVDifferenceL1 (r : ℝ) : ℝ →₁[volume] ℝ :=
  (memLp_one_iff_integrable.mpr (integrable_unit_interval_bv_difference_quotient r)).toLp _

theorem unit_interval_bv_difference_L1_ae_eq (r : ℝ) :
    unitIntervalBVDifferenceL1 r =ᵐ[volume] unitIntervalBVDifferenceQuotient r :=
  (memLp_one_iff_integrable.mpr (integrable_unit_interval_bv_difference_quotient r)).coeFn_toLp

/-- At every point other than the endpoints, the quotient is eventually zero. -/
theorem unit_interval_bv_difference_tendsto_at_point {x : ℝ} (hx0 : x ≠ 0) (hx1 : x ≠ 1) :
    Tendsto (fun r : ℝ => unitIntervalBVDifferenceQuotient r x) (𝓝[>] 0) (𝓝 0) := by
  apply tendsto_const_nhds.congr'
  rcases lt_or_gt_of_ne hx0 with hx | hx
  · filter_upwards [Ioo_mem_nhdsGT (neg_pos.mpr hx)] with r hr
    have hxOff : x ∉ Ioo (0 : ℝ) 1 := fun h => (not_lt_of_ge hx.le) h.1
    have hShiftOff : x + r ∉ Ioo (0 : ℝ) 1 := fun h => by linarith [h.1, hr.2]
    simp [unitIntervalBVDifferenceQuotient, Set.indicator, hxOff, hShiftOff]
  · rcases lt_or_gt_of_ne hx1 with hxBelow | hxAbove
    · filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hxBelow)] with r hr
      have hxIn : x ∈ Ioo (0 : ℝ) 1 := ⟨hx, hxBelow⟩
      have hShiftIn : x + r ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hr.1], by linarith [hr.2]⟩
      simp [unitIntervalBVDifferenceQuotient, Set.indicator, hxIn, hShiftIn]
    · filter_upwards [(self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] (0 : ℝ))] with r hr
      have hxOff : x ∉ Ioo (0 : ℝ) 1 := fun h => (not_lt_of_ge hxAbove.le) h.2
      have hShiftOff : x + r ∉ Ioo (0 : ℝ) 1 := fun h => by linarith [h.2, mem_Ioi.mp hr]
      simp [unitIntervalBVDifferenceQuotient, Set.indicator, hxOff, hShiftOff]

/-- The pointwise quotients tend to zero at Lebesgue-almost every point. -/
theorem unit_interval_bv_difference_tendsto_ae :
    ∀ᵐ x : ℝ ∂volume,
      Tendsto (fun r : ℝ => unitIntervalBVDifferenceQuotient r x) (𝓝[>] 0) (𝓝 0) := by
  filter_upwards [(volume : Measure ℝ).ae_ne (0 : ℝ),
    (volume : Measure ℝ).ae_ne (1 : ℝ)] with x hx0 hx1
  exact unit_interval_bv_difference_tendsto_at_point hx0 hx1

/-- The Lebesgue L¹ norm of every quotient with step strictly between zero and one equals two. -/
theorem unit_interval_bv_difference_norm {r : ℝ} (hr : 0 < r) (hrOne : r < 1) :
    ‖unitIntervalBVDifferenceL1 r‖ = 2 := by
  rw [L1.norm_eq_integral_norm]
  calc
    _ = ∫ x : ℝ, |unitIntervalBVDifferenceQuotient r x| := by
      apply integral_congr_ae
      filter_upwards [unit_interval_bv_difference_L1_ae_eq r] with x hx
      rw [hx, Real.norm_eq_abs]
    _ = 2 := by
      simp_rw [unitIntervalBVDifferenceQuotient, abs_div, abs_of_pos hr]
      rw [integral_div, fractional_interval_translation_l1 (L := 1) (by norm_num),
        abs_of_pos hr, min_eq_left hrOne.le, mul_div_cancel_right₀ _ hr.ne']

private theorem unit_interval_bv_shift_mass (r : ℝ) :
    (volume : Measure ℝ) (Ioo (-r) (1 - r) ∆ Ioo 0 1) = ENNReal.ofReal (2 * min |r| 1) := by
  let S := Ioo (-r) (1 - r) ∆ Ioo (0 : ℝ) 1
  have hMeas : MeasurableSet S := measurableSet_Ioo.symmDiff measurableSet_Ioo
  have hValue (x : ℝ) : ENNReal.ofReal |χ (x + r) - χ x| =
      S.indicator (fun _ => (1 : ℝ≥0∞)) x := by
    rw [fractional_interval_translation_abs_eq_indicator]
    change ENNReal.ofReal (S.indicator (fun _ => (1 : ℝ)) x) = _
    by_cases hx : x ∈ S <;> simp [Set.indicator, hx]
  calc
    _ = ∫⁻ x, S.indicator (fun _ => (1 : ℝ≥0∞)) x :=
      (lintegral_indicator_one hMeas).symm
    _ = ∫⁻ x : ℝ, ENNReal.ofReal |χ (x + r) - χ x| := lintegral_congr fun x => (hValue x).symm
    _ = _ := fractional_interval_translation_lintegral (L := 1) (by norm_num) r

/-- The quotients tend to zero in measure on the entire real line, as the measure
of the translation symmetric difference tends to zero. -/
theorem unit_interval_bv_difference_tendsto_in_measure :
    TendstoInMeasure (volume : Measure ℝ) unitIntervalBVDifferenceQuotient (𝓝[>] 0) (fun _ => 0) := by
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  have hBound : Tendsto (fun r : ℝ => ENNReal.ofReal (2 * min |r| 1)) (𝓝[>] 0) (𝓝 0) := by
    have hRealCont : Continuous (fun r : ℝ => 2 * min |r| 1) := by fun_prop
    have hCont : Continuous (fun r : ℝ => ENNReal.ofReal (2 * min |r| 1)) :=
      ENNReal.continuous_ofReal.comp hRealCont
    simpa using (hCont.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hBound
    (fun _ => zero_le _) fun r => ?_
  rw [← unit_interval_bv_shift_mass r]
  refine measure_mono (fun x hx => ?_)
  by_contra hOutside
  have hZero : |χ (x + r) - χ x| = 0 := by
    rw [fractional_interval_translation_abs_eq_indicator, indicator_of_notMem hOutside]
  have hQuotZero : unitIntervalBVDifferenceQuotient r x = 0 := by
    rw [unitIntervalBVDifferenceQuotient, abs_eq_zero.mp hZero, zero_div]
  exact (not_le_of_gt hε) (by simpa [hQuotZero] using hx)

/-- The right-hand difference quotients of the unit-interval BV indicator have
no limit in the actual Lebesgue L¹ space.

Math Workspace anchor: h-6e4e3d9a47f01f49
-/
theorem unit_interval_bv_difference_no_L1_limit (g : ℝ →₁[volume] ℝ) :
    ¬ Tendsto unitIntervalBVDifferenceL1 (𝓝[>] 0) (𝓝 g) := by
  intro hStrong
  have hZero : TendstoInMeasure (volume : Measure ℝ) (fun r => ⇑(unitIntervalBVDifferenceL1 r))
      (𝓝[>] 0) (fun _ => 0) :=
    unit_interval_bv_difference_tendsto_in_measure.congr
      (fun r => (unit_interval_bv_difference_L1_ae_eq r).symm) EventuallyEq.rfl
  have hAeZero := tendstoInMeasure_ae_unique (tendstoInMeasure_of_tendsto_Lp hStrong) hZero
  have hCoeZero : ⇑(0 : ℝ →₁[volume] ℝ) =ᵐ[volume] (fun _ => (0 : ℝ)) := Lp.coeFn_zero ℝ 1 volume
  have hg : g = 0 := Lp.ext (hAeZero.trans hCoeZero.symm)
  have hNormZero : Tendsto (fun r => ‖unitIntervalBVDifferenceL1 r‖) (𝓝[>] 0) (𝓝 0) := by
    simpa [hg] using hStrong.norm
  have hNormTwo : Tendsto (fun r => ‖unitIntervalBVDifferenceL1 r‖) (𝓝[>] 0) (𝓝 2) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with r hr
    exact (unit_interval_bv_difference_norm hr.1 hr.2).symm
  exact (by norm_num : (0 : ℝ) ≠ 2) (tendsto_nhds_unique hNormZero hNormTwo)

end MathLibrary.GeometricMeasureTheory
