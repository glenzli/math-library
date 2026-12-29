import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

open Filter Function MeasureTheory Set
open scoped ENNReal Topology

namespace MathLibrary.GeometricMeasureTheory

/-- The genuine extended angular inverse power. It retains infinity at the zeros of cosine. -/
noncomputable def projectionAngleFactor (t θ : ℝ) : ℝ≥0∞ := ENNReal.ofReal |Real.cos θ| ^ (-t)

/-- The angular constant is the normalized integral over the actual half-open interval of angles.

Math Workspace anchor: h-9e3eddde9d581b15
-/
noncomputable def projectionAngularConstant (t : ℝ) : ℝ≥0∞ :=
  (ENNReal.ofReal Real.pi)⁻¹ * ∫⁻ θ in Ico (0 : ℝ) Real.pi, projectionAngleFactor t θ

theorem measurable_projectionAngleFactor (t : ℝ) : Measurable (projectionAngleFactor t) :=
  (ENNReal.continuous_rpow_const.measurable.comp ENNReal.continuous_ofReal.measurable).comp
    Real.continuous_cos.abs.measurable

/-- The actual angular integrand has period π.

Math Workspace anchor: h-9e3eddde9d581b15
-/
theorem projectionAngleFactor_periodic (t : ℝ) : Periodic (projectionAngleFactor t) Real.pi := by
  intro θ
  rw [projectionAngleFactor, Real.cos_add_pi, abs_neg, projectionAngleFactor]

private theorem projectionAngleFactor_lintegral_period (t a : ℝ) :
    (∫⁻ θ in Ico a (a+Real.pi), projectionAngleFactor t θ) =
      ∫⁻ θ in Ico (0 : ℝ) Real.pi, projectionAngleFactor t θ := by
  rw [restrict_Ico_eq_restrict_Ioc, restrict_Ico_eq_restrict_Ioc]
  haveI : VAddInvariantMeasure (AddSubgroup.zmultiples Real.pi) ℝ volume :=
    ⟨fun c s _ => measure_preimage_add _ _ _⟩
  have h := (isAddFundamentalDomain_Ioc Real.pi_pos a volume).setLIntegral_eq
    (isAddFundamentalDomain_Ioc Real.pi_pos (0 : ℝ) volume)
    (projectionAngleFactor t) (projectionAngleFactor_periodic t).map_vadd_zmultiples
  rw [zero_add] at h
  exact h

/-- Integration over a whole period is invariant under translating the argument.

Math Workspace anchor: h-9e3eddde9d581b15
-/
theorem projectionAngleFactor_lintegral_shift (t a : ℝ) :
    (∫⁻ θ in Ico (0 : ℝ) Real.pi, projectionAngleFactor t (θ+a)) =
      ∫⁻ θ in Ico (0 : ℝ) Real.pi, projectionAngleFactor t θ := by
  have hPre : (fun θ : ℝ => θ+a) ⁻¹' Ico a (a+Real.pi) = Ico (0 : ℝ) Real.pi := by
    ext θ
    change (a ≤ θ+a ∧ θ+a < a+Real.pi) ↔ (0 ≤ θ ∧ θ < Real.pi)
    constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith only [h₁,h₂]
  have hShift : MeasurePreserving (fun θ : ℝ => θ+a) volume volume :=
    measurePreserving_add_right volume a
  calc
    _ = ∫⁻ θ in Ico a (a+Real.pi), projectionAngleFactor t θ := by
      simpa only [hPre] using hShift.setLIntegral_comp_preimage
        (s := Ico a (a + Real.pi)) measurableSet_Ico (measurable_projectionAngleFactor t)
    _ = _ := projectionAngleFactor_lintegral_period t a

private theorem abs_sub_pi_div_two_le {θ : ℝ} (hθ : θ ∈ Icc 0 Real.pi) :
    |θ - Real.pi/2| ≤ Real.pi/2 :=
  abs_le.mpr ⟨by linarith only [hθ.1], by linarith only [hθ.2]⟩

/-- The cosine singularity is exactly the sine of the distance to the midpoint on this period.

Math Workspace anchor: h-9e3eddde9d581b15
-/
theorem abs_cos_eq_sin_abs_sub_pi_div_two {θ : ℝ} (hθ : θ ∈ Icc 0 Real.pi) :
    |Real.cos θ| = Real.sin |θ - Real.pi/2| := by
  by_cases h : Real.pi/2 ≤ θ
  · have hArg : 0 ≤ θ - Real.pi/2 := sub_nonneg.mpr h
    have hSin : 0 ≤ Real.sin (θ-Real.pi/2) := Real.sin_nonneg_of_nonneg_of_le_pi hArg (by
      linarith only [hθ.2, Real.pi_pos])
    rw [abs_of_nonneg hArg, Real.sin_sub_pi_div_two]
    exact abs_of_nonpos (neg_nonneg.mp (by rwa [Real.sin_sub_pi_div_two] at hSin))
  · have hArg : θ-Real.pi/2 < 0 := sub_neg.mpr (lt_of_not_ge h)
    have hSin : 0 ≤ Real.sin (Real.pi/2-θ) := Real.sin_nonneg_of_nonneg_of_le_pi
      (sub_nonneg.mpr (lt_of_not_ge h).le) (by linarith only [hθ.1, Real.pi_pos])
    rw [abs_of_neg hArg, neg_sub, Real.sin_pi_div_two_sub]
    exact abs_of_nonneg (by rwa [Real.sin_pi_div_two_sub] at hSin)

/-- Jordan's inequality gives the exact singular power bound required for the angular integral.

Math Workspace anchor: h-9e3eddde9d581b15
-/
theorem projectionAngleFactor_le_midpoint_power {t θ : ℝ} (ht : 0 < t) (hθ : θ ∈ Icc 0 Real.pi) :
    projectionAngleFactor t θ ≤ ENNReal.ofReal (Real.pi/2)^t * ENNReal.ofReal |θ-Real.pi/2| ^ (-t) := by
  let u := |θ-Real.pi/2|
  have hSin := Real.mul_le_sin (abs_nonneg (θ-Real.pi/2)) (abs_sub_pi_div_two_le hθ)
  have hCoeff : ENNReal.ofReal (2/Real.pi) = (ENNReal.ofReal (Real.pi/2))⁻¹ := by
    rw [← ENNReal.ofReal_inv_of_pos Real.pi_div_two_pos, inv_div]
  calc
    projectionAngleFactor t θ = ENNReal.ofReal (Real.sin u)^(-t) := by
      rw [projectionAngleFactor, abs_cos_eq_sin_abs_sub_pi_div_two hθ]
    _ ≤ ENNReal.ofReal ((2/Real.pi)*u)^(-t) := by
      rw [ENNReal.rpow_neg, ENNReal.rpow_neg]
      exact ENNReal.inv_le_inv.mpr (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hSin) ht.le)
    _ = _ := by
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.mul_rpow_of_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
        hCoeff, ENNReal.inv_rpow, ENNReal.rpow_neg, inv_inv]

private theorem lintegral_abs_sub_midpoint_rpow_lt_top {t : ℝ} (ht : t < 1) :
    (∫⁻ θ in Ico (0 : ℝ) Real.pi, ENNReal.ofReal |θ-Real.pi/2| ^ (-t)) < ∞ := by
  let h := Real.pi/2
  let f (r : ℝ) := ENNReal.ofReal r ^ (-t)
  have hPos : 0 < h := Real.pi_div_two_pos
  have hPi : h ≤ Real.pi := half_le_self Real.pi_pos.le
  have hF : Measurable f :=
    ENNReal.continuous_rpow_const.measurable.comp ENNReal.continuous_ofReal.measurable
  have hInt : IntegrableOn (fun r : ℝ => r ^ (-t)) (Ioc 0 h) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hPos.le).mp
      (intervalIntegral.intervalIntegrable_rpow' (by linarith only [ht]))
  have hNonneg : 0 ≤ᵐ[volume.restrict (Ioc (0 : ℝ) h)] (fun r : ℝ => r ^ (-t)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    exact Real.rpow_nonneg hr.1.le _
  have hBase : (∫⁻ r in Ioc (0 : ℝ) h, f r) < ∞ := by
    calc
      _ = ∫⁻ r in Ioc (0 : ℝ) h, ENNReal.ofReal (r ^ (-t)) := by
        apply lintegral_congr_ae
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
        exact ENNReal.ofReal_rpow_of_pos hr.1
      _ = ENNReal.ofReal (∫ r in Ioc (0 : ℝ) h, r ^ (-t)) :=
        (ofReal_integral_eq_lintegral_ofReal hInt hNonneg).symm
      _ < ∞ := ENNReal.ofReal_lt_top
  have hLeftPreserving : MeasurePreserving (fun θ : ℝ => h-θ) volume volume := by
    simpa only [Function.comp_apply, sub_eq_add_neg] using
      (measurePreserving_add_left volume h).comp (Measure.measurePreserving_neg (volume : Measure ℝ))
  have hLeftPre : (fun θ : ℝ => h-θ) ⁻¹' Ioc 0 h = Ico 0 h := by
    ext θ
    change (0 < h-θ ∧ h-θ ≤ h) ↔ (0 ≤ θ ∧ θ < h)
    constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith only [h₁,h₂]
  have hLeft : (∫⁻ θ in Ico (0 : ℝ) h, f |θ-h|) = ∫⁻ r in Ioc (0 : ℝ) h, f r := by
    calc
      _ = ∫⁻ θ in Ico (0 : ℝ) h, f (h-θ) := by
        apply lintegral_congr_ae
        filter_upwards [ae_restrict_mem measurableSet_Ico] with θ hθ
        rw [abs_of_nonpos (sub_nonpos.mpr hθ.2.le), neg_sub]
      _ = _ := by
        simpa only [hLeftPre] using hLeftPreserving.setLIntegral_comp_preimage
          (s := Ioc (0 : ℝ) h) measurableSet_Ioc hF
  have hRightPreserving : MeasurePreserving (fun θ : ℝ => θ-h) volume volume := by
    simpa only [sub_eq_add_neg] using measurePreserving_add_right volume (-h)
  have hRightPre : (fun θ : ℝ => θ-h) ⁻¹' Ico 0 h = Ico h Real.pi := by
    ext θ
    change (0 ≤ θ-h ∧ θ-h < h) ↔ (h ≤ θ ∧ θ < Real.pi)
    have heq : h+h = Real.pi := by dsimp [h]; ring
    constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith only [h₁,h₂,heq]
  have hRight : (∫⁻ θ in Ico h Real.pi, f |θ-h|) = ∫⁻ r in Ioc (0 : ℝ) h, f r := by
    calc
      _ = ∫⁻ θ in Ico h Real.pi, f (θ-h) := by
        apply lintegral_congr_ae
        filter_upwards [ae_restrict_mem measurableSet_Ico] with θ hθ
        rw [abs_of_nonneg (sub_nonneg.mpr hθ.1)]
      _ = ∫⁻ r in Ico (0 : ℝ) h, f r := by
        simpa only [hRightPre] using hRightPreserving.setLIntegral_comp_preimage
          (s := Ico (0 : ℝ) h) measurableSet_Ico hF
      _ = _ := by rw [restrict_Ico_eq_restrict_Ioc]
  have hDisjoint : Disjoint (Ico (0 : ℝ) h) (Ico h Real.pi) := disjoint_left.2 fun _ h₁ h₂ => h₁.2.not_ge h₂.1
  change (∫⁻ θ in Ico (0 : ℝ) Real.pi, f |θ-h|) < ∞
  rw [← Ico_union_Ico_eq_Ico hPos.le hPi, lintegral_union measurableSet_Ico hDisjoint, hLeft, hRight]
  exact ENNReal.add_lt_top.mpr ⟨hBase,hBase⟩

/-- The normalized angular constant is strictly positive and finite at every exponent `0<t<1`.

Math Workspace anchor: h-9e3eddde9d581b15
-/
theorem projectionAngularConstant_pos_lt_top {t : ℝ} (ht : 0 < t) (ht₁ : t < 1) :
    0 < projectionAngularConstant t ∧ projectionAngularConstant t < ∞ := by
  have hLower : ENNReal.ofReal Real.pi ≤ ∫⁻ θ in Ico (0 : ℝ) Real.pi, projectionAngleFactor t θ := by
    calc
      _ = ∫⁻ _ in Ico (0 : ℝ) Real.pi, (1 : ℝ≥0∞) := by
        rw [lintegral_const, Measure.restrict_apply_univ, one_mul, Real.volume_Ico, sub_zero]
      _ ≤ _ := by
        apply lintegral_mono
        intro θ
        rw [projectionAngleFactor, ENNReal.rpow_neg]
        calc
          (1 : ℝ≥0∞) = 1⁻¹ := by simp
          _ ≤ _ := ENNReal.inv_le_inv.mpr (by
            simpa only [ENNReal.one_rpow, ENNReal.ofReal_one] using
              ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (abs_le.2 ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩)) ht.le)
  have hMidMeas : Measurable fun θ : ℝ => ENNReal.ofReal |θ-Real.pi/2| ^ (-t) :=
    (ENNReal.continuous_rpow_const.measurable.comp ENNReal.continuous_ofReal.measurable).comp
      (continuous_id.sub continuous_const).abs.measurable
  have hUpper : (∫⁻ θ in Ico (0 : ℝ) Real.pi, projectionAngleFactor t θ) < ∞ := by
    calc
      _ ≤ ∫⁻ θ in Ico (0 : ℝ) Real.pi, ENNReal.ofReal (Real.pi/2)^t * ENNReal.ofReal |θ-Real.pi/2| ^ (-t) :=
        setLIntegral_mono' measurableSet_Ico fun θ hθ => projectionAngleFactor_le_midpoint_power ht (mem_Icc_of_Ico hθ)
      _ = ENNReal.ofReal (Real.pi/2)^t * (∫⁻ θ in Ico (0 : ℝ) Real.pi, ENNReal.ofReal |θ-Real.pi/2| ^ (-t)) :=
        lintegral_const_mul _ hMidMeas
      _ < ∞ := ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg ht.le ENNReal.ofReal_ne_top)
        (lintegral_abs_sub_midpoint_rpow_lt_top ht₁)
  exact ⟨ENNReal.mul_pos (ENNReal.inv_pos.mpr ENNReal.ofReal_ne_top).ne'
      ((ENNReal.ofReal_pos.mpr Real.pi_pos).trans_le hLower).ne',
    ENNReal.mul_lt_top (ENNReal.inv_lt_top.mpr (ENNReal.ofReal_pos.mpr Real.pi_pos)) hUpper⟩

/-- The scalar constant is the embedded ordinary interval integral in the textbook.
The isolated infinite value of the extended kernel is on a Lebesgue-null singleton.

Math Workspace anchor: h-9e3eddde9d581b15
-/
theorem projectionAngularConstant_eq_intervalIntegral {t : ℝ} (ht : 0 < t) (ht₁ : t < 1) :
    IntegrableOn (fun θ : ℝ => |Real.cos θ| ^ (-t)) (Ico 0 Real.pi) ∧
    projectionAngularConstant t = ENNReal.ofReal ((1 / Real.pi) *
      ∫ θ in (0 : ℝ)..Real.pi, |Real.cos θ| ^ (-t)) := by
  let ρ := volume.restrict (Ico (0 : ℝ) Real.pi)
  let f (θ : ℝ) := |Real.cos θ| ^ (-t)
  have hf (θ : ℝ) : 0 ≤ f θ := Real.rpow_nonneg (abs_nonneg _) _
  have hNonneg : 0 ≤ᵐ[ρ] f := ae_of_all _ hf
  have hAE : (fun θ => ENNReal.ofReal (f θ)) =ᵐ[ρ] projectionAngleFactor t := by
    filter_upwards [ae_restrict_mem measurableSet_Ico,
      ae_restrict_of_ae ((volume : Measure ℝ).ae_ne (Real.pi/2))] with θ hθ hne
    have hMem := mem_Icc_of_Ico hθ
    have hAbsPos : 0 < |Real.cos θ| := by
      rw [abs_cos_eq_sin_abs_sub_pi_div_two hMem]
      exact Real.sin_pos_of_pos_of_lt_pi (abs_pos.mpr (sub_ne_zero.mpr hne))
        ((abs_sub_pi_div_two_le hMem).trans_lt (half_lt_self Real.pi_pos))
    exact (ENNReal.ofReal_rpow_of_pos hAbsPos).symm
  have hLint := lintegral_congr_ae hAE
  have hFinite : (∫⁻ θ, projectionAngleFactor t θ ∂ρ) < ∞ := lt_top_iff_ne_top.2 fun h => by
    have hConst := (projectionAngularConstant_pos_lt_top ht ht₁).2
    change (ENNReal.ofReal Real.pi)⁻¹ * (∫⁻ θ, projectionAngleFactor t θ ∂ρ) < ∞ at hConst
    rw [h, ENNReal.mul_top (ENNReal.inv_pos.mpr ENNReal.ofReal_ne_top).ne'] at hConst
    exact (lt_irrefl _ hConst)
  have hMeasurable : AEStronglyMeasurable f ρ :=
    (measurable_projectionAngleFactor t).ennreal_toReal.aestronglyMeasurable.congr
      (hAE.mono fun θ h => by
        change (projectionAngleFactor t θ).toReal = f θ
        rw [← h, ENNReal.toReal_ofReal (hf θ)])
  have hInt : Integrable f ρ :=
    ⟨hMeasurable, (hasFiniteIntegral_iff_ofReal hNonneg).mpr (hLint.symm ▸ hFinite)⟩
  refine ⟨hInt, ?_⟩
  change projectionAngularConstant t = ENNReal.ofReal (1 / Real.pi * ∫ θ in (0 : ℝ)..Real.pi, f θ)
  rw [one_div, intervalIntegral.integral_of_le Real.pi_pos.le, ← integral_Ico_eq_integral_Ioc,
    ENNReal.ofReal_mul (inv_nonneg.mpr Real.pi_pos.le), ENNReal.ofReal_inv_of_pos Real.pi_pos,
    ofReal_integral_eq_lintegral_ofReal hInt hNonneg, hLint]
  rfl

end MathLibrary.GeometricMeasureTheory
