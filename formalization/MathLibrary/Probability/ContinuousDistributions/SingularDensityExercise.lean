import MathLibrary.Probability.ContinuousDistributions.DensityCDF
import MathLibrary.Probability.ContinuousDistributions.DensityIntegrals
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal ProbabilityTheory Topology

namespace MathLibrary.Probability.ContinuousDistributions

noncomputable section

/-- The exercise's singular density is supported between zero and one. -/
def inverseRootDensity (c x : ℝ) : ℝ := (Ioo (0 : ℝ) 1).indicator (fun u => c * u ^ (-(1/2) : ℝ)) x

theorem inverseRootDensity_eq_div (c x : ℝ) :
    inverseRootDensity c x = if x ∈ Ioo (0 : ℝ) 1 then c / Real.sqrt x else 0 := by
  by_cases hx : x ∈ Ioo (0 : ℝ) 1
  · rw [inverseRootDensity, Set.indicator_of_mem hx, if_pos hx, Real.rpow_neg hx.1.le,
      Real.sqrt_eq_rpow]
    exact (div_eq_mul_inv c _).symm
  · rw [inverseRootDensity, Set.indicator_of_notMem hx, if_neg hx]

private theorem inverseRootDensity_measurable (c : ℝ) : Measurable (inverseRootDensity c) :=
  ((measurable_id.pow_const _).const_mul c).indicator measurableSet_Ioo

private theorem inverseRootDensity_nonneg {c : ℝ} (hc : 0 ≤ c) (x : ℝ) : 0 ≤ inverseRootDensity c x := by
  by_cases hx : x ∈ Ioo (0 : ℝ) 1
  · rw [inverseRootDensity, Set.indicator_of_mem hx]
    exact mul_nonneg hc (Real.rpow_nonneg hx.1.le _)
  · rw [inverseRootDensity, Set.indicator_of_notMem hx]

private theorem nonnegativePower_area {s t : ℝ} (hs : -1 < s) (ht : 0 ≤ t) :
    (∫⁻ x in Ioc (0 : ℝ) t, ENNReal.ofReal (x ^ s)) = ENNReal.ofReal (t ^ (s+1)/(s+1)) := by
  have hm : Measurable (fun x : ℝ => x ^ s) := measurable_id.pow_const _
  have hn : 0 ≤ᵐ[(volume : Measure ℝ).restrict (Ioc 0 t)] fun x => x ^ s := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with x (hx : x ∈ Ioc 0 t)
    exact Real.rpow_nonneg hx.1.le _
  have hi : IntegrableOn (fun x : ℝ => x ^ s) (Ioc 0 t) := (intervalIntegral.intervalIntegrable_rpow' hs).1
  have hF := (hasFiniteIntegral_iff_ofReal hn).mp hi.2
  rw [← ENNReal.ofReal_toReal hF.ne, ← integral_eq_lintegral_of_nonneg_ae hn hm.aestronglyMeasurable,
    ← intervalIntegral.integral_of_le ht, integral_rpow (Or.inl hs), Real.zero_rpow (by linarith : s+1 ≠ 0), sub_zero]

/-- The entire inverse-root density has mass `2c`. -/
theorem inverseRootDensity_normalizing_mass {c : ℝ} (hc : 0 ≤ c) :
    (∫⁻ x, ENNReal.ofReal (inverseRootDensity c x)) = ENNReal.ofReal (2*c) := by
  have he (x : ℝ) : ENNReal.ofReal (inverseRootDensity c x) = (Ioo (0 : ℝ) 1).indicator
      (fun y => ENNReal.ofReal c * ENNReal.ofReal (y ^ (-(1/2) : ℝ))) x := by
    by_cases hx : x ∈ Ioo (0 : ℝ) 1
    · rw [inverseRootDensity, Set.indicator_of_mem hx, Set.indicator_of_mem hx, ENNReal.ofReal_mul hc]
    · rw [inverseRootDensity, Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, ENNReal.ofReal_zero]
  have hm : Measurable (fun x : ℝ => ENNReal.ofReal (x ^ (-(1/2) : ℝ))) :=
    (measurable_id.pow_const _).ennreal_ofReal
  simp_rw [he]
  rw [lintegral_indicator measurableSet_Ioo, restrict_Ioo_eq_restrict_Ioc, lintegral_const_mul _ hm,
    nonnegativePower_area (by norm_num : -1 < -(1/2 : ℝ)) zero_le_one,
    ← ENNReal.ofReal_mul hc, Real.one_rpow]
  norm_num [mul_comm]

/-- The coefficient of the normalized singular law is precisely one half. -/
theorem inverseRootDensity_normalized_iff {c : ℝ} (hc : 0 ≤ c) :
    (∫⁻ x, ENNReal.ofReal (inverseRootDensity c x)) = 1 ↔ c = 1/2 := by
  rw [inverseRootDensity_normalizing_mass hc, ENNReal.ofReal_eq_one]
  constructor <;> intro h <;> linarith

def inverseRootLaw : Measure ℝ := volume.withDensity (fun x => ENNReal.ofReal (inverseRootDensity (1/2) x))

instance inverseRootLaw_probability : IsProbabilityMeasure inverseRootLaw :=
  densityLaw_isProbability _ ((inverseRootDensity_normalized_iff (by norm_num)).mpr rfl)

private theorem inverseRootLaw_cdf_integral (t : ℝ) :
    cdf inverseRootLaw t = ENNReal.toReal
      (∫⁻ x in Ioo 0 1 ∩ Iic t, ENNReal.ofReal (1/2 : ℝ) * ENNReal.ofReal (x ^ (-(1/2) : ℝ))) := by
  rw [cdf_eq_real, measureReal_def, inverseRootLaw, withDensity_apply _ measurableSet_Iic]
  have he (x : ℝ) : ENNReal.ofReal (inverseRootDensity (1/2) x) = (Ioo (0 : ℝ) 1).indicator
      (fun y => ENNReal.ofReal (1/2 : ℝ) * ENNReal.ofReal (y ^ (-(1/2) : ℝ))) x := by
    by_cases hx : x ∈ Ioo (0 : ℝ) 1
    · rw [inverseRootDensity, Set.indicator_of_mem hx, Set.indicator_of_mem hx,
        ENNReal.ofReal_mul (by norm_num : 0 ≤ (1/2 : ℝ))]
    · rw [inverseRootDensity, Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, ENNReal.ofReal_zero]
  simp_rw [he]
  rw [lintegral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo]

/-- The singular law has a square-root CDF on the support and continuous joins. -/
theorem inverseRootLaw_cdf (t : ℝ) :
    cdf inverseRootLaw t = if t ≤ 0 then 0 else if t < 1 then Real.sqrt t else 1 := by
  rw [inverseRootLaw_cdf_integral]
  split_ifs with ht h1
  · have hs : Ioo (0 : ℝ) 1 ∩ Iic t = ∅ := by
      ext x
      simp only [mem_inter_iff, mem_Ioo, mem_Iic, notMem_empty, iff_false]
      rintro ⟨hx,hxt⟩
      linarith [hx.1]
    rw [hs, Measure.restrict_empty, lintegral_zero_measure, ENNReal.toReal_zero]
  · have hs : Ioo (0 : ℝ) 1 ∩ Iic t = Ioc 0 t := by
      ext x
      change (0 < x ∧ x < 1) ∧ x ≤ t ↔ 0 < x ∧ x ≤ t
      exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.trans_lt h1⟩,h.2⟩⟩
    have hm : Measurable (fun x : ℝ => ENNReal.ofReal (x ^ (-(1/2) : ℝ))) :=
      (measurable_id.pow_const _).ennreal_ofReal
    have hNonneg : 0 ≤ (1/2) * (t ^ (-(1/2 : ℝ) + 1) / (-(1/2 : ℝ) + 1)) :=
      mul_nonneg (by norm_num) (div_nonneg (Real.rpow_nonneg (le_of_not_ge ht) _) (by norm_num))
    rw [hs, lintegral_const_mul _ hm, nonnegativePower_area (by norm_num : -1 < -(1/2 : ℝ)) (le_of_not_ge ht),
      ← ENNReal.ofReal_mul (by norm_num : 0 ≤ (1/2 : ℝ)), ENNReal.toReal_ofReal hNonneg, Real.sqrt_eq_rpow]
    rw [show -(1/2 : ℝ) + 1 = 1/2 by norm_num]
    ring
  · have hge : 1 ≤ t := le_of_not_gt h1
    have hs : Ioo (0 : ℝ) 1 ∩ Iic t = Ioo 0 1 := inter_eq_left.mpr (fun _ hx => hx.2.le.trans hge)
    have hc : cdf inverseRootLaw 1 = 1 := by
      rw [cdf_eq_real, measureReal_def, inverseRootLaw, withDensity_apply _ measurableSet_Iic,
        ENNReal.toReal_eq_one_iff]
      have hFull := (inverseRootDensity_normalized_iff (by norm_num : 0 ≤ (1/2 : ℝ))).mpr rfl
      have hOutside : (∫⁻ x in (Iic (1 : ℝ))ᶜ, ENNReal.ofReal (inverseRootDensity (1/2) x)) = 0 := by
        rw [setLIntegral_congr_fun (g := fun _ => 0) measurableSet_Iic.compl, lintegral_zero]
        intro x hx
        have hx' : x ∉ Ioo (0 : ℝ) 1 := fun h => hx (mem_Iic.mpr h.2.le)
        change ENNReal.ofReal (inverseRootDensity (1/2) x) = 0
        rw [inverseRootDensity_eq_div, if_neg hx', ENNReal.ofReal_zero]
      have hsplit := lintegral_add_compl (μ := (volume : Measure ℝ))
        (fun x => ENNReal.ofReal (inverseRootDensity (1/2) x)) (A := Iic (1 : ℝ)) measurableSet_Iic
      rw [hOutside, add_zero,hFull] at hsplit
      exact hsplit
    rw [inverseRootLaw_cdf_integral 1, inter_eq_left.mpr (fun _ hx => hx.2.le)] at hc
    rw [hs, hc]

/-- At the left endpoint the actual CDF is continuous and the right difference quotient diverges. -/
theorem inverseRootLaw_right_slope :
    ContinuousAt (cdf inverseRootLaw) 0 ∧
      Tendsto (fun t : ℝ => (cdf inverseRootLaw t - cdf inverseRootLaw 0) / t) (𝓝[>] 0) atTop := by
  letI : IsProbabilityMeasure ((volume : Measure ℝ).withDensity (fun x =>
      ENNReal.ofReal (inverseRootDensity (1/2) x))) := inverseRootLaw_probability
  refine ⟨(densityLaw_cdf_continuous (inverseRootDensity (1/2))).continuousAt,?_⟩
  refine (tendsto_rpow_neg_nhdsGT_zero (by norm_num : -(1/2 : ℝ) < 0)).congr' ?_
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))]
    with t (ht : 0 < t) (ht1 : t < 1)
  rw [inverseRootLaw_cdf, inverseRootLaw_cdf, if_neg ht.not_ge, if_pos ht1, if_pos le_rfl, sub_zero,
    Real.rpow_neg ht.le, ← Real.sqrt_eq_rpow]
  apply (eq_div_iff ht.ne').mpr
  have hr := Real.sqrt_pos.2 ht
  calc
    (Real.sqrt t)⁻¹ * t = (Real.sqrt t)⁻¹ * (Real.sqrt t)^2 :=
      congrArg (fun x : ℝ => (Real.sqrt t)⁻¹ * x) (Real.sq_sqrt ht.le).symm
    _ = Real.sqrt t := by field_simp [hr.ne']

/-- No real derivative can agree with the one-sided diverging difference quotient. -/
theorem inverseRootLaw_no_finite_right_derivative (d : ℝ) :
    ¬ HasDerivWithinAt (cdf inverseRootLaw) d (Ioi 0) 0 := by
  intro h
  have hLim := (hasDerivWithinAt_iff_tendsto_slope' (by simp : (0 : ℝ) ∉ Ioi 0)).mp h
  have hs : slope (cdf inverseRootLaw) 0 = fun t : ℝ => (cdf inverseRootLaw t - cdf inverseRootLaw 0) / t := by
    funext t
    rw [slope_def_field, sub_zero]
  have hFinite : Tendsto (fun t : ℝ => (cdf inverseRootLaw t - cdf inverseRootLaw 0) / t) (𝓝[>] 0) (𝓝 d) := hs ▸ hLim
  exact not_tendsto_atTop_of_tendsto_nhds hFinite inverseRootLaw_right_slope.2

/-- Before the lower endpoint is approached, the power antiderivative gives the finite cutoff. -/
theorem inverseRootExercise_truncated (c a b : ℝ) (ha : 0 < a) (hab : a ≤ b) :
    (∫ x in a..b, c / Real.sqrt x) = 2 * c * (Real.sqrt b - Real.sqrt a) := by
  have hEq : EqOn (fun x : ℝ => c / Real.sqrt x) (fun x : ℝ => c * x ^ (-(1/2) : ℝ)) (uIcc a b) := by
    intro x hx
    rw [uIcc_of_le hab] at hx
    change c / Real.sqrt x = c * x ^ (-(1/2) : ℝ)
    rw [Real.sqrt_eq_rpow, Real.rpow_neg (ha.le.trans hx.1), div_eq_mul_inv c]
  rw [intervalIntegral.integral_congr hEq, intervalIntegral.integral_const_mul,
    integral_rpow (Or.inl (by norm_num)), show -(1/2 : ℝ)+1 = 1/2 by norm_num,
    ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
  ring

/-- The first two moments use the same integrable power formula as the normalization. -/
theorem inverseRootLaw_power_moment {q : ℝ} (hq : -(1/2 : ℝ) < q) :
    (∫⁻ x, ENNReal.ofReal (x ^ q) ∂inverseRootLaw) = ENNReal.ofReal ((1/2)/(q+1/2)) := by
  have hLaw : inverseRootLaw.map id = (volume : Measure ℝ).withDensity
      (fun x => ENNReal.ofReal (inverseRootDensity (1/2) x)) := by rw [Measure.map_id]; rfl
  rw [show (fun x : ℝ => ENNReal.ofReal (x ^ q)) =
      (fun x : ℝ => ENNReal.ofReal ((fun y : ℝ => y ^ q) (id x))) from rfl,
    density_nonnegative_expectation (X := id) measurable_id (inverseRootDensity_measurable _)
      (inverseRootDensity_nonneg (by norm_num)) hLaw (fun x => x ^ q) (measurable_id.pow_const _)]
  have he (x : ℝ) : ENNReal.ofReal (inverseRootDensity (1/2) x * x ^ q) = (Ioo (0 : ℝ) 1).indicator
      (fun y => ENNReal.ofReal (1/2 : ℝ) * ENNReal.ofReal (y ^ (q-1/2))) x := by
    by_cases hx : x ∈ Ioo (0 : ℝ) 1
    · rw [inverseRootDensity, Set.indicator_of_mem hx, Set.indicator_of_mem hx,
        ← ENNReal.ofReal_mul (by norm_num : 0 ≤ (1/2 : ℝ)), mul_assoc, ← Real.rpow_add hx.1,
        show -(1/2 : ℝ) + q = q-1/2 by ring]
    · rw [inverseRootDensity, Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, zero_mul, ENNReal.ofReal_zero]
  have hm : Measurable (fun x : ℝ => ENNReal.ofReal (x ^ (q-1/2))) := (measurable_id.pow_const _).ennreal_ofReal
  simp_rw [he]
  rw [lintegral_indicator measurableSet_Ioo, restrict_Ioo_eq_restrict_Ioc, lintegral_const_mul _ hm,
    nonnegativePower_area (by linarith : -1 < q-1/2) zero_le_one, ← ENNReal.ofReal_mul (by norm_num : 0 ≤ (1/2 : ℝ)),
    Real.one_rpow, show q-1/2+1 = q+1/2 by ring, mul_one_div]

/-- The mean and variance of the actual inverse-root law. -/
theorem inverseRootLaw_moments : (∫ x, x ∂inverseRootLaw) = 1/3 ∧
    (∫ x, x ^ 2 ∂inverseRootLaw) = 1/5 ∧ Var[id; inverseRootLaw] = 4/45 := by
  have hN : ∀ᵐ x ∂inverseRootLaw, 0 ≤ x := by
    rw [ae_iff]
    have hZ : inverseRootLaw (Iic 0) = 0 := by
      apply (measureReal_eq_zero_iff (measure_ne_top _ _)).mp
      rw [← cdf_eq_real, inverseRootLaw_cdf, if_pos le_rfl]
    exact measure_mono_null (fun _ hx => (lt_of_not_ge hx).le) hZ
  have hm : Measurable (fun x : ℝ => x) := measurable_id
  have hInt₁ : (∫⁻ x, ENNReal.ofReal x ∂inverseRootLaw) = ENNReal.ofReal (1/3 : ℝ) := by
    have h := inverseRootLaw_power_moment (q := 1) (by norm_num)
    norm_num [Real.rpow_one] at h ⊢
    exact h
  have hInt₂ : (∫⁻ x, ENNReal.ofReal (x ^ 2) ∂inverseRootLaw) = ENNReal.ofReal (1/5 : ℝ) := by
    have h := inverseRootLaw_power_moment (q := 2) (by norm_num)
    norm_num [Real.rpow_two] at h ⊢
    exact h
  have hM₁ : (∫ x, x ∂inverseRootLaw) = 1/3 := by
    rw [integral_eq_lintegral_of_nonneg_ae hN hm.aestronglyMeasurable, hInt₁, ENNReal.toReal_ofReal (by norm_num)]
  have hM₂ : (∫ x, x ^ 2 ∂inverseRootLaw) = 1/5 := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (fun x => sq_nonneg x))
      (hm.pow_const (2 : ℕ)).aestronglyMeasurable, hInt₂, ENNReal.toReal_ofReal (by norm_num)]
  have hLp : MemLp id 2 inverseRootLaw := by
    apply (memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).mpr
    refine ⟨(hm.pow_const (2 : ℕ)).aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (ae_of_all _ (fun x => sq_nonneg x))).mpr ?_⟩
    change (∫⁻ x, ENNReal.ofReal (x ^ 2) ∂inverseRootLaw) < ∞
    rw [hInt₂]
    exact ENNReal.ofReal_lt_top
  refine ⟨hM₁,hM₂,?_⟩
  rw [variance_eq_sub hLp]
  change (∫ x, x ^ 2 ∂inverseRootLaw) - (∫ x, x ∂inverseRootLaw) ^ 2 = _
  rw [hM₂,hM₁]
  norm_num

end

end MathLibrary.Probability.ContinuousDistributions
