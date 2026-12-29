import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # The cutoff masses of the fractional radial kernels -/

open Filter MeasureTheory Set
open scoped Topology ENNReal Interval

namespace MathLibrary.GeometricMeasureTheory

theorem fractional_tail_radial_integrable {R s : ℝ} (hR : 0 < R) (hs : 0 < s) :
    IntegrableOn (fun r : ℝ => r ^ (-1 - s)) (Ici R) :=
  Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi
    (integrableOn_Ioi_rpow_of_lt (by linarith only [hs] : (-1 : ℝ) - s < -1) hR)

theorem fractional_tail_radial_integral {R s : ℝ} (hR : 0 < R) (hs : 0 < s) :
    (∫ r in Ici R, r ^ (-1 - s)) = R ^ (-s) / s := by
  have hExp : (-1 : ℝ) - s + 1 = -s := by ring
  rw [integral_Ici_eq_integral_Ioi, integral_Ioi_rpow_of_lt (by linarith only [hs]) hR, hExp,
    neg_div_neg_eq]

/-- The exact mass of the small scales, with a fixed positive cutoff. -/
theorem fractional_small_scale_mass_eq {R s : ℝ} (hR : 0 < R) (hs : s < 1) :
    (1 - s) * (∫ r in Ioo 0 R, r ^ (-s)) = R ^ (1 - s) := by
  have hExp : -s + 1 = 1 - s := by ring
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hR.le,
    integral_rpow (Or.inl (by linarith only [hs])), hExp,
    Real.zero_rpow (sub_ne_zero.mpr hs.ne'), sub_zero]
  field_simp [sub_ne_zero.mpr hs.ne']

/-- The same small-scale mass as a genuine nonnegative Lebesgue integral. -/
theorem fractional_small_scale_lintegral_mass_eq {R s : ℝ} (hR : 0 < R) (hs : s < 1) :
    (∫⁻ r in Ioo 0 R, ENNReal.ofReal ((1 - s) * r ^ (-s))) = ENNReal.ofReal (R ^ (1 - s)) := by
  have hInt : IntegrableOn (fun r : ℝ => (1 - s) * r ^ (-s)) (Ioo 0 R) :=
    ((intervalIntegral.integrableOn_Ioo_rpow_iff hR).mpr (by linarith only [hs])).const_mul _
  have hNN : 0 ≤ᵐ[(volume : Measure ℝ).restrict (Ioo 0 R)] (fun r => (1 - s) * r ^ (-s)) :=
    ae_restrict_of_forall_mem measurableSet_Ioo
      (fun _ hr => mul_nonneg (sub_nonneg.mpr hs.le) (Real.rpow_nonneg hr.1.le _))
  rw [← ofReal_integral_eq_lintegral_ofReal hInt hNN, integral_const_mul,
    fractional_small_scale_mass_eq hR hs]

theorem fractional_small_scale_away_mass_eq {η R s : ℝ} (hηR : η ≤ R) (hs : s < 1) :
    (1 - s) * (∫ r in Icc η R, r ^ (-s)) = R ^ (1 - s) - η ^ (1 - s) := by
  have hExp : -s + 1 = 1 - s := by ring
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hηR,
    integral_rpow (Or.inl (by linarith only [hs])), hExp]
  field_simp [sub_ne_zero.mpr hs.ne']

private theorem tendsto_positive_radius_power {R : ℝ} (hR : 0 < R) :
    Tendsto (fun s : ℝ => R ^ (1 - s)) (𝓝[<] (1 : ℝ)) (𝓝 (1 : ℝ)) := by
  have hc : Continuous (fun s : ℝ => R ^ (1 - s)) :=
    (Real.continuous_const_rpow hR.ne').comp (continuous_const.sub continuous_id)
  have ht : Tendsto (fun s : ℝ => R ^ (1 - s)) (𝓝 (1 : ℝ)) (𝓝 (R ^ (1 - (1 : ℝ)))) :=
    hc.continuousAt
  simpa only [sub_self, Real.rpow_zero] using ht.mono_left nhdsWithin_le_nhds

theorem tendsto_fractional_small_scale_mass {R : ℝ} (hR : 0 < R) :
    Tendsto (fun s : ℝ => (1 - s) * (∫ r in Ioo 0 R, r ^ (-s)))
      (𝓝[<] (1 : ℝ)) (𝓝 (1 : ℝ)) := by
  apply (tendsto_positive_radius_power hR).congr'
  filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with s hs
  exact (fractional_small_scale_mass_eq hR hs.2).symm

theorem tendsto_fractional_small_scale_lintegral_mass {R : ℝ} (hR : 0 < R) :
    Tendsto (fun s : ℝ => ∫⁻ r in Ioo 0 R, ENNReal.ofReal ((1 - s) * r ^ (-s)))
      (𝓝[<] (1 : ℝ)) (𝓝 (1 : ℝ≥0∞)) := by
  have ht : Tendsto (fun s : ℝ => ENNReal.ofReal (R ^ (1 - s)))
      (𝓝[<] (1 : ℝ)) (𝓝 (1 : ℝ≥0∞)) := by
    simpa only [ENNReal.ofReal_one] using ENNReal.tendsto_ofReal (tendsto_positive_radius_power hR)
  apply ht.congr'
  filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with s hs
  exact (fractional_small_scale_lintegral_mass_eq hR hs.2).symm

/-- Every portion separated from zero has vanishing small-scale mass. -/
theorem tendsto_fractional_small_scale_away_mass {η R : ℝ} (hη : 0 < η) (hR : 0 < R) :
    Tendsto (fun s : ℝ => (1 - s) * (∫ r in Icc η R, r ^ (-s)))
      (𝓝[<] (1 : ℝ)) (𝓝 (0 : ℝ)) := by
  by_cases hηR : η ≤ R
  · have ht : Tendsto (fun s : ℝ => R ^ (1 - s) - η ^ (1 - s))
        (𝓝[<] (1 : ℝ)) (𝓝 (0 : ℝ)) := by
      simpa only [sub_self] using (tendsto_positive_radius_power hR).sub (tendsto_positive_radius_power hη)
    apply ht.congr'
    filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with s hs
    exact (fractional_small_scale_away_mass_eq hηR hs.2).symm
  · simpa only [Icc_eq_empty hηR, setIntegral_empty, mul_zero] using
      (tendsto_const_nhds :
        Tendsto (fun _ : ℝ => (0 : ℝ)) (𝓝[<] (1 : ℝ)) (𝓝 (0 : ℝ)))

end MathLibrary.GeometricMeasureTheory
