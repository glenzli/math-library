import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace MathLibrary.GeometricMeasureTheory

/-- Radial weight in the Riesz layer-cake identity. On a positive radius it is `r^(-t-1)`. -/
noncomputable def rieszRadialWeight (t r : ℝ) : ℝ≥0∞ := ENNReal.ofReal r ^ (-t - 1)

/-- The positive-radius Riesz radial tail has its exact improper-integral value.

Math Workspace anchor: h-cbe95b308a56d4e1
-/
theorem rieszRadialWeight_lintegral_Ioi {t a : ℝ} (ht : 0 < t) (ha : 0 < a) :
    (∫⁻ r in Ioi a, rieszRadialWeight t r) = ENNReal.ofReal a ^ (-t) / ENNReal.ofReal t := by
  have haExp : -t - 1 < -1 := by linarith only [ht]
  have hInt : IntegrableOn (fun r : ℝ => r ^ (-t - 1)) (Ioi a) :=
    integrableOn_Ioi_rpow_of_lt haExp ha
  have hNonneg : 0 ≤ᵐ[volume.restrict (Ioi a)] (fun r : ℝ => r ^ (-t - 1)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    exact Real.rpow_nonneg (ha.trans hr).le _
  calc
    _ = ∫⁻ r in Ioi a, ENNReal.ofReal (r ^ (-t - 1)) := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      exact ENNReal.ofReal_rpow_of_pos (ha.trans hr)
    _ = ENNReal.ofReal (∫ r in Ioi a, r ^ (-t - 1)) :=
      (ofReal_integral_eq_lintegral_ofReal hInt hNonneg).symm
    _ = _ := by
      rw [integral_Ioi_rpow_of_lt haExp ha, show -t - 1 + 1 = -t by ring,
        neg_div_neg_eq, ENNReal.ofReal_div_of_pos ht, ← ENNReal.ofReal_rpow_of_pos ha]

private theorem mul_rieszRadialWeight_lintegral_Ioi {t a : ℝ} (ht : 0 < t) (ha : 0 < a) :
    ENNReal.ofReal t * (∫⁻ r in Ioi a, rieszRadialWeight t r) = ENNReal.ofReal a ^ (-t) := by
  rw [rieszRadialWeight_lintegral_Ioi ht ha, div_eq_mul_inv,
    mul_comm (ENNReal.ofReal a ^ (-t)) _,
    ENNReal.mul_inv_cancel_left (ENNReal.ofReal_pos.mpr ht).ne' ENNReal.ofReal_ne_top]

/-- At zero distance the true nonnegative radial integral is infinite.

Math Workspace anchor: h-cbe95b308a56d4e1
-/
theorem mul_rieszRadialWeight_lintegral_Ioi_zero_eq_top {t : ℝ} (ht : 0 < t) :
    ENNReal.ofReal t * (∫⁻ r in Ioi (0 : ℝ), rieszRadialWeight t r) = ∞ := by
  apply top_unique
  have hCont : Continuous (fun a : ℝ => ENNReal.ofReal a ^ (-t)) :=
    ENNReal.continuous_rpow_const.comp ENNReal.continuous_ofReal
  have hLim : Tendsto (fun a : ℝ => ENNReal.ofReal a ^ (-t)) (𝓝[>] 0) (𝓝 ∞) := by
    have hAt : Tendsto (fun a : ℝ => ENNReal.ofReal a ^ (-t)) (𝓝 0) (𝓝 (ENNReal.ofReal 0 ^ (-t))) :=
      hCont.continuousAt
    rw [ENNReal.ofReal_zero, ENNReal.zero_rpow_of_neg (neg_lt_zero.mpr ht)] at hAt
    exact hAt.mono_left nhdsWithin_le_nhds
  apply le_of_tendsto hLim
  filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with a ha
  rw [← mul_rieszRadialWeight_lintegral_Ioi ht ha]
  exact mul_le_mul_of_nonneg_left (lintegral_mono_set (Ioi_subset_Ioi ha.le)) (zero_le _)

/-- The literal distance layer-cake expression uses a closed threshold and integrates
only over positive radii. It includes the infinite value at zero distance.

Math Workspace anchor: h-cbe95b308a56d4e1
-/
theorem riesz_distance_eq_closed_tail_lintegral {t a : ℝ} (ht : 0 < t) (ha : 0 ≤ a) :
    ENNReal.ofReal a ^ (-t) = ENNReal.ofReal t *
      ∫⁻ r in Ioi (0 : ℝ), (Ici a).indicator (rieszRadialWeight t) r := by
  rw [lintegral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici]
  rcases ha.eq_or_lt with hZero | hPos
  · subst a
    rw [inter_eq_right.mpr Ioi_subset_Ici_self, ENNReal.ofReal_zero, ENNReal.zero_rpow_of_neg (neg_lt_zero.mpr ht)]
    exact (mul_rieszRadialWeight_lintegral_Ioi_zero_eq_top ht).symm
  · have hInter : Ici a ∩ Ioi (0 : ℝ) = Ici a := inter_eq_left.mpr fun _ hr => hPos.trans_le hr
    rw [hInter, ← restrict_Ioi_eq_restrict_Ici]
    exact (mul_rieszRadialWeight_lintegral_Ioi ht hPos).symm

/-- The extended nonnegative version of the elementary integral on positive radii up to one. -/
theorem lintegral_ennreal_rpow_Ioc_zero_one {p : ℝ} (hp : -1 < p) :
    (∫⁻ r in Ioc (0 : ℝ) 1, ENNReal.ofReal r ^ p) = ENNReal.ofReal (1 / (p + 1)) := by
  have hInt : IntegrableOn (fun r : ℝ => r ^ p) (Ioc 0 1) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp (intervalIntegral.intervalIntegrable_rpow' hp)
  have hNonneg : 0 ≤ᵐ[volume.restrict (Ioc (0 : ℝ) 1)] (fun r : ℝ => r ^ p) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    exact Real.rpow_nonneg hr.1.le _
  calc
    _ = ∫⁻ r in Ioc (0 : ℝ) 1, ENNReal.ofReal (r ^ p) := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      exact ENNReal.ofReal_rpow_of_pos hr.1
    _ = ENNReal.ofReal (∫ r in Ioc (0 : ℝ) 1, r ^ p) :=
      (ofReal_integral_eq_lintegral_ofReal hInt hNonneg).symm
    _ = _ := by
      rw [← intervalIntegral.integral_of_le (show (0 : ℝ) ≤ 1 by norm_num), integral_rpow (Or.inl hp),
        Real.one_rpow, Real.zero_rpow (by linarith : p + 1 ≠ 0), sub_zero]

end MathLibrary.GeometricMeasureTheory
