import MathLibrary.GeometricMeasureTheory.CompactTransportPlanFlatBounds.CompactTransportFlatUpper
import Mathlib.Data.ENNReal.Inv

/-! # A full-mass partial plan for the small-scale upper bound -/

open MeasureTheory Set
open scoped ENNReal

noncomputable section

namespace MathLibrary.GeometricMeasureTheory

section Plan

variable {K : Type*} [MeasurableSpace K]

/-- The scaled product sends the smaller total mass. If one measure has zero total mass,
the plan is zero. -/
def compactTransportSmallScalePlan (μ ν : Measure K) : Measure (K × K) :=
  if μ univ = 0 ∨ ν univ = 0 then 0
  else (min (μ univ) (ν univ) / (μ univ * ν univ)) • (μ.prod ν)

/-- For two finite positive measures the actual plan transports mass equal to the smaller total. -/
theorem compact_transport_small_scale_plan_mass (μ ν : Measure K)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    compactTransportSmallScalePlan μ ν univ = min (μ univ) (ν univ) := by
  by_cases h : μ univ = 0 ∨ ν univ = 0
  · rcases h with hμ | hν
    · simp [compactTransportSmallScalePlan, hμ]
    · simp [compactTransportSmallScalePlan, hν]
  · have hμ : μ univ ≠ 0 := fun hz => h (Or.inl hz)
    have hν : ν univ ≠ 0 := fun hz => h (Or.inr hz)
    rw [compactTransportSmallScalePlan, if_neg h, Measure.smul_apply, smul_eq_mul,
      ← univ_prod_univ, Measure.prod_prod]
    exact ENNReal.div_mul_cancel (mul_ne_zero hμ hν)
      (ENNReal.mul_ne_top (measure_ne_top μ univ) (measure_ne_top ν univ))

theorem compact_transport_small_scale_plan_real_mass (μ ν : Measure K)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    (compactTransportSmallScalePlan μ ν).real univ = min (μ.real univ) (ν.real univ) := by
  unfold Measure.real
  rw [compact_transport_small_scale_plan_mass,
    ENNReal.toReal_min (measure_ne_top μ univ) (measure_ne_top ν univ)]

private theorem scaled_product_coefficient_mul_le_one {a b : ℝ≥0∞}
    (ha : a ≠ 0) (hb : b ≠ 0) (hat : a ≠ ⊤) (hbt : b ≠ ⊤) :
    min a b / (a * b) * b ≤ 1 := by
  apply (ENNReal.mul_le_mul_iff_right ha hat).mp
  calc
    _ = min a b / (a * b) * (a * b) := by ac_rfl
    _ = min a b := ENNReal.div_mul_cancel (mul_ne_zero ha hb) (ENNReal.mul_ne_top hat hbt)
    _ ≤ _ := by simpa only [mul_one] using min_le_left a b

/-- Each marginal of the scaled product is dominated by its corresponding input. -/
theorem compact_transport_small_scale_plan_feasible (μ ν : Measure K)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    IsPartialTransportCoupling μ ν (compactTransportSmallScalePlan μ ν) := by
  by_cases h : μ univ = 0 ∨ ν univ = 0
  · rw [compactTransportSmallScalePlan, if_pos h]
    exact zero_is_partial_transport_coupling μ ν
  · have hμ : μ univ ≠ 0 := fun hz => h (Or.inl hz)
    have hν : ν univ ≠ 0 := fun hz => h (Or.inr hz)
    have hμt := measure_ne_top μ univ
    have hνt := measure_ne_top ν univ
    have hFirst := scaled_product_coefficient_mul_le_one hμ hν hμt hνt
    have hSecond : min (μ univ) (ν univ) / (μ univ * ν univ) * μ univ ≤ 1 := by
      simpa only [min_comm (ν univ) (μ univ), mul_comm (ν univ) (μ univ)] using
        scaled_product_coefficient_mul_le_one hν hμ hνt hμt
    unfold IsPartialTransportCoupling
    simp only [compactTransportSmallScalePlan, if_neg h, Measure.map_smul,
      Measure.map_fst_prod, Measure.map_snd_prod, smul_smul]
    constructor
    · intro S
      simpa only [Measure.smul_apply, smul_eq_mul, one_mul] using mul_le_mul_left hFirst (μ S)
    · intro S
      simpa only [Measure.smul_apply, smul_eq_mul, one_mul] using mul_le_mul_left hSecond (ν S)

end Plan

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] {s : Set E}

/-- The distance integral of the true scaled product is bounded by the carrier diameter
times the transported mass. -/
theorem compact_transport_small_scale_plan_integral_dist_le (hs : IsCompact s)
    (μ ν : Measure s) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    (∫ z, dist z.1 z.2 ∂compactTransportSmallScalePlan μ ν) ≤
      Metric.diam s * min (μ.real univ) (ν.real univ) := by
  letI : CompactSpace s := isCompact_iff_compactSpace.mp hs
  let π := compactTransportSmallScalePlan μ ν
  have hπ := compact_transport_small_scale_plan_feasible μ ν
  letI : IsFiniteMeasure π := partial_transport_coupling_isFinite hπ
  have hDistInt := partial_transport_coupling_integrable_dist hπ
  have hMass : π.real univ = min (μ.real univ) (ν.real univ) :=
    compact_transport_small_scale_plan_real_mass μ ν
  calc
    _ ≤ ∫ _ : s × s, Metric.diam s ∂π :=
      integral_mono hDistInt (integrable_const _) fun z =>
        Metric.dist_le_diam_of_mem hs.isBounded z.1.property z.2.property
    _ = _ := by rw [integral_const, smul_eq_mul, hMass, mul_comm]

private theorem unmatched_mass_of_min (a b : ℝ) : a + b - 2 * min a b = |a - b| := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]
    ring
  · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
    ring

variable [NormedSpace ℝ E]

/-- The scaled product upper bound for the small-scale side of the flat norm limit. -/
theorem euclidean_scaled_flat_norm_le_abs_mass_sub_add_scale_diam (hs : IsCompact s)
    (μ ν : Measure s) [IsFiniteMeasure μ] [IsFiniteMeasure ν] {scale : ℝ} (hscale : 0 ≤ scale) :
    euclideanScaledFlatNorm scale
      (compactTransportMeasureCurrent μ - compactTransportMeasureCurrent ν) ≤
      ENNReal.ofReal (|μ.real univ - ν.real univ| +
        scale * Metric.diam s * min (μ.real univ) (ν.real univ)) := by
  let π := compactTransportSmallScalePlan μ ν
  have hMass : π.real univ = min (μ.real univ) (ν.real univ) :=
    compact_transport_small_scale_plan_real_mass μ ν
  have hUpper := euclidean_scaled_flat_norm_le_partial_transport_coupling_cost hs μ ν π
    (compact_transport_small_scale_plan_feasible μ ν) hscale
  refine hUpper.trans (ENNReal.ofReal_le_ofReal ?_)
  rw [partialTransportCouplingCost, hMass, unmatched_mass_of_min, mul_assoc]
  exact add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (compact_transport_small_scale_plan_integral_dist_le hs μ ν) hscale)

end MathLibrary.GeometricMeasureTheory
