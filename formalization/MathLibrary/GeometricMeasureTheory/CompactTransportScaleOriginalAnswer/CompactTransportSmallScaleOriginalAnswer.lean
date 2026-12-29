import MathLibrary.GeometricMeasureTheory.CompactTransportCompactDuality.CompactTransportMeasureFlatDuality
import MathLibrary.GeometricMeasureTheory.CompactTransportSignedScaleLimits.CompactTransportSmallScale

/-! # The plan-based lower bound and small-scale limit in Exercise 35.5 -/

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

noncomputable section

namespace MathLibrary.GeometricMeasureTheory

/-- A partial plan cannot remove the difference of the two total masses from its cost. -/
theorem abs_mass_sub_le_partial_transport_coupling_cost {K : Type*}
    [MetricSpace K] [MeasurableSpace K] {μ ν : Measure K}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {π : Measure (K × K)}
    (hπ : IsPartialTransportCoupling μ ν π) {scale : ℝ} (hscale : 0 ≤ scale) :
    |μ.real univ - ν.real univ| ≤ partialTransportCouplingCost scale μ ν π := by
  have hMass := partial_transport_coupling_mass_le_min hπ
  have hμ : π.real univ ≤ μ.real univ :=
    ENNReal.toReal_mono (measure_ne_top μ univ) (hMass.trans (min_le_left _ _))
  have hν : π.real univ ≤ ν.real univ :=
    ENNReal.toReal_mono (measure_ne_top ν univ) (hMass.trans (min_le_right _ _))
  have hDistance : 0 ≤ ∫ z, dist z.1 z.2 ∂π := integral_nonneg (fun _ => dist_nonneg)
  have hTransport := mul_nonneg hscale hDistance
  rw [partialTransportCouplingCost, abs_le]
  constructor <;> linarith only [hμ, hν, hTransport]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {s : Set E}

/-- For a positive scale, apply the mass bound to an actual minimizing partial plan. -/
theorem compact_transport_small_scale_lower_of_partial_transport (hs : IsCompact s)
    (μ ν : FiniteMeasure s) {scale : ℝ} (hscale : 0 < scale) :
    ENNReal.ofReal (|μ.toMeasure.real univ - ν.toMeasure.real univ|) ≤
      euclideanScaledFlatNorm scale
        (compactTransportMeasureCurrent μ.toMeasure - compactTransportMeasureCurrent ν.toMeasure) := by
  let L := scale.toNNReal
  have hLreal : (L : ℝ) = scale := Real.coe_toNNReal _ hscale.le
  have hL : 0 < L := by
    rw [← NNReal.coe_lt_coe, NNReal.coe_zero, hLreal]
    exact hscale
  obtain ⟨π, _, _, hπ, _, _, _, _, hFlat, _⟩ := compact_measure_flat_partial_transport_duality hs μ ν hL
  have hCost := ENNReal.ofReal_le_ofReal
    (abs_mass_sub_le_partial_transport_coupling_cost hπ (NNReal.coe_nonneg L))
  rw [← hFlat] at hCost
  simpa only [hLreal] using hCost

/-- The mass left by an optimal plan and the cost of the scaled product squeeze the right limit. -/
theorem tendsto_compact_transport_flat_norm_small_scale_original_answer (hs : IsCompact s)
    (μ ν : FiniteMeasure s) :
    Tendsto (fun scale : ℝ => euclideanScaledFlatNorm scale
      (compactTransportMeasureCurrent μ.toMeasure - compactTransportMeasureCurrent ν.toMeasure))
      (𝓝[>] (0 : ℝ)) (𝓝 (ENNReal.ofReal (|μ.toMeasure.real univ - ν.toMeasure.real univ|))) := by
  let a := |μ.toMeasure.real univ - ν.toMeasure.real univ|
  let D := Metric.diam s
  let m := min (μ.toMeasure.real univ) (ν.toMeasure.real univ)
  have hContinuous : Continuous (fun scale : ℝ => ENNReal.ofReal (a + scale * D * m)) :=
    ENNReal.continuous_ofReal.comp (by fun_prop)
  have hUpper : Tendsto (fun scale : ℝ => ENNReal.ofReal (a + scale * D * m)) (𝓝[>] (0 : ℝ))
      (𝓝 (ENNReal.ofReal a)) := by
    simpa only [ContinuousWithinAt, zero_mul, add_zero] using
      (hContinuous.continuousWithinAt :
        ContinuousWithinAt (fun scale : ℝ => ENNReal.ofReal (a + scale * D * m)) (Ioi 0) 0)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hUpper ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with scale (hscale : 0 < scale)
    exact compact_transport_small_scale_lower_of_partial_transport hs μ ν hscale
  · filter_upwards [self_mem_nhdsWithin] with scale (hscale : 0 < scale)
    exact euclidean_scaled_flat_norm_le_abs_mass_sub_add_scale_diam
      hs μ.toMeasure ν.toMeasure hscale.le

end MathLibrary.GeometricMeasureTheory
