import MathLibrary.GeometricMeasureTheory.CompactTransportSignedScaleLimits.CompactTransportSignedCurrentMass
import MathLibrary.GeometricMeasureTheory.CompactTransportSignedScaleLimits.CompactTransportSmallScale
import MathLibrary.GeometricMeasureTheory.CompactTransportSignedScaleLimits.CompactTransportSmallScaleLower
import MathLibrary.GeometricMeasureTheory.CompactTransportSignedScaleLimits.CompactTransportSmoothFlatLower

/-! # The two scale limits for a compactly carried signed measure -/

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace MathLibrary.GeometricMeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {s : Set E}

/-- The original scaled flat norm of a compactly carried signed measure tends
to its absolute signed mass at zero from the right and to its total variation
at infinity.

Math Workspace anchor: h-a7ea86fa95e39e4c
-/
theorem compact_transport_signed_flat_scale_limits (hs : IsCompact s) (σ : SignedMeasure s) :
    let F := fun scale : ℝ => euclideanScaledFlatNorm scale (compactTransportSignedMeasureCurrent σ)
    Tendsto F (𝓝[>] 0) (𝓝 (ENNReal.ofReal |σ univ|)) ∧
      Tendsto F atTop (𝓝 (σ.totalVariation univ)) := by
  dsimp only
  let μ := σ.toJordanDecomposition.posPart
  let ν := σ.toJordanDecomposition.negPart
  have hSignedMass : μ.real univ - ν.real univ = σ univ := by
    have h := congrArg (fun τ : SignedMeasure s => τ univ) σ.toSignedMeasure_toJordanDecomposition
    simpa only [μ, ν, JordanDecomposition.toSignedMeasure, VectorMeasure.coe_sub,
      Pi.sub_apply, Measure.toSignedMeasure_apply, if_pos MeasurableSet.univ, measureReal_def] using h
  constructor
  · let a : ℝ := |μ.real univ - ν.real univ|
    let D : ℝ := Metric.diam s
    let m : ℝ := min (μ.real univ) (ν.real univ)
    have hRight : ContinuousWithinAt (fun scale : ℝ => ENNReal.ofReal (a + scale * D * m))
        (Ioi (0 : ℝ)) (0 : ℝ) :=
      (ENNReal.continuous_ofReal.comp (by fun_prop)).continuousWithinAt
    have hUpper : Tendsto (fun scale : ℝ => ENNReal.ofReal (a + scale * D * m))
        (𝓝[>] 0) (𝓝 (ENNReal.ofReal a)) := by
      simpa only [ContinuousWithinAt, zero_mul, add_zero] using hRight
    rw [← hSignedMass]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hUpper ?_ ?_
    · exact Eventually.of_forall fun scale =>
        ofReal_abs_compact_transport_mass_difference_le_scaled_flat_norm hs μ ν scale
    · filter_upwards [self_mem_nhdsWithin] with scale (hscale : 0 < scale)
      exact euclidean_scaled_flat_norm_le_abs_mass_sub_add_scale_diam hs μ ν hscale.le
  · rw [← euclidean_current_mass_signed_measure hs σ]
    exact tendsto_euclidean_scaled_flat_norm_atTop _
      (compact_transport_measure_current_sub_isCompactFinite μ ν hs)

end MathLibrary.GeometricMeasureTheory
