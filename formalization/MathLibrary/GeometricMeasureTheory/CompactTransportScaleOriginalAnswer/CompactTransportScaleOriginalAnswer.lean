import MathLibrary.GeometricMeasureTheory.CompactTransportScaleOriginalAnswer.CompactTransportSmallScaleOriginalAnswer
import MathLibrary.GeometricMeasureTheory.CompactTransportScaleOriginalAnswer.CompactTransportSignedSeparationTests

/-! # Both original scale-limit arguments for a signed measure -/

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace MathLibrary.GeometricMeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {s : Set E}

/-- The scaled product-plan squeeze and the separated Jordan tests give both
limits in the original solution.

Math Workspace anchor: h-eb3b5bbe523a903c
-/
theorem compact_transport_signed_flat_scale_limits_original_answer
    (hs : IsCompact s) (σ : SignedMeasure s) :
    let flat := fun scale : ℝ => euclideanScaledFlatNorm scale (compactTransportSignedMeasureCurrent σ)
    Tendsto flat (𝓝[>] 0) (𝓝 (ENNReal.ofReal |σ univ|)) ∧
      Tendsto flat atTop (𝓝 (σ.totalVariation univ)) := by
  let μ : FiniteMeasure s := ⟨σ.toJordanDecomposition.posPart, inferInstance⟩
  let ν : FiniteMeasure s := ⟨σ.toJordanDecomposition.negPart, inferInstance⟩
  have hMass : μ.toMeasure.real univ - ν.toMeasure.real univ = σ univ := by
    have h := congrArg (fun τ : SignedMeasure s => τ univ) σ.toSignedMeasure_toJordanDecomposition
    simpa only [μ, ν, JordanDecomposition.toSignedMeasure, VectorMeasure.coe_sub,
      Pi.sub_apply, Measure.toSignedMeasure_apply, if_pos MeasurableSet.univ, measureReal_def] using h
  exact ⟨by simpa only [hMass] using tendsto_compact_transport_flat_norm_small_scale_original_answer hs μ ν,
    tendsto_compact_transport_signed_flat_atTop_original_answer hs σ⟩

end MathLibrary.GeometricMeasureTheory
