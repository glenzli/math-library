import MathLibrary.GeometricMeasureTheory.CompactTransportWeakFlatConvergence.CompactTransportWeakFlatConvergence
import MathLibrary.GeometricMeasureTheory.BVDirectionalTranslation.BVL1TestDuality
import Mathlib.MeasureTheory.VectorMeasure.Decomposition.RadonNikodym

/-! # Mass of the current associated with a compactly carried signed measure -/

open Filter MeasureTheory Set
open scoped ContDiff Distributions ENNReal

noncomputable section

namespace MathLibrary.GeometricMeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {s : Set E}

/-- The mass obtained from ambient smooth compactly supported tests equals
the total variation of the original signed measure on its compact carrier. -/
theorem euclidean_current_mass_signed_measure (hs : IsCompact s) (σ : SignedMeasure s) :
    euclideanCurrentMass (compactTransportSignedMeasureCurrent σ) = σ.totalVariation univ := by
  refine le_antisymm ?_ ?_
  · change euclideanCurrentMass
        (compactTransportMeasureCurrent σ.toJordanDecomposition.posPart -
          compactTransportMeasureCurrent σ.toJordanDecomposition.negPart) ≤
      (σ.toJordanDecomposition.posPart + σ.toJordanDecomposition.negPart) univ
    rw [Measure.add_apply]
    exact compact_transport_measure_current_sub_mass_le σ.toJordanDecomposition.posPart
      σ.toJordanDecomposition.negPart
  · have hEmbedding : MeasurableEmbedding (Subtype.val : s → E) :=
      MeasurableEmbedding.subtype_coe hs.isClosed.measurableSet
    let j : JordanDecomposition E :=
      ⟨σ.toJordanDecomposition.posPart.map Subtype.val,
        σ.toJordanDecomposition.negPart.map Subtype.val,
        hEmbedding.mutuallySingular_map σ.toJordanDecomposition.mutuallySingular⟩
    let τ := j.toSignedMeasure
    have hJordan : τ.toJordanDecomposition = j := JordanDecomposition.toJordanDecomposition_toSignedMeasure j
    have hVariation : τ.totalVariation univ = σ.totalVariation univ := by
      simp only [SignedMeasure.totalVariation, hJordan, j, Measure.add_apply,
        Measure.map_apply hEmbedding.measurable MeasurableSet.univ, preimage_univ]
    have hAmbient (φ : EuclideanZeroTest E) :
        compactTransportSignedMeasureCurrent σ φ = bvSignedTestIntegral τ (φ : E → ℝ) := by
      simp only [compact_transport_signed_measure_current_apply, bvSignedTestIntegral, hJordan, j,
        integral_map hEmbedding.measurable.aemeasurable φ.contDiff.continuous.aestronglyMeasurable]
    let μ := τ.totalVariation
    letI : IsFiniteMeasure μ := by
      dsimp only [μ, SignedMeasure.totalVariation]
      infer_instance
    let g := τ.rnDeriv μ
    have hg : Integrable g μ := SignedMeasure.integrable_rnDeriv _ _
    have hRep : μ.withDensityᵥ g = τ := by
      apply SignedMeasure.withDensityᵥ_rnDeriv_eq
      refine VectorMeasure.AbsolutelyContinuous.mk fun A hA hZero => ?_
      rw [Measure.toENNRealVectorMeasure_apply_measurable hA] at hZero
      exact τ.null_of_totalVariation_zero hZero
    have hMass : σ.totalVariation univ = ENNReal.ofReal (∫ x, |g x| ∂μ) := by
      rw [← hVariation, ← hRep]
      exact bv_signed_totalVariation_withDensity_univ hg
    rw [hMass, ← bv_l1_norm_eq_test_sup hg]
    refine iSup_le fun φ => ?_
    let ψ : EuclideanZeroTest E := ⟨φ.val, φ.property.1, φ.property.2.1, subset_univ _⟩
    have hBound : ∀ x, |ψ x| ≤ 1 := φ.property.2.2
    have hPair : compactTransportSignedMeasureCurrent σ ψ = ∫ x, ψ x * g x ∂μ := by
      rw [hAmbient, ← hRep]
      exact bv_signed_test_integral_withDensity hg ψ.contDiff.continuous.aestronglyMeasurable
        (Eventually.of_forall hBound)
    have hLe : (∫ x, g x * φ.val x ∂μ) ≤ |compactTransportSignedMeasureCurrent σ ψ| := by
      calc
        _ = ∫ x, ψ x * g x ∂μ := integral_congr_ae (Eventually.of_forall fun _ => mul_comm _ _)
        _ ≤ _ := by rw [hPair]; exact le_abs_self _
    exact (ENNReal.ofReal_le_ofReal hLe).trans
      (euclidean_current_test_le_mass _ ψ fun x => by simpa only [Real.norm_eq_abs] using hBound x)

end MathLibrary.GeometricMeasureTheory
