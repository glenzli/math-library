import MathLibrary.GeometricMeasureTheory.CompactTransportCompactDuality.CompactTransportCompactDuality
import MathLibrary.GeometricMeasureTheory.CompactPartialTransportAttainment.CompactPartialTransportTestExtension
import MathLibrary.GeometricMeasureTheory.CompactTransportPlanFlatBounds.CompactTransportFlatUpper
import MathLibrary.GeometricMeasureTheory.CompactTransportLipschitzFlatLower.CompactTransportLipschitzFlatLower

/-! # Scaled flat norm, partial transport and ambient tests -/

open BoundedContinuousFunction Filter MeasureTheory Set
open scoped NNReal ENNReal

noncomputable section

namespace MathLibrary.GeometricMeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {s : Set E}

/-- On a common compact carrier, the true scaled flat norm, minimum partial
transport cost and maximum bounded ambient Lipschitz test agree. The
oriented plan and its unmatched measures give a minimizing decomposition.

Math Workspace anchor: h-5ecbd85dc8dc8aa3
-/
theorem compact_measure_flat_partial_transport_duality (hs : IsCompact s)
    (μ ν : FiniteMeasure s) {L : ℝ≥0} (hL : 0 < L) :
    let T := compactTransportMeasureCurrent μ.toMeasure - compactTransportMeasureCurrent ν.toMeasure
    ∃ (π : FiniteMeasure (s × s)) (g : E → ℝ) (d : EuclideanFlatDecomposition T),
      IsPartialTransportCoupling μ.toMeasure ν.toMeasure π.toMeasure ∧
      LipschitzWith L g ∧ (∀ x, |g x| ≤ 1) ∧
      d.filling = compactTransportPlanCurrent hs π.toMeasure ∧
      d.residual = compactTransportMeasureCurrent (μ.toMeasure - π.toMeasure.map Prod.fst) -
        compactTransportMeasureCurrent (ν.toMeasure - π.toMeasure.map Prod.snd) ∧
      let cost := partialTransportCouplingCost L μ.toMeasure ν.toMeasure π.toMeasure
      euclideanScaledFlatNorm L T = ENNReal.ofReal cost ∧
      (euclideanScaledFlatNorm L T).toReal = cost ∧
      cost = ((∫ x : s, g x ∂μ.toMeasure) - ∫ x : s, g x ∂ν.toMeasure) ∧
      (∀ ρ : Measure (s × s), IsPartialTransportCoupling μ.toMeasure ν.toMeasure ρ →
        cost ≤ partialTransportCouplingCost L μ.toMeasure ν.toMeasure ρ) ∧
      (∀ h : E → ℝ, LipschitzWith L h → (∀ x, |h x| ≤ 1) →
        ((∫ x : s, h x ∂μ.toMeasure) - ∫ x : s, h x ∂ν.toMeasure) ≤ cost) ∧
      euclideanCurrentMass d.residual + ENNReal.ofReal L * euclideanCurrentMass d.filling =
        euclideanScaledFlatNorm L T := by
  dsimp only
  letI : CompactSpace s := isCompact_iff_compactSpace.mp hs
  obtain ⟨π, f, hπ, hf, hCost, hMin, hMax⟩ := exists_compact_transport_plan_test_duality L μ ν
  obtain ⟨g, hg, hgBound, hgEq⟩ := exists_bounded_lipschitz_extension hf.2 hf.1
  let d := compactTransportPlanFlatDecomposition hs μ.toMeasure ν.toMeasure π.toMeasure hπ
  let T := compactTransportMeasureCurrent μ.toMeasure - compactTransportMeasureCurrent ν.toMeasure
  let cost := partialTransportCouplingCost L μ.toMeasure ν.toMeasure π.toMeasure
  have hPos : 0 ≤ cost := by
    have hZero : (0 : s →ᵇ ℝ) ∈ partialTransportTests s L :=
      ⟨by simp, LipschitzWith.const' (α := s) (0 : ℝ)⟩
    rw [show cost = _ from hCost]
    simpa using hMax 0 hZero
  have hAmbientValue : cost = ((∫ x : s, g x ∂μ.toMeasure) - ∫ x : s, g x ∂ν.toMeasure) := by
    have hμ : (∫ x : s, g x ∂μ.toMeasure) = ∫ x, f x ∂μ.toMeasure :=
      integral_congr_ae (Eventually.of_forall hgEq)
    have hν : (∫ x : s, g x ∂ν.toMeasure) = ∫ x, f x ∂ν.toMeasure :=
      integral_congr_ae (Eventually.of_forall hgEq)
    rw [hμ, hν]
    exact hCost
  have hUpper : euclideanScaledFlatNorm L T ≤ ENNReal.ofReal cost :=
    euclidean_scaled_flat_norm_le_partial_transport_coupling_cost hs μ.toMeasure ν.toMeasure π.toMeasure hπ
      (NNReal.coe_nonneg L)
  have hLower : ENNReal.ofReal cost ≤ euclideanScaledFlatNorm L T := by
    rw [hAmbientValue]
    exact ofReal_compact_transport_lipschitz_test_le_flat_norm hs μ.toMeasure ν.toMeasure hL hg hgBound
  have hFlat := hUpper.antisymm hLower
  have hOptimal : euclideanCurrentMass d.residual + ENNReal.ofReal L * euclideanCurrentMass d.filling =
      euclideanScaledFlatNorm L T := by
    refine le_antisymm ?_ (euclidean_scaled_flat_norm_le_of_decomposition d)
    rw [hFlat]
    exact compact_transport_plan_flat_decomposition_cost_le hs μ.toMeasure ν.toMeasure π.toMeasure hπ
      (NNReal.coe_nonneg L)
  refine ⟨π, g, d, hπ, hg, hgBound, rfl, rfl, hFlat, ?_, hAmbientValue, hMin, ?_, hOptimal⟩
  · change (euclideanScaledFlatNorm L T).toReal = cost
    rw [hFlat, ENNReal.toReal_ofReal hPos]
  · intro h hh hhBound
    have hRead := ofReal_compact_transport_lipschitz_test_le_flat_norm hs μ.toMeasure ν.toMeasure hL hh hhBound
    change _ ≤ euclideanScaledFlatNorm L T at hRead
    rw [hFlat] at hRead
    exact ((ENNReal.ofReal_le_iff_le_toReal ENNReal.ofReal_ne_top).mp hRead).trans_eq
      (ENNReal.toReal_ofReal hPos)

end MathLibrary.GeometricMeasureTheory
