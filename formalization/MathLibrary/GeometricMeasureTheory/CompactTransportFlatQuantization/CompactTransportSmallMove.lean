import MathLibrary.GeometricMeasureTheory.CompactTransportPlanFlatBounds.CompactTransportFlatUpper

/-! # Moving a finite measure a uniformly small distance -/

open MeasureTheory Set
open scoped ENNReal

noncomputable section

namespace MathLibrary.GeometricMeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] {s : Set E}

/-- A measurable move by at most `ε` changes the original positive
measure current by scaled flat norm at most its mass times `scale * ε`. -/
theorem euclidean_scaled_flat_norm_le_small_move (hs : IsCompact s)
    (μ : Measure s) [IsFiniteMeasure μ] {q : s → s} (hq : Measurable q)
    {scale ε : ℝ} (hscale : 0 ≤ scale) (hε : 0 ≤ ε) (hmove : ∀ x, dist x (q x) ≤ ε) :
    euclideanScaledFlatNorm scale
      (compactTransportMeasureCurrent μ - compactTransportMeasureCurrent (μ.map q)) ≤
      ENNReal.ofReal (scale * ε * μ.real univ) := by
  let graph (x : s) : s × s := (x, q x)
  let π := μ.map graph
  have hGraph : Measurable graph := measurable_id.prodMk hq
  have hFirst : π.map Prod.fst = μ := by
    change (μ.map graph).map Prod.fst = μ
    rw [Measure.map_map measurable_fst hGraph, show Prod.fst ∘ graph = id from rfl,
      Measure.map_id]
  have hSecond : π.map Prod.snd = μ.map q := by
    change (μ.map graph).map Prod.snd = μ.map q
    rw [Measure.map_map measurable_snd hGraph, show Prod.snd ∘ graph = q from rfl]
  have hPlan : IsPartialTransportCoupling μ (μ.map q) π := ⟨hFirst.le, hSecond.le⟩
  have hπMass : π.real univ = μ.real univ := by
    simp [π, Measure.real, Measure.map_apply hGraph MeasurableSet.univ]
  have hqMass : (μ.map q).real univ = μ.real univ := by
    simp [Measure.real, Measure.map_apply hq MeasurableSet.univ]
  have hDistance : (∫ z, dist z.1 z.2 ∂π) ≤ ε * μ.real univ := by
    letI : CompactSpace s := isCompact_iff_compactSpace.mp hs
    change (∫ z, dist z.1 z.2 ∂(μ.map graph)) ≤ ε * μ.real univ
    rw [integral_map hGraph.aemeasurable (continuous_fst.dist continuous_snd).aestronglyMeasurable]
    change (∫ x, dist x (q x) ∂μ) ≤ ε * μ.real univ
    have hBound : ∀ᵐ x ∂μ, ‖dist x (q x)‖ ≤ ε :=
      Filter.Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_le]
        exact ⟨(neg_nonpos.mpr hε).trans dist_nonneg, hmove x⟩
    exact (le_abs_self _).trans (by
      simpa only [Real.norm_eq_abs] using norm_integral_le_of_norm_le_const hBound)
  have hCost : partialTransportCouplingCost scale μ (μ.map q) π =
      scale * ∫ z, dist z.1 z.2 ∂π := by
    rw [partialTransportCouplingCost, hπMass, hqMass]
    ring
  have hUpper := euclidean_scaled_flat_norm_le_partial_transport_coupling_cost
    hs μ (μ.map q) π hPlan hscale
  rw [hCost] at hUpper
  refine hUpper.trans (ENNReal.ofReal_le_ofReal ?_)
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hDistance hscale

end MathLibrary.GeometricMeasureTheory
