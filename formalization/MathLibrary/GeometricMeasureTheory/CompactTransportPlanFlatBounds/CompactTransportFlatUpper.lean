import MathLibrary.GeometricMeasureTheory.CompactTransportPlanFlatBounds.CompactTransportPlanCurrent
import MathLibrary.GeometricMeasureTheory.CompactPartialCouplingCost.CompactPartialCouplingCost
import Mathlib.MeasureTheory.Measure.Sub

/-! # The residual and filling upper bound for partial transport -/

open MeasureTheory Set
open scoped ENNReal

noncomputable section

namespace MathLibrary.GeometricMeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] {s : Set E}

private theorem unmatched_current_add (μ ν : Measure s) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ν ≤ μ) :
    compactTransportMeasureCurrent (μ - ν) + compactTransportMeasureCurrent ν =
      compactTransportMeasureCurrent μ := by
  apply ContinuousLinearMap.ext
  intro φ
  rw [← compact_transport_measure_current_add]
  simp only [compact_transport_measure_current_apply, Measure.sub_add_cancel_of_le h]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [BorelSpace E] in
private theorem unmatched_mass (μ : Measure s) [IsFiniteMeasure μ]
    (π : Measure (s × s)) [IsFiniteMeasure π] {p : s × s → s} (hp : Measurable p)
    (h : π.map p ≤ μ) :
    (μ - π.map p).real univ = μ.real univ - π.real univ := by
  unfold Measure.real
  rw [Measure.sub_apply MeasurableSet.univ h,
    ENNReal.toReal_sub_of_le (h univ) (measure_ne_top μ univ),
    Measure.map_apply hp MeasurableSet.univ, preimage_univ]

section FinitePlan

variable (hs : IsCompact s) (μ ν : Measure s) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
  (π : Measure (s × s)) [IsFiniteMeasure π] (hπ : IsPartialTransportCoupling μ ν π)

/-- The actual unmatched measure currents and oriented segment current decompose
the given zero-current. -/
def compactTransportPlanFlatDecomposition :
    EuclideanFlatDecomposition (compactTransportMeasureCurrent μ - compactTransportMeasureCurrent ν) where
  residual := compactTransportMeasureCurrent (μ - π.map Prod.fst) -
    compactTransportMeasureCurrent (ν - π.map Prod.snd)
  filling := compactTransportPlanCurrent hs π
  residual_finite := compact_transport_measure_current_sub_isCompactFinite
    (μ - π.map Prod.fst) (ν - π.map Prod.snd) hs
  filling_normal := compact_transport_plan_current_isCompactNormal hs π
  eq_decomposition := by
    rw [← unmatched_current_add μ (π.map Prod.fst) hπ.1,
      ← unmatched_current_add ν (π.map Prod.snd) hπ.2, compact_transport_plan_current_boundary]
    abel

/-- The weighted mass of the decomposition is bounded by the true plan cost. -/
theorem compact_transport_plan_flat_decomposition_cost_le {scale : ℝ} (hscale : 0 ≤ scale) :
    let d := compactTransportPlanFlatDecomposition hs μ ν π hπ
    euclideanCurrentMass d.residual + ENNReal.ofReal scale * euclideanCurrentMass d.filling ≤
      ENNReal.ofReal (partialTransportCouplingCost scale μ ν π) := by
  let μ₀ := μ - π.map Prod.fst
  let ν₀ := ν - π.map Prod.snd
  let D := ∫ z, dist z.1 z.2 ∂π
  have hD : 0 ≤ D := integral_nonneg fun _ => dist_nonneg
  change euclideanCurrentMass (compactTransportMeasureCurrent μ₀ - compactTransportMeasureCurrent ν₀) +
      ENNReal.ofReal scale * euclideanCurrentMass (compactTransportPlanCurrent hs π) ≤
      ENNReal.ofReal (partialTransportCouplingCost scale μ ν π)
  calc
    _ ≤ μ₀ univ + ν₀ univ + ENNReal.ofReal scale * ENNReal.ofReal D := by
      exact add_le_add (compact_transport_measure_current_sub_mass_le μ₀ ν₀)
        (mul_le_mul_right (compact_transport_plan_current_mass_le hs π) _)
    _ = ENNReal.ofReal (μ₀.real univ + ν₀.real univ + scale * D) := by
      change _ = ENNReal.ofReal ((μ₀ univ).toReal + (ν₀ univ).toReal + scale * D)
      rw [ENNReal.ofReal_add (add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
          (mul_nonneg hscale hD),
        ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg,
        ENNReal.ofReal_mul hscale]
      rw [ENNReal.ofReal_toReal (measure_ne_top μ₀ univ), ENNReal.ofReal_toReal (measure_ne_top ν₀ univ)]
    _ = _ := by
      rw [show μ₀.real univ = _ from unmatched_mass μ π measurable_fst hπ.1,
        show ν₀.real univ = _ from unmatched_mass ν π measurable_snd hπ.2,
        partialTransportCouplingCost]
      congr 1
      dsimp only [D]
      ring

end FinitePlan

/-- Any feasible positive plan gives an upper bound on the ambient scaled flat norm.
Feasibility supplies finiteness of the plan. -/
theorem euclidean_scaled_flat_norm_le_partial_transport_coupling_cost
    (hs : IsCompact s) (μ ν : Measure s) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (π : Measure (s × s)) (hπ : IsPartialTransportCoupling μ ν π) {scale : ℝ}
    (hscale : 0 ≤ scale) :
    euclideanScaledFlatNorm scale
      (compactTransportMeasureCurrent μ - compactTransportMeasureCurrent ν) ≤
        ENNReal.ofReal (partialTransportCouplingCost scale μ ν π) := by
  letI : IsFiniteMeasure π := partial_transport_coupling_isFinite hπ
  exact (euclidean_scaled_flat_norm_le_of_decomposition
    (compactTransportPlanFlatDecomposition hs μ ν π hπ)).trans
      (compact_transport_plan_flat_decomposition_cost_le hs μ ν π hπ hscale)

end MathLibrary.GeometricMeasureTheory
