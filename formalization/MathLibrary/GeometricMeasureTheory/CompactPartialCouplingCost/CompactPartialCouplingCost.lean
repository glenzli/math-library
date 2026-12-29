import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Prod

/-! # The measure-theoretic cost of a partial transport plan -/

open MeasureTheory Set
open scoped ENNReal

namespace MathLibrary.GeometricMeasureTheory

variable {K : Type*} [MetricSpace K] [MeasurableSpace K] [BorelSpace K]

/-- A positive Borel plan on a carrier has both actual marginals dominated by the input measures. -/
def IsPartialTransportCoupling (μ ν : Measure K) (π : Measure (K × K)) : Prop :=
  Measure.map Prod.fst π ≤ μ ∧ Measure.map Prod.snd π ≤ ν

/-- The unmatched mass and integrated transport distance on the actual product carrier.

Math Workspace anchor: h-d513e8aa33eaeb42
-/
noncomputable def partialTransportCouplingCost (scale : ℝ) (μ ν : Measure K) (π : Measure (K × K)) : ℝ :=
  μ.real univ + ν.real univ - 2 * π.real univ +
    scale * ∫ z, dist z.1 z.2 ∂π

omit [MetricSpace K] [BorelSpace K] in
theorem partial_transport_coupling_mass_le_min {μ ν : Measure K} {π : Measure (K × K)}
    (hπ : IsPartialTransportCoupling μ ν π) :
    π univ ≤ min (μ univ) (ν univ) := by
  refine le_min ?_ ?_
  · simpa only [Measure.map_apply measurable_fst MeasurableSet.univ, preimage_univ] using hπ.1 univ
  · simpa only [Measure.map_apply measurable_snd MeasurableSet.univ, preimage_univ] using hπ.2 univ

omit [MetricSpace K] [BorelSpace K] in
theorem partial_transport_coupling_isFinite {μ ν : Measure K} [IsFiniteMeasure μ]
    {π : Measure (K × K)} (hπ : IsPartialTransportCoupling μ ν π) :
    IsFiniteMeasure π :=
  ⟨((partial_transport_coupling_mass_le_min hπ).trans (min_le_left _ _)).trans_lt (measure_lt_top μ univ)⟩

theorem partial_transport_coupling_integrable_dist [CompactSpace K]
    {μ ν : Measure K} [IsFiniteMeasure μ] {π : Measure (K × K)}
    (hπ : IsPartialTransportCoupling μ ν π) : Integrable (fun z => dist z.1 z.2) π := by
  letI : IsFiniteMeasure π := partial_transport_coupling_isFinite hπ
  have hCont : Continuous (fun z : K × K => dist z.1 z.2) := continuous_fst.dist continuous_snd
  simpa only [integrableOn_univ] using
    hCont.continuousOn.integrableOn_compact (μ := π) (isCompact_univ : IsCompact (univ : Set (K × K)))

omit [MetricSpace K] [BorelSpace K] in
theorem zero_is_partial_transport_coupling (μ ν : Measure K) :
    IsPartialTransportCoupling μ ν 0 := by
  simp only [IsPartialTransportCoupling, Measure.map_zero]
  exact ⟨Measure.zero_le _, Measure.zero_le _⟩

omit [BorelSpace K] in
theorem partial_transport_coupling_cost_zero (scale : ℝ) (μ ν : Measure K) :
    partialTransportCouplingCost scale μ ν 0 = μ.real univ + ν.real univ := by
  simp [partialTransportCouplingCost, Measure.real]

end MathLibrary.GeometricMeasureTheory
