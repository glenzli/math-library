import MathLibrary.GeometricMeasureTheory.CompactPartialTransportAttainment.CompactPartialCouplingFeasible
import MathLibrary.GeometricMeasureTheory.CompactPartialTransportAttainment.CompactPartialCouplingContinuousCost

/-! # Attainment of the actual partial transport cost on a compact carrier -/

open MeasureTheory Set

namespace MathLibrary.GeometricMeasureTheory

variable {K : Type*} [MetricSpace K] [MeasurableSpace K] [BorelSpace K] [CompactSpace K]

/-- The actual partial-transport cost on a compact carrier attains its
minimum among Borel measures with the two prescribed marginal bounds. -/
theorem exists_min_partial_transport_coupling (scale : ℝ) (μ ν : FiniteMeasure K) :
    ∃ π : FiniteMeasure (K × K),
      IsPartialTransportCoupling (μ : Measure K) (ν : Measure K) (π : Measure (K × K)) ∧
      ∀ ρ : Measure (K × K), IsPartialTransportCoupling (μ : Measure K) (ν : Measure K) ρ →
        partialTransportCouplingCost scale (μ : Measure K) (ν : Measure K) (π : Measure (K × K)) ≤
          partialTransportCouplingCost scale (μ : Measure K) (ν : Measure K) ρ := by
  let feasible : Set (FiniteMeasure (K × K)) :=
    {π | IsPartialTransportCoupling (μ : Measure K) (ν : Measure K) (π : Measure (K × K))}
  have hCompact : IsCompact feasible := isCompact_partial_transport_couplings μ ν
  have hNonempty : feasible.Nonempty :=
    ⟨0, zero_is_partial_transport_coupling (μ : Measure K) (ν : Measure K)⟩
  obtain ⟨π, hπ, hMin⟩ := hCompact.exists_isMinOn hNonempty
    (continuous_partialTransportCouplingCost scale (μ : Measure K) (ν : Measure K)).continuousOn
  refine ⟨π, hπ, fun ρ hρ => ?_⟩
  have hρFinite : IsFiniteMeasure ρ := partial_transport_coupling_isFinite hρ
  exact hMin (show (⟨ρ, hρFinite⟩ : FiniteMeasure (K × K)) ∈ feasible from hρ)

end MathLibrary.GeometricMeasureTheory
