import MathLibrary.GeometricMeasureTheory.CompactPartialCouplingCost.CompactPartialCouplingCost
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.Sub

/-! # Weak compactness of the actual partial transport plans -/

open MeasureTheory Set
open scoped ENNReal

namespace MathLibrary.GeometricMeasureTheory

variable {K : Type*} [MetricSpace K] [MeasurableSpace K] [BorelSpace K] [CompactSpace K]

private theorem isCompact_finiteMeasures_dominated_by (μ : FiniteMeasure K) :
    IsCompact {ξ : FiniteMeasure K | (ξ : Measure K) ≤ (μ : Measure K)} := by
  let B := {ξ : FiniteMeasure K | ξ.mass ≤ μ.mass}
  let D := {p : FiniteMeasure K × FiniteMeasure K | p.2 + p.1 = μ}
  have hB : IsCompact B := isCompact_setOf_finiteMeasure_le_of_compactSpace K μ.mass
  have hD : IsClosed D := isClosed_eq (continuous_snd.add continuous_fst) continuous_const
  have hMass {ξ : FiniteMeasure K} (h : (ξ : Measure K) ≤ (μ : Measure K)) :
      ξ.mass ≤ μ.mass := by
    apply ENNReal.coe_le_coe.mp
    simpa only [FiniteMeasure.ennreal_mass] using h univ
  have hImage : Prod.fst '' ((B ×ˢ B) ∩ D) =
      {ξ : FiniteMeasure K | (ξ : Measure K) ≤ (μ : Measure K)} := by
    ext ξ
    constructor
    · rintro ⟨⟨ξ, ρ⟩, h, rfl⟩
      have hSum : (ρ : Measure K) + (ξ : Measure K) = (μ : Measure K) :=
        congrArg FiniteMeasure.toMeasure (show ρ + ξ = μ from h.2)
      change (ξ : Measure K) ≤ (μ : Measure K)
      rw [← hSum]
      exact Measure.le_add_left le_rfl
    · intro hξ
      let ρ : FiniteMeasure K := ⟨(μ : Measure K) - (ξ : Measure K), inferInstance⟩
      have hρ : (ρ : Measure K) ≤ (μ : Measure K) := Measure.sub_le
      refine ⟨(ξ, ρ), ⟨⟨hMass hξ, hMass hρ⟩, ?_⟩, rfl⟩
      change ρ + ξ = μ
      apply FiniteMeasure.toMeasure_injective
      exact Measure.sub_add_cancel_of_le hξ
  rw [← hImage]
  exact ((hB.prod hB).inter_right hD).image continuous_fst

/-- The actual plans with both marginals dominated by the prescribed finite
measures form a compact set in the weak topology of finite measures. -/
theorem isCompact_partial_transport_couplings (μ ν : FiniteMeasure K) :
    IsCompact {π : FiniteMeasure (K × K) |
      IsPartialTransportCoupling (μ : Measure K) (ν : Measure K) (π : Measure (K × K))} := by
  let B := {π : FiniteMeasure (K × K) | π.mass ≤ min μ.mass ν.mass}
  let L := {π : FiniteMeasure (K × K) | (π.map Prod.fst : Measure K) ≤ (μ : Measure K)}
  let R := {π : FiniteMeasure (K × K) | (π.map Prod.snd : Measure K) ≤ (ν : Measure K)}
  have hB : IsCompact B := isCompact_setOf_finiteMeasure_le_of_compactSpace (K × K)
    (min μ.mass ν.mass)
  have hL : IsClosed L :=
    (isCompact_finiteMeasures_dominated_by μ).isClosed.preimage
      (FiniteMeasure.continuous_map continuous_fst)
  have hR : IsClosed R :=
    (isCompact_finiteMeasures_dominated_by ν).isClosed.preimage
      (FiniteMeasure.continuous_map continuous_snd)
  have hEq : {π : FiniteMeasure (K × K) |
      IsPartialTransportCoupling (μ : Measure K) (ν : Measure K) (π : Measure (K × K))} =
      B ∩ (L ∩ R) := by
    ext π
    constructor
    · intro hπ
      refine ⟨ENNReal.coe_le_coe.mp ?_, hπ⟩
      simpa only [ENNReal.coe_min, FiniteMeasure.ennreal_mass] using
        partial_transport_coupling_mass_le_min hπ
    · exact fun h => h.2
  rw [hEq]
  exact hB.inter_right (hL.inter hR)

end MathLibrary.GeometricMeasureTheory
