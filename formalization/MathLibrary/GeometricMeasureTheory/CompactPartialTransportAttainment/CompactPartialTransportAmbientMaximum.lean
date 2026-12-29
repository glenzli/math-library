import MathLibrary.GeometricMeasureTheory.CompactPartialTransportAttainment.CompactPartialTransportTestExtension
import MathLibrary.GeometricMeasureTheory.CompactPartialTransportAttainment.CompactPartialTransportTestMaximum

/-! # Attainment by bounded Lipschitz functions on the ambient space -/

open BoundedContinuousFunction MeasureTheory Set
open scoped NNReal

namespace MathLibrary.GeometricMeasureTheory

/-- The difference of the two integrals over a compact carrier attains its
maximum among actual ambient bounded Lipschitz functions. -/
theorem exists_max_ambient_partial_transport_test {X : Type*} [MetricSpace X]
    {s : Set X} [MeasurableSpace s] [BorelSpace s] (hs : IsCompact s)
    (L : ℝ≥0) (μ ν : FiniteMeasure s) :
    ∃ g : X → ℝ, LipschitzWith L g ∧ (∀ x, |g x| ≤ 1) ∧
      ∀ h : X → ℝ, LipschitzWith L h → (∀ x, |h x| ≤ 1) →
        ((∫ x : s, h x ∂(μ : Measure s)) - (∫ x : s, h x ∂(ν : Measure s))) ≤
        ((∫ x : s, g x ∂(μ : Measure s)) - (∫ x : s, g x ∂(ν : Measure s))) := by
  letI : CompactSpace s := isCompact_iff_compactSpace.mp hs
  obtain ⟨f, hf, hmax⟩ := exists_max_partial_transport_test L μ ν
  obtain ⟨g, hg, hgBound, hAgree⟩ := exists_bounded_lipschitz_extension hf.2 hf.1
  refine ⟨g, hg, hgBound, ?_⟩
  intro h hh hhBound
  let test : s →ᵇ ℝ := mkOfCompact ⟨fun x : s => h x, hh.continuous.comp continuous_subtype_val⟩
  have htest : test ∈ partialTransportTests s L := by
    refine ⟨fun x => hhBound x, ?_⟩
    simpa only [mul_one] using hh.comp (LipschitzWith.subtype_val s)
  have hμ : (∫ x : s, g x ∂(μ : Measure s)) = ∫ x, f x ∂(μ : Measure s) :=
    integral_congr_ae (Filter.Eventually.of_forall hAgree)
  have hν : (∫ x : s, g x ∂(ν : Measure s)) = ∫ x, f x ∂(ν : Measure s) :=
    integral_congr_ae (Filter.Eventually.of_forall hAgree)
  rw [hμ, hν]
  exact hmax test htest

end MathLibrary.GeometricMeasureTheory
