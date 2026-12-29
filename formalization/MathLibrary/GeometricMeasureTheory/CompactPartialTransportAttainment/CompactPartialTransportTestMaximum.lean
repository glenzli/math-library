import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.MetricSpace.Equicontinuity
import Mathlib.Topology.MetricSpace.Lipschitz

/-! # Attainment by actual bounded Lipschitz transport tests -/

open BoundedContinuousFunction Filter MeasureTheory Set
open scoped NNReal Topology

noncomputable section

namespace MathLibrary.GeometricMeasureTheory

variable {K : Type*} [MetricSpace K]

/-- Bounded Lipschitz test functions on the actual compact carrier. -/
def partialTransportTests (K : Type*) [MetricSpace K] (L : ℝ≥0) : Set (K →ᵇ ℝ) :=
  {f | (∀ x, |f x| ≤ 1) ∧ LipschitzWith L f}

/-- The transport test family is compact in the uniform norm. -/
theorem isCompact_partialTransportTests [CompactSpace K] (L : ℝ≥0) :
    IsCompact (partialTransportTests K L) := by
  have hclosed : IsClosed (partialTransportTests K L) := by
    have hdis :
        partialTransportTests K L =
          (⋂ x : K, {f : K →ᵇ ℝ | |f x| ≤ 1}) ∩
            ⋂ (x : K) (y : K), {f : K →ᵇ ℝ | dist (f x) (f y) ≤ (L : ℝ) * dist x y} := by
      ext f
      simp only [partialTransportTests, mem_inter_iff, mem_iInter, mem_setOf_eq,
        lipschitzWith_iff_dist_le_mul]
    rw [hdis]
    refine (isClosed_iInter fun x => isClosed_le (continuous_abs.comp (continuous_eval_const x))
      continuous_const).inter (isClosed_iInter fun x => isClosed_iInter fun y => ?_)
    exact isClosed_le ((continuous_eval_const x).dist (continuous_eval_const y)) continuous_const
  apply arzela_ascoli₂ (Icc (-1 : ℝ) 1) isCompact_Icc (partialTransportTests K L) hclosed
  · intro f x hf
    exact abs_le.mp (hf.1 x)
  · refine Metric.equicontinuous_of_continuity_modulus (fun t : ℝ => (L : ℝ) * t) ?_ _ ?_
    · have h : Tendsto (fun t : ℝ => (L : ℝ) * t) (𝓝 0) (𝓝 ((L : ℝ) * 0)) :=
        tendsto_const_nhds.mul tendsto_id
      simpa using h
    · rintro x y ⟨f, hf⟩
      exact hf.2.dist_le_mul x y

variable [MeasurableSpace K] [BorelSpace K]

private theorem continuous_bounded_test_integral
    (μ : Measure K) [IsFiniteMeasure μ] :
    Continuous (fun f : K →ᵇ ℝ => ∫ x, f x ∂μ) := by
  have hcont : Continuous (fun f : K →ᵇ ℝ =>
      L1.integralCLM ((BoundedContinuousFunction.toLp 1 μ ℝ) f)) :=
    (L1.integralCLM.comp (BoundedContinuousFunction.toLp 1 μ ℝ)).continuous
  convert hcont using 1
  funext f
  rw [← L1.integral_eq, L1.integral_eq_integral]
  exact integral_congr_ae (BoundedContinuousFunction.coeFn_toLp 1 μ ℝ f).symm

/-- The true signed test integral attains its maximum among bounded
Lipschitz tests on the compact carrier. -/
theorem exists_max_partial_transport_test [CompactSpace K] (L : ℝ≥0) (μ ν : FiniteMeasure K) :
    ∃ f ∈ partialTransportTests K L, ∀ g ∈ partialTransportTests K L,
      (∫ x, g x ∂(μ : Measure K)) - (∫ x, g x ∂(ν : Measure K)) ≤
        (∫ x, f x ∂(μ : Measure K)) - (∫ x, f x ∂(ν : Measure K)) := by
  have hne : (partialTransportTests K L).Nonempty := by
    refine ⟨0, ?_, ?_⟩
    · simp
    · exact LipschitzWith.const' (α := K) (0 : ℝ)
  have hc := (continuous_bounded_test_integral (μ : Measure K)).sub
    (continuous_bounded_test_integral (ν : Measure K))
  exact (isCompact_partialTransportTests L).exists_isMaxOn hne hc.continuousOn

end MathLibrary.GeometricMeasureTheory
