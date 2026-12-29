import MathLibrary.GeometricMeasureTheory.CompactPartialCouplingCost.CompactPartialCouplingCost
import Mathlib.MeasureTheory.Measure.FiniteMeasure

/-! # Weak continuity of the existing partial transport cost -/

open MeasureTheory Set
open scoped NNReal Topology

namespace MathLibrary.GeometricMeasureTheory

variable {K : Type*} [MetricSpace K] [MeasurableSpace K] [BorelSpace K] [CompactSpace K]

/-- On a compact metric carrier, the partial transport cost is continuous
on the actual product finite measures with their weak topology. -/
theorem continuous_partialTransportCouplingCost (scale : ℝ) (μ ν : Measure K) :
    Continuous (fun π : FiniteMeasure (K × K) =>
      partialTransportCouplingCost scale μ ν (π : Measure (K × K))) := by
  have hMass : Continuous (fun π : FiniteMeasure (K × K) => (π : Measure (K × K)).real univ) := by
    change Continuous (fun π : FiniteMeasure (K × K) => (π.mass : ℝ))
    exact NNReal.continuous_coe.comp FiniteMeasure.continuous_mass
  let distance : C(K × K, ℝ) := ⟨fun z => dist z.1 z.2, continuous_fst.dist continuous_snd⟩
  have hDistance : Continuous (fun π : FiniteMeasure (K × K) =>
      ∫ z, dist z.1 z.2 ∂(π : Measure (K × K))) :=
    FiniteMeasure.continuous_integral_continuousMap distance
  unfold partialTransportCouplingCost
  exact (continuous_const.sub (continuous_const.mul hMass)).add
    (continuous_const.mul hDistance)

end MathLibrary.GeometricMeasureTheory
