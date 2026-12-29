import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.Prokhorov

namespace MathLibrary.GeometricMeasureTheory

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology

/-- On a compact subspace a sequence of probabilities with eventual
closed-ball bounds at every fixed radius has a weak cluster point with
the same bounds. Open balls and a decreasing radius remove the need
to assume that the boundary of a ball has zero mass.

Math Workspace anchor: h-4d74a853257db385
-/
theorem exists_probabilityMeasure_with_eventual_closedBallGrowth
    {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] {E : Set X} (hE : IsCompact E)
    (μ : ℕ → ProbabilityMeasure E) {C s : ℝ} (hs : 0 ≤ s)
    (hGrowth : ∀ (x : X) (r : ℝ), 0 < r →
      ∀ᶠ n in atTop, (μ n : Measure E) (Subtype.val ⁻¹' closedBall x r) ≤
        ENNReal.ofReal (C*r^s)) :
    ∃ ν : ProbabilityMeasure E, ∀ (x : X) (r : ℝ), 0 < r →
      (ν : Measure E) (Subtype.val ⁻¹' closedBall x r) ≤ ENNReal.ofReal (C*r^s) := by
  letI : CompactSpace E := isCompact_iff_compactSpace.mp hE
  obtain ⟨ν, φ, hφ, hConverges⟩ := CompactSpace.tendsto_subseq μ
  have hOpen (x : X) (r : ℝ) (hr : 0 < r) :
      (ν : Measure E) (Subtype.val ⁻¹' ball x r) ≤ ENNReal.ofReal (C*r^s) := by
    have hPreimageOpen : IsOpen (Subtype.val ⁻¹' ball x r : Set E) :=
      isOpen_ball.preimage continuous_subtype_val
    apply (ProbabilityMeasure.le_liminf_measure_open_of_tendsto hConverges hPreimageOpen).trans
    apply liminf_le_of_frequently_le'
    apply Eventually.frequently
    filter_upwards [hφ.tendsto_atTop.eventually (hGrowth x r hr)] with n hn
    exact (measure_mono (preimage_mono ball_subset_closedBall)).trans hn
  refine ⟨ν, fun x r hr => ?_⟩
  have hContinuous : Continuous (fun t : ℝ => ENNReal.ofReal (C*t^s)) :=
    ENNReal.continuous_ofReal.comp (continuous_const.mul (Real.continuous_rpow_const hs))
  apply ge_of_tendsto (hContinuous.continuousWithinAt : Tendsto _ (𝓝[>] r) _)
  filter_upwards [self_mem_nhdsWithin (a := r) (s := Ioi r)] with t ht
  exact (measure_mono (preimage_mono (closedBall_subset_ball ht))).trans
    (hOpen x t (hr.trans ht))

end MathLibrary.GeometricMeasureTheory
