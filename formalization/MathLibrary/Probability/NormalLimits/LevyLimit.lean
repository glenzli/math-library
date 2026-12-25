import MathLibrary.Probability.WeakConvergence.CdfLimits
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.Prokhorov

open Filter MeasureTheory Set
open scoped Topology

namespace MathLibrary.Probability.NormalLimits

open MathLibrary.Probability.WeakConvergence

/-- A pointwise characteristic-function limit continuous at zero belongs to a unique real
probability law. Tightness supplies existence, then the known-target Lévy theorem gives convergence. -/
theorem levy_characteristic_limit {laws : ℕ → ProbabilityMeasure ℝ} {f : ℝ → ℂ}
    (h0 : ContinuousAt f 0)
    (h : ∀ t : ℝ, Tendsto (fun n => charFun (laws n : Measure ℝ) t) atTop (𝓝 (f t))) :
    ∃ law : ProbabilityMeasure ℝ, charFun (law : Measure ℝ) = f ∧
      CdfConverges laws atTop law ∧
      ∀ other : ProbabilityMeasure ℝ, charFun (other : Measure ℝ) = f → other = law := by
  have hT := isTightMeasureSet_of_tendsto_charFun h0 h
  have hTight : IsTightMeasureSet {((μ : ProbabilityMeasure ℝ) : Measure ℝ) | μ ∈ range laws} := by
    have hSet :
        {((μ : ProbabilityMeasure ℝ) : Measure ℝ) | μ ∈ range laws} =
          range (fun n => (laws n : Measure ℝ)) := by
      ext μ
      constructor
      · rintro ⟨ν,⟨n,rfl⟩,rfl⟩
        exact ⟨n,rfl⟩
      · rintro ⟨n,rfl⟩
        exact ⟨laws n,mem_range_self n,rfl⟩
    rwa [hSet]
  have hCompact := isCompact_closure_of_isTightMeasureSet hTight
  obtain ⟨law,_,k,hk,hWeak⟩ := hCompact.tendsto_subseq (fun n => subset_closure (mem_range_self n))
  have hChar : charFun (law : Measure ℝ) = f := by
    funext t
    exact tendsto_nhds_unique (ProbabilityMeasure.tendsto_iff_tendsto_charFun.mp hWeak t)
      ((h t).comp hk.tendsto_atTop)
  refine ⟨law,hChar,cdfConverges_of_weak (ProbabilityMeasure.tendsto_of_tendsto_charFun ?_),?_⟩
  · intro t
    simpa only [hChar] using h t
  · intro other ho
    apply ProbabilityMeasure.toMeasure_injective
    exact Measure.ext_of_charFun (ho.trans hChar.symm)

end MathLibrary.Probability.NormalLimits
