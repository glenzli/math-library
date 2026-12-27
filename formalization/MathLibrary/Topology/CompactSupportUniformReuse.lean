import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Analysis.Normed.Group.Real

/-!
# Mathlib reuse: boundedness and uniform continuity of compactly supported functions

The two textbook conclusions are already present in Mathlib, even without
properness. These anonymous examples check the full mathematical semantics
without duplicating named theorems.
-/

variable {X : Type*} [MetricSpace X] [ProperSpace X]

-- The exact real-valued textbook conclusion.
example {f : X → ℝ} (hf : Continuous f) (hc : HasCompactSupport f) :
    (∃ C : ℝ, ∀ x, |f x| ≤ C) ∧ UniformContinuous f := by
  exact ⟨by simpa [Real.norm_eq_abs] using hf.bounded_above_of_compact_support hc,
    hc.uniformContinuous_of_continuous hf⟩

-- Unfold uniform continuity into the actual global epsilon-delta estimates.
example {f : X → ℝ} (hf : Continuous f) (hc : HasCompactSupport f) :
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ x y : X, dist x y < δ → |f x - f y| < ε := by
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuous_iff.mp
    (hc.uniformContinuous_of_continuous hf) ε hε
  exact ⟨δ, hδ, fun x y hxy => by simpa [Real.dist_eq] using h hxy⟩

-- The stronger standard result does not require a proper metric.
example {Y : Type*} [MetricSpace Y] {f : Y → ℝ}
    (hf : Continuous f) (hc : HasCompactSupport f) :
    (∃ C : ℝ, ∀ x, |f x| ≤ C) ∧ UniformContinuous f := by
  exact ⟨by simpa [Real.norm_eq_abs] using hf.bounded_above_of_compact_support hc,
    hc.uniformContinuous_of_continuous hf⟩
