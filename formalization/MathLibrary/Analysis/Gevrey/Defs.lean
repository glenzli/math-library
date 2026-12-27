import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace MathLibrary.Analysis

open Set
open scoped ContDiff

/-- A smooth function is locally Gevrey of order `s` when its derivatives admit
one exponential-factorial estimate on each closed subinterval of its domain. -/
def GevreyOn (s : ℝ) (f : ℝ → ℝ) (I : Set ℝ) : Prop :=
  ContDiffOn ℝ ∞ f I ∧
    ∀ ⦃a b : ℝ⦄, Icc a b ⊆ I →
      ∃ C A : ℝ, 0 < C ∧ 0 < A ∧
        ∀ (n : ℕ) (x : ℝ), x ∈ Icc a b → |iteratedDeriv n f x| ≤ C * A ^ n * (n.factorial : ℝ) ^ s

end MathLibrary.Analysis
