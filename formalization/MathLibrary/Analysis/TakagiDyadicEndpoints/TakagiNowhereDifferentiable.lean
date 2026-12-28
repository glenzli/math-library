import MathLibrary.Analysis.TakagiDyadicEndpoints.TakagiDyadicEndpoints
import MathLibrary.Analysis.TakagiNondyadicSecants.TakagiNondyadic

namespace MathLibrary.Analysis

open Set

/-- The Takagi function has no finite derivative on the unit interval, with the
derivative understood within the interval at both endpoints.

Math Workspace anchor: h-ff1bd9da11c9d5fe
-/
theorem not_differentiableWithinAt_takagi_unit {x : ℝ} (hx : x ∈ Icc 0 1) :
    ¬ DifferentiableWithinAt ℝ takagi (Icc 0 1) x := by
  by_cases h : ∃ n k : ℕ, x = dyadicNode n k
  · obtain ⟨n, k, rfl⟩ := h
    have hx' : ((k : ℤ) : ℝ) / (2 : ℝ) ^ n ∈ Icc 0 1 := by
      simpa only [Int.cast_natCast, dyadicNode] using hx
    simpa only [Int.cast_natCast, dyadicNode] using
      not_differentiableWithinAt_takagi_dyadic (k : ℤ) n hx'
  · have hNo (n k : ℕ) : x ≠ dyadicNode n k := fun e => h ⟨n, k, e⟩
    have hZero : x ≠ 0 := by simpa only [dyadicNode_zero] using hNo 0 0
    have hOne : x ≠ 1 := by simpa [dyadicNode] using hNo 0 1
    exact not_differentiableWithinAt_takagi_of_not_dyadic
      ⟨lt_of_le_of_ne hx.1 hZero.symm, lt_of_le_of_ne hx.2 hOne⟩ hNo

end MathLibrary.Analysis
