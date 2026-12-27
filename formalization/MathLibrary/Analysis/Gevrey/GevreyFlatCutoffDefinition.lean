import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace MathLibrary.Analysis

/-- The one-sided flat cutoff of exponent `p`. -/
noncomputable def gevreyFlatCutoff (p x : ℝ) : ℝ :=
  if 0 < x then Real.exp (-(x ^ (-p))) else 0

end MathLibrary.Analysis
