import MathLibrary.Analysis.Gevrey.GevreyFlatCutoffDefinition

namespace MathLibrary.Analysis

/-- The compactly supported Gevrey bump with exponent `p`. -/
noncomputable def gevreyBump (p x : ℝ) : ℝ :=
  gevreyFlatCutoff p x * gevreyFlatCutoff p (1 - x)

end MathLibrary.Analysis
