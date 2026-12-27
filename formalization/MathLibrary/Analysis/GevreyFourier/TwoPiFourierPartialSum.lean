import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Tactic.Positivity

namespace MathLibrary.Analysis

/-- The normalized Fourier sum through the positive and negative frequencies
of magnitude at most `N` for a function of period `2π`. -/
noncomputable def twoPiFourierPartialSum (f : ℝ → ℂ) (N : ℕ) (x : ℝ) : ℂ :=
  ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
    fourierCoeffOn (by positivity : (0 : ℝ) < 2 * Real.pi) f k * Complex.exp (Complex.I * (k : ℂ) * (x : ℂ))

end MathLibrary.Analysis
