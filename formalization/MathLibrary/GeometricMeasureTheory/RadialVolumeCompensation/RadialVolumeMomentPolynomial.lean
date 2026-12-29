import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Data.Nat.Choose.Cast

namespace MathLibrary.GeometricMeasureTheory

open scoped BigOperators

/-- The finite moment expansion of the normalized radial volume constraint. -/
noncomputable def radialVolumeMomentPolynomial (d : ℕ) (moment : ℕ → ℝ) (z : ℝ × ℝ) : ℝ :=
  (∑ k ∈ Finset.range (d + 1), (d.choose k : ℝ) * (1 + z.2) ^ (d - k) * z.1 ^ k * moment k) - 1

/-- At zero radial variation only the zeroth moment contributes. -/
theorem radialVolumeMomentPolynomial_zero_left (d : ℕ) (moment : ℕ → ℝ) (hm0 : moment 0 = 1) (c : ℝ) :
    radialVolumeMomentPolynomial d moment (0, c) = (1 + c) ^ d - 1 := by
  unfold radialVolumeMomentPolynomial
  rw [Finset.sum_eq_single 0]
  · simp [hm0]
  · intro k _ hk
    simp [zero_pow hk]
  · simp

/-- The vertical derivative of the moment constraint at the origin equals the dimension. -/
theorem radialVolumeMomentPolynomial_vertical_hasDerivAt (d : ℕ) (moment : ℕ → ℝ) (hm0 : moment 0 = 1) :
    HasDerivAt (fun c : ℝ => radialVolumeMomentPolynomial d moment (0, c)) (d : ℝ) 0 := by
  have hA : HasDerivAt (fun c : ℝ => 1 + c) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add 1
  have h := (hA.fun_pow d).sub_const 1
  simpa only [radialVolumeMomentPolynomial_zero_left d moment hm0, id_eq, add_zero, one_pow, mul_one] using h

end MathLibrary.GeometricMeasureTheory
