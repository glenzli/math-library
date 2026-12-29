import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-! # Closed-interval FTC for Lipschitz tests in the cumulative formula -/

noncomputable section

open MeasureTheory Set
open scoped NNReal

namespace MathLibrary.GeometricMeasureTheory

/-- The actual derivative of a Lipschitz real function is integrable on the
closed containing interval. Its integral from any point of that interval to
the right endpoint recovers the function difference, including singleton
intervals. -/
theorem lipschitz_real_interval_derivative_ftc {φ : ℝ → ℝ} {K : ℝ≥0}
    (hφ : LipschitzWith K φ) {a b : ℝ} (hab : a ≤ b) :
    IntegrableOn (deriv φ) (Icc a b) ∧
      ∀ x ∈ Icc a b, (∫ t in Icc x b, deriv φ t) = φ b - φ x := by
  have hAC (x y : ℝ) : AbsolutelyContinuousOnInterval φ x y :=
    (hφ.lipschitzOnWith : LipschitzOnWith K φ (uIcc x y)).absolutelyContinuousOnInterval
  refine ⟨(intervalIntegrable_iff_integrableOn_Icc_of_le hab).mp
    (hAC a b).intervalIntegrable_deriv, ?_⟩
  intro x hx
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hx.2]
  exact (hAC x b).integral_deriv_eq_sub

end MathLibrary.GeometricMeasureTheory
