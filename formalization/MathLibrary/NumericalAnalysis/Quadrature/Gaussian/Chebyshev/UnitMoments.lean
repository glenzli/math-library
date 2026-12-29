import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Orthogonality
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # Unit-weight moments of Chebyshev polynomials -/

open Polynomial Polynomial.Chebyshev Real intervalIntegral MeasureTheory

namespace MathLibrary.NumericalAnalysis.Quadrature.Gaussian

noncomputable section

/-- Math Workspace anchor: h-1c0933211a10e202
The cosine substitution for the actual unweighted integral retains its sine Jacobian. -/
theorem chebyshev_unit_integral_cos (k : ℕ) :
    (∫ x in (-1 : ℝ)..1, (T ℝ (k : ℤ)).eval x) =
      ∫ θ in (0 : ℝ)..π, cos ((k : ℝ) * θ) * sin θ := by
  have substitution := integral_comp_mul_deriv
    (a := (0 : ℝ)) (b := π) (f := cos) (f' := fun θ => -sin θ)
    (g := (T ℝ (k : ℤ)).eval) (fun θ _ => hasDerivAt_cos θ)
    continuous_sin.neg.continuousOn (T ℝ (k : ℤ)).continuous
  simp only [Function.comp_apply, T_real_cos, Int.cast_natCast, mul_neg, intervalIntegral.integral_neg,
    cos_zero, cos_pi] at substitution
  rw [integral_symm (a := (-1 : ℝ)) (b := 1)] at substitution
  exact (neg_injective substitution).symm

private theorem integral_sin_frequency {c : ℝ} (nonzero : c ≠ 0) :
    (∫ θ in (0 : ℝ)..π, sin (c * θ)) = (1 - cos (c * π)) / c := by
  rw [integral_comp_mul_left sin nonzero, mul_zero, integral_sin, cos_zero, smul_eq_mul,
    div_eq_inv_mul]

private theorem chebyshev_cos_sin_odd {k : ℕ} (parity : Odd k) :
    (∫ θ in (0 : ℝ)..π, cos ((k : ℝ) * θ) * sin θ) = 0 := by
  let term := fun θ : ℝ => cos ((k : ℝ) * θ) * sin θ
  have reflect (θ : ℝ) : term (π - θ) = -term θ := by
    simp only [term, mul_sub, cos_nat_mul_pi_sub, sin_pi_sub, parity.neg_one_pow, neg_mul, one_mul]
  have reversed := integral_comp_sub_left (a := (0 : ℝ)) (b := π) term π
  simp_rw [reflect, sub_self, sub_zero, intervalIntegral.integral_neg] at reversed
  linarith

private theorem chebyshev_cos_sin_even {k : ℕ} (parity : Even k) :
    (∫ θ in (0 : ℝ)..π, cos ((k : ℝ) * θ) * sin θ) = 2 / (1 - (k : ℝ) ^ 2) := by
  have not_one : k ≠ 1 := fun h => by simp [h] at parity
  have plus_ne : 1 + (k : ℝ) ≠ 0 := by positivity
  have minus_ne : 1 - (k : ℝ) ≠ 0 := sub_ne_zero.mpr
    (fun h => not_one (by exact_mod_cast h.symm))
  have plus_cos : cos ((1 + (k : ℝ)) * π) = -1 := by
    rw [add_mul, one_mul, add_comm, cos_add_pi, cos_nat_mul_pi, parity.neg_one_pow]
  have minus_cos : cos ((1 - (k : ℝ)) * π) = -1 := by
    rw [sub_mul, one_mul, sub_eq_add_neg, add_comm, cos_add_pi, cos_neg, cos_nat_mul_pi,
      parity.neg_one_pow]
  have factor (θ : ℝ) :
      cos ((k : ℝ) * θ) * sin θ =
        (sin ((1 + (k : ℝ)) * θ) + sin ((1 - (k : ℝ)) * θ)) / 2 := by
    rw [add_mul, sub_mul, one_mul, sin_add, sin_sub]
    ring
  simp_rw [factor]
  rw [intervalIntegral.integral_div, intervalIntegral.integral_add
    (by apply Continuous.intervalIntegrable; fun_prop)
    (by apply Continuous.intervalIntegrable; fun_prop),
    integral_sin_frequency plus_ne, integral_sin_frequency minus_ne, plus_cos, minus_cos]
  have denom : 1 - (k : ℝ) ^ 2 ≠ 0 := by
    rw [show 1 - (k : ℝ) ^ 2 = (1 + (k : ℝ)) * (1 - (k : ℝ)) by ring]
    exact mul_ne_zero plus_ne minus_ne
  field_simp [plus_ne, minus_ne, denom]
  ring

/-- Math Workspace anchor: h-bdf0d8d8670d53e7
The closed form for all degrees, including zero. -/
theorem chebyshev_unit_integral (k : ℕ) :
    (∫ x in (-1 : ℝ)..1, (T ℝ (k : ℤ)).eval x) =
      if Even k then 2 / (1 - (k : ℝ) ^ 2) else 0 := by
  rw [chebyshev_unit_integral_cos]
  split_ifs with even
  · exact chebyshev_cos_sin_even even
  · exact chebyshev_cos_sin_odd (Nat.not_even_iff_odd.mp even)

/-- Math Workspace anchor: h-bdf0d8d8670d53e7
The Chebyshev density removes the Jacobian, and every nonconstant mode then integrates to zero. -/
theorem chebyshev_weighted_integral_cos_and_zero {k : ℕ} (positive : 0 < k) :
    (∫ x in (-1 : ℝ)..1, (T ℝ (k : ℤ)).eval x * (Real.sqrt (1 - x ^ 2))⁻¹) =
      (∫ θ in (0 : ℝ)..π, cos ((k : ℝ) * θ)) ∧
    (∫ x in (-1 : ℝ)..1, (T ℝ (k : ℤ)).eval x * (Real.sqrt (1 - x ^ 2))⁻¹) = 0 := by
  have weighted := integral_measureT (T ℝ (k : ℤ)).eval
  simp only [Real.sqrt_inv] at weighted
  rw [← weighted]
  constructor
  · rw [integral_measureT_eq_integral_cos]
    simp_rw [T_real_cos, Int.cast_natCast]
  · exact integral_eval_T_real_measureT_of_ne_zero (Nat.cast_ne_zero.mpr positive.ne')

end

end MathLibrary.NumericalAnalysis.Quadrature.Gaussian
