import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

namespace MathLibrary.ClassicalNumberTheory

open Polynomial Finset
open scoped BigOperators

/-- Finite alternating sum of the even derivatives of an actual real polynomial. -/
noncomputable def polynomialEvenPartial (P : ℝ[X]) (J : ℕ) : ℝ[X] :=
  ∑ j ∈ range (J+1), C ((-1:ℝ)^j) * (derivative^[2*j]) P

/-- The explicit finite inverse, including P=0 (whose sum is zero). -/
noncomputable def polynomialEvenInverse (P : ℝ[X]) : ℝ[X] :=
  polynomialEvenPartial P (P.natDegree/2)

private theorem even_derivative_next (P : ℝ[X]) (j : ℕ) :
    derivative (derivative ((derivative^[2*j]) P)) = (derivative^[2*(j+1)]) P := by
  rw [show 2*(j+1)=2*j+1+1 by omega,
    Function.iterate_succ_apply',Function.iterate_succ_apply']

private theorem partial_succ (P : ℝ[X]) (J : ℕ) :
    polynomialEvenPartial P (J+1) =
      polynomialEvenPartial P J + C ((-1:ℝ)^(J+1))*(derivative^[2*(J+1)]) P := by
  unfold polynomialEvenPartial
  rw [sum_range_succ]

/-- The exact telescoping identity including the last residual derivative.
Math Workspace anchor: h-5ddf40a2b0e13f76 -/
theorem polynomial_even_partial_spec (P : ℝ[X]) (J : ℕ) :
    derivative (derivative (polynomialEvenPartial P J)) + polynomialEvenPartial P J =
    P + C ((-1:ℝ)^J)*(derivative^[2*(J+1)]) P := by
  induction J with
  | zero =>
    simp [polynomialEvenPartial,Function.iterate_succ_apply',add_comm]
  | succ J ih =>
    rw [partial_succ,derivative_add,derivative_add,
      derivative_C_mul,derivative_C_mul,even_derivative_next]
    have he : C ((-1:ℝ)^(J+1)) = -C ((-1:ℝ)^J) := by
      rw [pow_succ,mul_neg_one,map_neg]
    calc
      _ = (derivative (derivative (polynomialEvenPartial P J)) + polynomialEvenPartial P J) +
          (C ((-1:ℝ)^(J+1))*(derivative^[2*(J+2)]) P +
           C ((-1:ℝ)^(J+1))*(derivative^[2*(J+1)]) P) := by
        abel
      _ = _ := by
        rw [ih,he]
        ring

/-- The constructed polynomial solves F''+F=P because the remaining derivative
is beyond the actual degree.
Math Workspace anchor: h-5ddf40a2b0e13f76 -/
theorem polynomial_even_inverse_spec (P : ℝ[X]) :
    derivative (derivative (polynomialEvenInverse P)) + polynomialEvenInverse P = P := by
  unfold polynomialEvenInverse
  rw [polynomial_even_partial_spec,
    iterate_derivative_eq_zero (show P.natDegree<2*(P.natDegree/2+1) by omega),
    mul_zero,add_zero]

private theorem homogeneous_polynomial_zero (H : ℝ[X])
    (h : derivative (derivative H)+H=0) : H=0 := by
  by_contra hne
  have hd : (derivative (derivative H)).degree<H.degree :=
    degree_derivative_le.trans_lt (degree_derivative_lt hne)
  have he : derivative (derivative H) = -H := eq_neg_iff_add_eq_zero.mpr h
  rw [he,degree_neg] at hd
  exact (lt_irrefl _) hd

/-- Every actual real polynomial has a unique actual polynomial solution of
the second-order differential equation; no claim of uniqueness among all functions.
Math Workspace anchor: h-5ddf40a2b0e13f76 -/
theorem polynomial_even_inverse_unique (P : ℝ[X]) :
    ∃! F : ℝ[X], derivative (derivative F)+F=P := by
  refine ⟨polynomialEvenInverse P,polynomial_even_inverse_spec P,?_⟩
  intro F hF
  have h : derivative (derivative (F-polynomialEvenInverse P))+(F-polynomialEvenInverse P)=0 := by
    simp only [derivative_sub]
    calc
      _ = (derivative (derivative F)+F) -
          (derivative (derivative (polynomialEvenInverse P))+polynomialEvenInverse P) := by abel
      _ = 0 := by rw [hF,polynomial_even_inverse_spec,sub_self]
  exact sub_eq_zero.mp (homogeneous_polynomial_zero _ h)

/-- The actual polynomial solution at P=0 is zero, and the degree formula
specializes to precisely x²−2 at P=x².
Math Workspace anchor: h-5ddf40a2b0e13f76 -/
theorem polynomial_even_inverse_examples :
    polynomialEvenInverse (0:ℝ[X])=0 ∧
    polynomialEvenInverse (X^2:ℝ[X])=X^2-C 2 := by
  constructor
  · exact homogeneous_polynomial_zero _ (polynomial_even_inverse_spec 0)
  · have h : derivative (derivative ((X:ℝ[X])^2-C 2))+(X:ℝ[X])^2-C 2=X^2 := by
      simp only [derivative_sub,derivative_X_sq,derivative_C,sub_zero,
        derivative_C_mul,derivative_X,mul_one]
      ring
    have h' : derivative (derivative ((X:ℝ[X])^2-C 2))+((X:ℝ[X])^2-C 2)=X^2 := by
      rw [← add_sub_assoc]
      exact h
    obtain ⟨F,hF,hu⟩ := polynomial_even_inverse_unique (X^2:ℝ[X])
    exact (hu _ (polynomial_even_inverse_spec _)).trans (hu _ h').symm

/-- Actual integration of an arbitrary real polynomial times sin on [0,π].
The boundary antiderivative is F' sin − F cos, and only the F endpoints
survive; the derivative endpoints are not used.
Math Workspace anchor: h-5ddf40a2b0e13f76 -/
theorem polynomial_sin_integral_from_inverse (P F : ℝ[X])
    (hF : derivative (derivative F)+F=P) :
    (∫ x in (0:ℝ)..Real.pi, P.eval x*Real.sin x)=F.eval Real.pi+F.eval 0 := by
  let A (x : ℝ) := F.derivative.eval x*Real.sin x-F.eval x*Real.cos x
  have hderiv : ∀ x : ℝ, HasDerivAt A (P.eval x*Real.sin x) x := by
    intro x
    have h := ((F.derivative.hasDerivAt x).mul (Real.hasDerivAt_sin x)).sub
      ((F.hasDerivAt x).mul (Real.hasDerivAt_cos x))
    have he : F.derivative.derivative.eval x+F.eval x=P.eval x := by
      rw [← eval_add,hF]
    convert h using 1
    rw [← he]
    ring
  have hcont : Continuous (fun x : ℝ => P.eval x) := continuous_iff_continuousAt.mpr (fun x => (P.hasDerivAt x).continuousAt)
  have hint : IntervalIntegrable (fun x : ℝ => P.eval x*Real.sin x)
      MeasureTheory.volume 0 Real.pi := (hcont.mul Real.continuous_sin).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hderiv x) hint]
  simp [A,Real.sin_pi,Real.cos_pi,Real.sin_zero,Real.cos_zero]

/-- Evaluation requested by the worked solution.
Math Workspace anchor: h-5ddf40a2b0e13f76 -/
theorem polynomial_x_sq_sin_integral :
    (∫ x in (0:ℝ)..Real.pi, x^2*Real.sin x)=Real.pi^2-4 := by
  have h := polynomial_sin_integral_from_inverse (X^2:ℝ[X]) (polynomialEvenInverse (X^2:ℝ[X]))
    (polynomial_even_inverse_spec _)
  rw [polynomial_even_inverse_examples.2] at h
  simp only [eval_pow,eval_X,eval_sub,eval_C] at h
  calc
    _ = Real.pi^2-2+(0:ℝ)^2-2 := by rw [h]; ring
    _ = _ := by ring

end MathLibrary.ClassicalNumberTheory
