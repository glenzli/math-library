import MathLibrary.ClassicalNumberTheory.PolynomialEvenInverse
import Mathlib.NumberTheory.Real.Irrational

namespace MathLibrary.ClassicalNumberTheory

open Polynomial Finset
open scoped BigOperators Nat

/-- The actual Niven polynomial, with a general endpoint c for the algebraic
calculations (later c=π). -/
noncomputable def nivenEndpointPolynomial (c b : ℝ) (n : ℕ) : ℝ[X] :=
  C (b^n/(n.factorial:ℝ))*X^n*(C c-X)^n

/-- The actual alternating even-derivative polynomial with the textbook's
truncation n. -/
noncomputable def nivenEndpointSum (c b : ℝ) (n : ℕ) : ℝ[X] :=
  polynomialEvenPartial (nivenEndpointPolynomial c b n) n

private theorem niven_degree_bound (c b : ℝ) (n : ℕ) :
    (nivenEndpointPolynomial c b n).natDegree≤2*n := by
  have h1 : (C (b^n/(n.factorial:ℝ))*X^n : ℝ[X]).natDegree ≤ n := by
    exact natDegree_mul_le.trans (by simp)
  have h2 : (C c-X : ℝ[X]).natDegree≤1 := by
    exact (natDegree_sub_le _ _).trans (by simp)
  have h3 : ((C c-X)^n : ℝ[X]).natDegree≤n := by
    simpa using natDegree_pow_le_of_le n h2
  unfold nivenEndpointPolynomial
  exact natDegree_mul_le.trans (by omega)

private theorem niven_ode (c b : ℝ) (n : ℕ) :
    derivative (derivative (nivenEndpointSum c b n))+nivenEndpointSum c b n =
      nivenEndpointPolynomial c b n := by
  unfold nivenEndpointSum
  rw [polynomial_even_partial_spec,
    iterate_derivative_eq_zero (show (nivenEndpointPolynomial c b n).natDegree<2*(n+1) by
      have := niven_degree_bound c b n
      omega),mul_zero,add_zero]

private theorem iter_add (k : ℕ) (P Q : ℝ[X]) :
    (derivative^[k]) (P+Q)=(derivative^[k]) P+(derivative^[k]) Q := by
  induction k with
  | zero => simp
  | succ k ih => simp [Function.iterate_succ_apply',ih,derivative_add]

/-- Exact expansion and even second derivative for n=1.
Math Workspace anchor: h-f5b8928de30ae417 -/
theorem niven_one_algebra (c b : ℝ) :
    nivenEndpointPolynomial c b 1=C (b*c)*X-C b*X^2 ∧
    derivative (derivative (nivenEndpointPolynomial c b 1))=C (-2*b) := by
  have h : nivenEndpointPolynomial c b 1=C (b*c)*X-C b*X^2 := by
    norm_num [nivenEndpointPolynomial,map_mul]
    ring
  refine ⟨h,?_⟩
  change (derivative^[2]) (nivenEndpointPolynomial c b 1)=C (-2*b)
  rw [h,iterate_derivative_sub,iterate_derivative_C_mul,iterate_derivative_C_mul,
    iterate_derivative_X (by decide),iterate_derivative_X_pow_eq_C_mul]
  norm_num [Nat.descFactorial_succ]
  rw [mul_comm]

/-- Exact expansion, second derivative and fourth derivative for n=2.
Math Workspace anchor: h-f5b8928de30ae417 -/
theorem niven_two_algebra (c b : ℝ) :
    nivenEndpointPolynomial c b 2 =
      C (b^2/2)*(C (c^2)*X^2-C (2*c)*X^3+X^4) ∧
    derivative (derivative (nivenEndpointPolynomial c b 2)) =
      C (b^2/2)*(C (2*c^2)-C (12*c)*X+C 12*X^2) ∧
    derivative (derivative (derivative (derivative (nivenEndpointPolynomial c b 2)))) =
      C (12*b^2) := by
  have h : nivenEndpointPolynomial c b 2 =
      C (b^2/2)*(C (c^2)*X^2-C (2*c)*X^3+X^4) := by
    norm_num [nivenEndpointPolynomial,Nat.factorial,map_mul,map_pow,map_ofNat]
    ring
  have h2 : derivative (derivative (nivenEndpointPolynomial c b 2)) =
      C (b^2/2)*(C (2*c^2)-C (12*c)*X+C 12*X^2) := by
    change (derivative^[2]) (nivenEndpointPolynomial c b 2) =
      C (b^2/2)*(C (2*c^2)-C (12*c)*X+C 12*X^2)
    rw [h,iterate_derivative_C_mul,iter_add,iterate_derivative_sub,
      iterate_derivative_C_mul,iterate_derivative_C_mul]
    simp only [iterate_derivative_X_pow_eq_C_mul]
    norm_num [Nat.descFactorial_succ,C_ofNat,map_mul,map_pow]
    exact Or.inl (by ring)
  refine ⟨h,h2,?_⟩
  change (derivative^[4]) (nivenEndpointPolynomial c b 2)=C (12*b^2)
  calc
    _ = C (b^2/2)*C 24 := by
      rw [h,iterate_derivative_C_mul,iter_add,iterate_derivative_sub,
        iterate_derivative_C_mul,iterate_derivative_C_mul,
        iterate_derivative_eq_zero (show ((X:ℝ[X])^2).natDegree<4 by simp),
        iterate_derivative_eq_zero (show ((X:ℝ[X])^3).natDegree<4 by simp),
        iterate_derivative_X_pow_eq_C_mul]
      norm_num [Nat.descFactorial_succ,C_ofNat]
    _ = _ := by rw [←C_mul]; congr 1; ring

private theorem endpoint_sum_one (P : ℝ[X]) :
    polynomialEvenPartial P 1=P-derivative (derivative P) := by
  norm_num [polynomialEvenPartial,sum_range_succ,Function.iterate_succ_apply']
  ring

private theorem endpoint_sum_two (P : ℝ[X]) :
    polynomialEvenPartial P 2=P-derivative (derivative P)+
      derivative (derivative (derivative (derivative P))) := by
  norm_num [polynomialEvenPartial,sum_range_succ,Function.iterate_succ_apply']
  ring

/-- Actual n=1 alternating sum endpoints, for an arbitrary real endpoint c.
Math Workspace anchor: h-f5b8928de30ae417 -/
theorem niven_one_endpoints (c b : ℝ) :
    (nivenEndpointSum c b 1).eval 0=2*b ∧
    (nivenEndpointSum c b 1).eval c=2*b := by
  obtain ⟨h,h2⟩ := niven_one_algebra c b
  rw [nivenEndpointSum,endpoint_sum_one,h2,h]
  simp only [eval_sub,eval_mul,eval_C,eval_X,eval_pow]
  constructor <;> ring

/-- Actual n=2 second/fourth derivatives at zero and both alternating-sum
endpoints before the rational square specialization.
Math Workspace anchor: h-f5b8928de30ae417 -/
theorem niven_two_endpoints (c b : ℝ) :
    (derivative (derivative (nivenEndpointPolynomial c b 2))).eval 0=b^2*c^2 ∧
    (derivative (derivative (derivative (derivative (nivenEndpointPolynomial c b 2))))).eval 0=12*b^2 ∧
    (nivenEndpointSum c b 2).eval 0=12*b^2-b^2*c^2 ∧
    (nivenEndpointSum c b 2).eval c=12*b^2-b^2*c^2 := by
  obtain ⟨h,h2,h4⟩ := niven_two_algebra c b
  rw [nivenEndpointSum,endpoint_sum_two,h4,h2,h]
  simp only [eval_sub,eval_mul,eval_C,eval_X,eval_pow,eval_add]
  refine ⟨?_,True.intro,?_,?_⟩ <;> ring

/-- Actual sine integral of the niven polynomial, with only even-sum
endpoints read by the boundary formula.
Math Workspace anchor: h-f5b8928de30ae417 -/
theorem niven_small_boundary_integral (b : ℝ) (n : ℕ) :
    (∫ x in (0:ℝ)..Real.pi,
      (nivenEndpointPolynomial Real.pi b n).eval x*Real.sin x) =
      (nivenEndpointSum Real.pi b n).eval Real.pi+(nivenEndpointSum Real.pi b n).eval 0 :=
  polynomial_sin_integral_from_inverse _ _ (niven_ode Real.pi b n)

/-- Under precisely the rational-square premise of the textbook, the claimed
n=1,2 endpoint values and real integrals follow, with the exact a,b expressions.
Math Workspace anchor: h-f5b8928de30ae417 -/
theorem niven_small_rational_square {a b : ℕ} (hb : 0<b)
    (h : Real.pi^2=(a:ℝ)/b) :
    (nivenEndpointSum Real.pi b 1).eval 0=2*(b:ℝ) ∧
    (derivative (derivative (nivenEndpointPolynomial Real.pi b 2))).eval 0=(a:ℝ)*b ∧
    (derivative (derivative (derivative (derivative (nivenEndpointPolynomial Real.pi b 2))))).eval 0=12*(b:ℝ)^2 ∧
    (nivenEndpointSum Real.pi b 2).eval 0=12*(b:ℝ)^2-(a:ℝ)*b ∧
    (∫ x in (0:ℝ)..Real.pi,
      (nivenEndpointPolynomial Real.pi b 1).eval x*Real.sin x)=4*(b:ℝ) ∧
    (∫ x in (0:ℝ)..Real.pi,
      (nivenEndpointPolynomial Real.pi b 2).eval x*Real.sin x)=24*(b:ℝ)^2-2*(a:ℝ)*b := by
  have hb0 : (b:ℝ)≠0 := by exact_mod_cast hb.ne'
  have hsub : (b:ℝ)^2*Real.pi^2=(a:ℝ)*b := by
    rw [h]
    field_simp
  obtain ⟨h10,h1c⟩ := niven_one_endpoints Real.pi (b:ℝ)
  obtain ⟨hd2,hd4,h20,h2c⟩ := niven_two_endpoints Real.pi (b:ℝ)
  rw [hsub] at hd2 h20 h2c
  refine ⟨h10,hd2,hd4,h20,?_,?_⟩
  · rw [niven_small_boundary_integral,h10,h1c]
    ring
  · rw [niven_small_boundary_integral,h20,h2c]
    ring

/-- Odd derivative endpoint values do not enter the boundary identity.
Indeed they multiply the actual vanishing sine factors.
Math Workspace anchor: h-f5b8928de30ae417 -/
theorem niven_odd_endpoints_vanish (b : ℝ) (n : ℕ) :
    (nivenEndpointSum Real.pi b n).derivative.eval 0*Real.sin 0=0 ∧
    (nivenEndpointSum Real.pi b n).derivative.eval Real.pi*Real.sin Real.pi=0 := by
  simp

/-- For n=1 the odd derivative at zero is b*c; even when c² is rational,
it need not be integer. For c=√2, b=1 it is actually irrational.
Math Workspace anchor: h-f5b8928de30ae417 -/
theorem niven_odd_derivative_example :
    (Real.sqrt 2)^2=2 ∧ Irrational ((nivenEndpointPolynomial (Real.sqrt 2) 1 1).derivative.eval 0) := by
  obtain ⟨h,_⟩ := niven_one_algebra (Real.sqrt 2) 1
  refine ⟨Real.sq_sqrt (by norm_num),?_⟩
  rw [h]
  simp [derivative_sub,derivative_X,eval_sub,eval_mul,eval_C,eval_X,irrational_sqrt_two]

end MathLibrary.ClassicalNumberTheory
