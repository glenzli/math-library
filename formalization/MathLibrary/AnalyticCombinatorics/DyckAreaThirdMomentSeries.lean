import MathLibrary.AnalyticCombinatorics.DyckAreaSecondMomentSeries
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.RingTheory.PowerSeries.Derivative

namespace MathLibrary.AnalyticCombinatorics
open Finset PowerSeries
open scoped BigOperators
noncomputable section
local notation "PS" => PowerSeries ℚ
local notation "x" => (PowerSeries.X : PS)
local notation "dX" => PowerSeries.derivative ℚ
local notation "C₀" => binaryTreeOGF
local notation "S" => dyckAreaS
local notation "T" => dyckAreaCentralSeries
local notation "M" => dyckAreaMomentSeries
local notation "Q" => dyckAreaFactorialTwoSeries

/-- Third falling-factorial total of the actual finite Dyck area sample.
Natural subtraction is correct also when the area is zero, one, or two. Math Workspace anchor: h-6e0efab5cd0e7729 -/
def dyckAreaFactorialThreeTotal (n:ℕ) : ℕ :=
  ∑ p:DyckAreaSized n,dyckPathReducedArea p.val*
    (dyckPathReducedArea p.val-1)*(dyckPathReducedArea p.val-2)

/-- The actual third formal derivative at one reads exactly the true falling factorial. Math Workspace anchor: h-6e0efab5cd0e7729 -/
theorem dyckAreaFactorialThreeTotal_derivative (n:ℕ) :
    (Polynomial.derivative (Polynomial.derivative (Polynomial.derivative (dyckAreaPolynomial n)))).eval 1=
      dyckAreaFactorialThreeTotal n := by
  classical
  unfold dyckAreaPolynomial dyckAreaWeight dyckAreaFactorialThreeTotal
  rw [map_sum,map_sum,map_sum,Polynomial.eval_finset_sum]
  apply Finset.sum_congr rfl
  intro p _
  simp [Polynomial.derivative_mul,Polynomial.derivative_X_pow,Polynomial.eval_mul,
    Nat.sub_sub]
  ring

/-- Math Workspace anchor: h-6e0efab5cd0e7729 -/
theorem dyckAreaFactorialThreeTotal_zero : dyckAreaFactorialThreeTotal 0=0 := by
  rw [←dyckAreaFactorialThreeTotal_derivative,dyckAreaPolynomial,dyckAreaWeight_zero]
  simp

/-- Actual third derivative of the finite Carlitz–Riordan recurrence. All
root-side and right-side lower falling moments and cross terms are retained. Math Workspace anchor: h-6e0efab5cd0e7729 -/
theorem dyckAreaFactorialThreeTotal_succ (n:ℕ) :
    dyckAreaFactorialThreeTotal (n+1)=∑ k∈range (n+1),
      ((k*(k-1)*(k-2)*catalan k+3*k*(k-1)*dyckAreaReducedTotal k+
        3*k*dyckAreaFactorialTwoTotal k+dyckAreaFactorialThreeTotal k)*catalan (n-k)+
        3*(k*(k-1)*catalan k+2*k*dyckAreaReducedTotal k+dyckAreaFactorialTwoTotal k)*dyckAreaReducedTotal (n-k)+
        3*(k*catalan k+dyckAreaReducedTotal k)*dyckAreaFactorialTwoTotal (n-k)+
        catalan k*dyckAreaFactorialThreeTotal (n-k)) := by
  have hw:=dyckAreaWeight_succ (Polynomial.X : Polynomial ℕ) n
  change dyckAreaPolynomial (n+1)=∑ k∈range (n+1),Polynomial.X^k*dyckAreaPolynomial k*dyckAreaPolynomial (n-k) at hw
  rw [←dyckAreaFactorialThreeTotal_derivative,hw,map_sum,map_sum,map_sum,Polynomial.eval_finset_sum]
  apply Finset.sum_congr rfl
  intro k _
  simp [Polynomial.derivative_mul,Polynomial.derivative_add,
    Polynomial.derivative_X_pow,Polynomial.eval_mul,Polynomial.eval_add,Nat.sub_sub,
    dyckAreaPolynomial_eval,dyckAreaReducedTotal_derivative,dyckAreaFactorialTwoTotal_derivative,
    dyckAreaFactorialThreeTotal_derivative,dyckAreaWeight_at_one]
  ring

/-- R is the actual generating series of the third falling-factorial sums. Math Workspace anchor: h-6e0efab5cd0e7729 -/
def dyckAreaFactorialThreeSeries : PS :=
  PowerSeries.mk (fun n=>(dyckAreaFactorialThreeTotal n:ℚ))
local notation "R" => dyckAreaFactorialThreeSeries

/-- Math Workspace anchor: h-6e0efab5cd0e7729 -/
theorem dyckAreaCoeff_third_shift_derivative (F:PS) (n:ℕ) :
    coeff n (x^3*dX (dX (dX F)))=(n:ℚ)*((n:ℚ)-1)*((n:ℚ)-2)*coeff n F := by
  rw [show x^3*dX (dX (dX F))=x*(x*(x*dX (dX (dX F)))) by ring]
  cases n with
  | zero=>simp
  | succ n=>
    rw [PowerSeries.coeff_succ_X_mul]
    cases n with
    | zero=>simp
    | succ n=>
      rw [PowerSeries.coeff_succ_X_mul]
      cases n with
      | zero=>simp
      | succ n=>
        rw [PowerSeries.coeff_succ_X_mul,PowerSeries.coeff_derivative,
          PowerSeries.coeff_derivative,PowerSeries.coeff_derivative]
        push_cast
        ring

/-- The third falling-factorial series satisfies the complete true convolution
equation, with both R factors and every lower mixed derivative. Math Workspace anchor: h-6e0efab5cd0e7729 -/
theorem dyckAreaR_equation :
    R=x*((x^3*dX (dX (dX C₀))+PowerSeries.C (3:ℚ)*(x^2*dX (dX M))+
          PowerSeries.C (3:ℚ)*(x*dX Q)+R)*C₀+
      PowerSeries.C (3:ℚ)*((x^2*dX (dX C₀)+PowerSeries.C (2:ℚ)*(x*dX M)+Q)*M)+
      PowerSeries.C (3:ℚ)*((x*dX C₀+M)*Q)+C₀*R) := by
  apply PowerSeries.ext
  intro n
  cases n with
  | zero=>
    rw [dyckAreaFactorialThreeSeries,PowerSeries.coeff_mk,dyckAreaFactorialThreeTotal_zero,
      Nat.cast_zero,PowerSeries.coeff_zero_X_mul]
  | succ n=>
    rw [PowerSeries.coeff_succ_X_mul,map_add,map_add,map_add,dyckAreaQ_conv,dyckAreaQ_conv (F:=C₀)]
    rw [PowerSeries.coeff_C_mul,dyckAreaQ_conv,Finset.mul_sum,
      PowerSeries.coeff_C_mul,dyckAreaQ_conv,Finset.mul_sum]
    simp only [map_add,PowerSeries.coeff_C_mul,dyckAreaCoeff_shift_derivative,
      dyckAreaCoeff_second_shift_derivative,dyckAreaCoeff_third_shift_derivative,dyckAreaCatalanCoeff]
    rw [←Finset.sum_add_distrib,←Finset.sum_add_distrib,←Finset.sum_add_distrib]
    unfold dyckAreaFactorialThreeSeries dyckAreaFactorialTwoSeries dyckAreaMomentSeries
    simp only [PowerSeries.coeff_mk,dyckAreaFactorialThreeTotal_succ,Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro k _
    push_cast
    by_cases hk:k=0
    · simp [hk]; ring
    · by_cases hk1:k=1
      · simp [hk1]; ring
      · have h1:1≤k:=by omega
        have h2:2≤k:=by omega
        rw [Nat.cast_sub h1,Nat.cast_sub h2]
        ring

/-- Formula (29.6) for the true finite third factorial moment generating series. Math Workspace anchor: h-6e0efab5cd0e7729 -/
theorem dyckAreaR_formula :
    R=x*T*(C₀*(x^3*dX (dX (dX C₀))+3*(x^2*dX (dX M))+3*(x*dX Q))+
      3*(x^2*dX (dX C₀)+2*(x*dX M)+Q)*M+3*(x*dX C₀+M)*Q) := by
  have hs : S*R=x*(C₀*(x^3*dX (dX (dX C₀))+3*(x^2*dX (dX M))+3*(x*dX Q))+
      3*(x^2*dX (dX C₀)+2*(x*dX M)+Q)*M+3*(x*dX C₀+M)*Q) := by
    unfold dyckAreaS
    have h:=dyckAreaR_equation
    simp only [map_ofNat] at h
    linear_combination h
  calc
    _=(S*T)*R:=by rw [dyckAreaS_mul_central,one_mul]
    _=T*(S*R):=by ring
    _=_:=by rw [hs]; ring

/-- The textbook's z/S notation is exactly the inverse of the actual unit S. Math Workspace anchor: h-6e0efab5cd0e7729 -/
theorem dyckAreaR_inverse_formula :
    R=x*S⁻¹*(C₀*(x^3*dX (dX (dX C₀))+3*(x^2*dX (dX M))+3*(x*dX Q))+
      3*(x^2*dX (dX C₀)+2*(x*dX M)+Q)*M+3*(x*dX C₀+M)*Q) := by
  rw [dyckAreaS_inverse]
  exact dyckAreaR_formula

end
end MathLibrary.AnalyticCombinatorics
