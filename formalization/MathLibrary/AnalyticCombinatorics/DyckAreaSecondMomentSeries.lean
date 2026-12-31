import MathLibrary.AnalyticCombinatorics.DyckAreaSecondMomentThreeExercise
import MathLibrary.AnalyticCombinatorics.DyckAreaRemainderCoefficientsExercise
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

/-- The actual second falling-factorial recurrence, from the genuine area-weighted polynomial. Math Workspace anchor: h-fd940c8c70b2ffa5 -/
theorem dyckAreaFactorialTwoTotal_succ (n:ℕ) :
    dyckAreaFactorialTwoTotal (n+1)=∑ k∈range (n+1),
      ((k*(k-1)*catalan k+2*k*dyckAreaReducedTotal k+dyckAreaFactorialTwoTotal k)*catalan (n-k)+
        2*(k*catalan k+dyckAreaReducedTotal k)*dyckAreaReducedTotal (n-k)+
        catalan k*dyckAreaFactorialTwoTotal (n-k)) := by
  have hw:=dyckAreaWeight_succ (Polynomial.X : Polynomial ℕ) n
  change dyckAreaPolynomial (n+1)=∑ k∈range (n+1),Polynomial.X^k*dyckAreaPolynomial k*dyckAreaPolynomial (n-k) at hw
  rw [←dyckAreaFactorialTwoTotal_derivative,hw,map_sum,map_sum,Polynomial.eval_finset_sum]
  apply Finset.sum_congr rfl
  intro k _
  simp [Polynomial.derivative_mul,Polynomial.derivative_add,
    Polynomial.derivative_X_pow,Polynomial.eval_mul,Polynomial.eval_add,
    dyckAreaPolynomial_eval,dyckAreaReducedTotal_derivative,dyckAreaFactorialTwoTotal_derivative,dyckAreaWeight_at_one]
  ring

/-- Math Workspace anchor: h-fd940c8c70b2ffa5 -/
theorem dyckAreaFactorialTwoTotal_zero : dyckAreaFactorialTwoTotal 0=0 := by
  rw [←dyckAreaFactorialTwoTotal_derivative,dyckAreaPolynomial,dyckAreaWeight_zero]
  simp

/-- Q is the genuine generating series of the second falling-factorial totals. Math Workspace anchor: h-fd940c8c70b2ffa5 -/
def dyckAreaFactorialTwoSeries : PS :=
  PowerSeries.mk (fun n=>(dyckAreaFactorialTwoTotal n:ℚ))
local notation "Q" => dyckAreaFactorialTwoSeries

/-- Math Workspace anchor: h-fd940c8c70b2ffa5 -/
theorem dyckAreaCoeff_shift_derivative (F:PS) (n:ℕ) :
    coeff n (x*dX F)=(n:ℚ)*coeff n F := by
  cases n with
  | zero=>simp
  | succ n=>rw [PowerSeries.coeff_succ_X_mul,PowerSeries.coeff_derivative,Nat.cast_succ]; ring

/-- Math Workspace anchor: h-fd940c8c70b2ffa5 -/
theorem dyckAreaCoeff_second_shift_derivative (F:PS) (n:ℕ) :
    coeff n (x^2*dX (dX F))=(n:ℚ)*((n:ℚ)-1)*coeff n F := by
  rw [pow_two,mul_assoc]
  cases n with
  | zero=>simp
  | succ n=>
    rw [PowerSeries.coeff_succ_X_mul]
    cases n with
    | zero=>simp
    | succ n=>
      rw [PowerSeries.coeff_succ_X_mul,PowerSeries.coeff_derivative,PowerSeries.coeff_derivative]
      push_cast
      ring

/-- Math Workspace anchor: h-fd940c8c70b2ffa5 -/
theorem dyckAreaQ_conv (F G:PS) (n:ℕ) :
    coeff n (F*G)=∑ k∈range (n+1),coeff k F*coeff (n-k) G := by
  rw [PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]

/-- The complete true coefficient recurrence, including 2zM' and both Q terms. Math Workspace anchor: h-fd940c8c70b2ffa5 -/
theorem dyckAreaQ_equation :
    Q=x*((x^2*dX (dX C₀)+PowerSeries.C (2:ℚ)*(x*dX M)+Q)*C₀+
      PowerSeries.C (2:ℚ)*((x*dX C₀+M)*M)+C₀*Q) := by
  apply PowerSeries.ext
  intro n
  cases n with
  | zero=>
    rw [dyckAreaFactorialTwoSeries,PowerSeries.coeff_mk,dyckAreaFactorialTwoTotal_zero,
      Nat.cast_zero,PowerSeries.coeff_zero_X_mul]
  | succ n=>
    rw [PowerSeries.coeff_succ_X_mul,map_add,map_add,dyckAreaQ_conv,dyckAreaQ_conv (F:=C₀)]
    rw [PowerSeries.coeff_C_mul,
      dyckAreaQ_conv,Finset.mul_sum]
    simp only [map_add,PowerSeries.coeff_C_mul,dyckAreaCoeff_shift_derivative,
      dyckAreaCoeff_second_shift_derivative,dyckAreaCatalanCoeff]
    rw [←Finset.sum_add_distrib,←Finset.sum_add_distrib]
    unfold dyckAreaFactorialTwoSeries dyckAreaMomentSeries
    simp only [PowerSeries.coeff_mk,dyckAreaFactorialTwoTotal_succ,Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro k _
    push_cast
    by_cases hk:k=0
    · simp [hk]; ring
    · have h1:1≤k:=by omega
      rw [Nat.cast_sub h1]
      ring

/-- Formula (29.1), genuinely derived for the finite Dyck path factorial moments. Math Workspace anchor: h-fd940c8c70b2ffa5 -/
theorem dyckAreaQ_formula :
    Q=x*T*(C₀*(x^2*dX (dX C₀)+2*(x*dX M))+2*(x*dX C₀+M)*M) := by
  have hs : S*Q=x*(C₀*(x^2*dX (dX C₀)+2*(x*dX M))+2*(x*dX C₀+M)*M) := by
    unfold dyckAreaS
    have h:=dyckAreaQ_equation
    simp only [map_ofNat] at h
    linear_combination h
  calc
    _ = (S*T)*Q := by rw [dyckAreaS_mul_central,one_mul]
    _ = T*(S*Q) := by ring
    _ = _ := by rw [hs]; ring

/-- Textbook inverse notation, since the actual formal square-root S is a unit. Math Workspace anchor: h-fd940c8c70b2ffa5 -/
theorem dyckAreaQ_inverse_formula :
    Q=x*S⁻¹*(C₀*(x^2*dX (dX C₀)+2*(x*dX M))+2*(x*dX C₀+M)*M) := by
  rw [dyckAreaS_inverse]
  exact dyckAreaQ_formula

/-- Auxiliary exact partial fraction decomposition, useful for the later sharp asymptotics.
The identities below are formal derivatives of the already established true S,T,C,M series. Math Workspace anchor: h-fd940c8c70b2ffa5 -/
theorem dyckAreaS_derivative_exact : dX S= -2*T := by
  have h4:dX (4:PS)=0:=by
    rw [←map_ofNat (PowerSeries.C : ℚ→+*PS) 4,PowerSeries.derivative_C]
  -- Explicitly expand d(S²) and d(1−4z), without assuming a differential rule for a square root.
  have htwo:2*S*dX S= -4:=by
    have h:=congrArg (fun f:PS=>dX f) dyckAreaS_squared
    simp only [pow_two,Derivation.leibniz,map_sub,Derivation.map_one_eq_zero,h4,
      PowerSeries.derivative_X,smul_eq_mul] at h
    linear_combination h
  have h2:(2:PS)≠0:=by
    intro he
    have hc:=congrArg (constantCoeff : PS →+* ℚ) he
    simp only [map_ofNat,map_zero] at hc
    norm_num at hc
  apply mul_left_cancel₀ h2
  linear_combination T*htwo-2*(dX S)*dyckAreaS_mul_central

/-- Math Workspace anchor: h-fd940c8c70b2ffa5 -/
theorem dyckAreaT_derivative_exact : dX T=2*T^3 := by
  have hd:=congrArg (fun f:PS=>dX f) dyckAreaS_mul_central
  simp only [Derivation.leibniz,Derivation.map_one_eq_zero,dyckAreaS_derivative_exact,smul_eq_mul] at hd
  linear_combination T*hd-(dX T)*dyckAreaS_mul_central

/-- Math Workspace anchor: h-fd940c8c70b2ffa5 -/
theorem dyckAreaQ_closed : 8*Q=5*T^5-12*T^4+6*T^3+4*T^2-3*T := by
  have hMC:2*M=T^2-3*T+2*C₀:=by
    rw [dyckAreaCentralSquared]
    exact dyckAreaMomentSeries_closed
  have hA : x*dX C₀=T-C₀:=by unfold dyckAreaCentralSeries; ring
  have hC2 : x^2*dX (dX C₀)=2*x*T^3-2*x*dX C₀:=by
    have h:=congrArg (fun f:PS=>dX f) (show T=C₀+x*dX C₀ by rfl)
    simp only [map_add,Derivation.leibniz,PowerSeries.derivative_X,dyckAreaT_derivative_exact,smul_eq_mul] at h
    linear_combination (-x)*h
  have hM2 : 2*dX M=4*T^4-6*T^3+2*dX C₀:=by
    have h:=congrArg (fun f:PS=>dX f) hMC
    have hz2:dX (2:PS)=0:=by rw [←map_ofNat (PowerSeries.C : ℚ→+*PS) 2,PowerSeries.derivative_C]
    have hz3:dX (3:PS)=0:=by rw [←map_ofNat (PowerSeries.C : ℚ→+*PS) 3,PowerSeries.derivative_C]
    simp only [map_add,map_sub,pow_two,Derivation.leibniz,hz2,hz3,dyckAreaT_derivative_exact,smul_eq_mul] at h
    linear_combination h
  have hL : x^2*dX (dX C₀)+2*(x*dX M)=4*x*(T^4-T^3):=by
    linear_combination hC2+x*hM2
  have hR : 2*(x*dX C₀+M)=T^2-T:=by
    linear_combination 2*hA+hMC
  have hExpanded : Q=4*x^2*C₀*(T^5-T^4)+x*(T^3-T^2)*M:=by
    calc
      _ = x*T*(C₀*(x^2*dX (dX C₀)+2*(x*dX M))+(2*(x*dX C₀+M))*M) := dyckAreaQ_formula
      _ = _ := by rw [hL,hR]; ring
  have hXC : 2*x*C₀=1-S:=by unfold dyckAreaS; ring
  have hD1 : (1-S)*(T^5-T^4)=T^2*(T^3-2*T^2+T):=by
    linear_combination -(T^4-T^3)*dyckAreaS_mul_central
  have hD2 : (1-S)*(T^3-T^2)=T^3-2*T^2+T:=by
    linear_combination -(T^2-T)*dyckAreaS_mul_central
  have h4 : 4*x*T^2=T^2-1:=by
    calc
      _ = T^2-(S*T)^2 := by rw [show (S*T)^2=S^2*T^2 by ring,dyckAreaS_squared]; ring
      _ = _ := by rw [dyckAreaS_mul_central,one_pow]
  calc
    _ = 32*x^2*C₀*(T^5-T^4)+8*x*(T^3-T^2)*M:=by rw [hExpanded]; ring
    _ = 32*x^2*C₀*(T^5-T^4)+4*x*(T^3-T^2)*(T^2-3*T+2*C₀):=by
      rw [←hMC]; ring
    _ = 16*x*((1-S)*(T^5-T^4))+(4*x*T^2)*(T-1)*(T^2-3*T)+4*((1-S)*(T^3-T^2)):=by
      linear_combination (16*x*(T^5-T^4)+4*(T^3-T^2))*hXC
    _ = 4*(4*x*T^2)*(T^3-2*T^2+T)+(4*x*T^2)*(T-1)*(T^2-3*T)+4*(T^3-2*T^2+T):=by
      rw [hD1,hD2]; ring
    _ = _:=by rw [h4]; ring

end
end MathLibrary.AnalyticCombinatorics
