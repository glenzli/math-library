import MathLibrary.ClassicalNumberTheory.EulerFactorialTail
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Rat.Cast.CharZero

namespace MathLibrary.ClassicalNumberTheory

/-- If the positive fractional part is strictly below one half, the integer
part gives the nearest integer. The next integer is strictly farther away.
Math Workspace anchor: h-6a4eb1c7e32d9570 -/
theorem e_nearest_integer_fractional_part (B : ℤ) {r : ℝ}
    (hr0 : 0<r) (hr : r<1/2) :
    (∀ z : ℤ, r≤|(B:ℝ)+r-(z:ℝ)|) ∧
    |(B:ℝ)+r-(B:ℝ)|=r ∧
    |(B:ℝ)+r-((B+1:ℤ):ℝ)|=1-r ∧ r<1-r := by
  refine ⟨fun z => ?_,?_,?_,by linarith⟩
  · by_cases hz : z≤B
    · have hz' : (z:ℝ)≤B := by exact_mod_cast hz
      rw [abs_of_nonneg (by linarith)]
      linarith
    · have hz' : (B:ℝ)+1≤(z:ℝ) := by exact_mod_cast (show B+1≤z by omega)
      rw [abs_of_nonpos (by linarith)]
      linarith
  · rw [show (B:ℝ)+r-(B:ℝ)=r by ring,abs_of_pos hr0]
  · push_cast
    rw [abs_of_nonpos (by linarith)]
    ring

/-- Without the half bound the right-hand integer may be nearer.
Math Workspace anchor: h-6a4eb1c7e32d9570 -/
theorem e_fractional_part_upper_bound_needed :
    (0:ℝ)<3/4 ∧ (3/4:ℝ)<1 ∧
      |(3/4:ℝ)-(1:ℤ)| < |(3/4:ℝ)-(0:ℤ)| := by
  norm_num

/-- q! times the rational p/q is an integer, and the exact scaled tail is
a lower bound for its distance from q!e. This gives the strict exercise bound.
Math Workspace anchor: h-6a4eb1c7e32d9570 -/
theorem e_rational_approximation_bound (p : ℤ) {q : ℕ} (hq : 2≤q) :
    |Real.exp 1-(p:ℝ)/(q:ℝ)| > 1/((q.factorial:ℝ)*((q:ℝ)+1)) := by
  have hq0 : (0:ℝ)<q := by exact_mod_cast (show 0<q by omega)
  have hq2 : (2:ℝ)≤q := by exact_mod_cast hq
  have hfac : (0:ℝ)<q.factorial := by positivity
  obtain ⟨hlo,hup⟩ := e_factorial_tail_bounds (show 1≤q by omega)
  have hr0 : 0<eFactorialRemainder q := lt_trans (by positivity) hlo
  have hr : eFactorialRemainder q<1/2 :=
    hup.trans_le (one_div_le_one_div_of_le (by norm_num) hq2)
  obtain ⟨d,hd⟩ := Nat.dvd_factorial (show 0<q by omega) (show q≤q from le_rfl)
  let z : ℤ := p*(d:ℤ)
  have hcast : (q.factorial:ℝ)=(q:ℝ)*(d:ℝ) := by exact_mod_cast hd
  have hz : (q.factorial:ℝ)*((p:ℝ)/(q:ℝ))=(z:ℝ) := by
    rw [hcast]
    dsimp [z]
    push_cast
    field_simp
  have hB : (eFactorialInteger q:ℝ)+eFactorialRemainder q=(q.factorial:ℝ)*Real.exp 1 := by
    unfold eFactorialRemainder
    ring
  have hnear := (e_nearest_integer_fractional_part (eFactorialInteger q:ℤ) hr0 hr).1 z
  rw [Int.cast_natCast,hB,←hz,←mul_sub,abs_mul,abs_of_pos hfac] at hnear
  have hstrict := lt_of_lt_of_le hlo hnear
  rw [mul_comm (q.factorial:ℝ),←div_div]
  exact (div_lt_iff₀ hfac).mpr (by simpa only [mul_comm] using hstrict)

/-- The reciprocal of any nonzero integer exponent gives an actual real
exponential whose integer power recovers e.
Math Workspace anchor: h-262dc5fe183fae03 -/
theorem e_reciprocal_integer_exponent_power (m : ℤ) (hm : m≠0) :
    (Real.exp (1/(m:ℝ)))^m=Real.exp 1 := by
  have hm' : (m:ℝ)≠0 := by exact_mod_cast hm
  rw [←Real.rpow_intCast,←Real.exp_mul,div_mul_cancel₀ _ hm']

/-- For every nonzero integer, positive or negative, the reciprocal integer
exponential is irrational, reusing the previously established e irrationality.
Math Workspace anchor: h-262dc5fe183fae03 -/
theorem e_reciprocal_integer_exponent_irrational (m : ℤ) (hm : m≠0) :
    Irrational (Real.exp (1/(m:ℝ))) := by
  rintro ⟨a,ha⟩
  apply e_irrational_factorial
  refine ⟨a^m,?_⟩
  rw [Rat.cast_zpow,ha,e_reciprocal_integer_exponent_power m hm]

/-- An irrational base may have a rational integer power, so the inverse
argument does not establish irrationality of arbitrary integer powers of e.
Math Workspace anchor: h-262dc5fe183fae03 -/
theorem e_integer_power_argument_counterexample :
    Irrational (Real.sqrt 2) ∧ (Real.sqrt 2)^2=(2:ℚ) :=
  ⟨irrational_sqrt_two,by rw [Real.sq_sqrt (by norm_num)]; norm_num⟩

end MathLibrary.ClassicalNumberTheory
