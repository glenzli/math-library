import MathLibrary.ClassicalNumberTheory.NivenSmallEndpoints
import Mathlib.Analysis.SpecificLimits.Normed

namespace MathLibrary.ClassicalNumberTheory

open Polynomial Finset Filter Set
open scoped BigOperators Nat Topology

private noncomputable def nivenCoeff (c b : ℝ) (n h : ℕ) : ℝ :=
  (b^n/(n.factorial:ℝ))*(-1)^h*(n.choose h:ℝ)*c^(n-h)

/-- The exact binomial expansion of the actual Niven polynomial.
Math Workspace anchor: h-b27438a9267c51fd -/
theorem niven_general_expansion (c b : ℝ) (n : ℕ) :
    nivenEndpointPolynomial c b n =
      ∑ h ∈ range (n+1), C (nivenCoeff c b n h)*X^(n+h) := by
  unfold nivenEndpointPolynomial
  rw [sub_eq_add_neg,add_comm (C c) (-X),add_pow,mul_sum]
  refine sum_congr rfl fun h hh => ?_
  simp only [nivenCoeff,map_mul,map_pow,map_neg,map_one,← C_eq_natCast,pow_add]
  rw [neg_pow]
  ring

private theorem sum_int_values (s : Finset ℕ) (f : ℕ → ℝ)
    (h : ∀ i∈s, ∃ z : ℤ, f i=(z:ℝ)) :
    ∃ z : ℤ, (∑ i∈s,f i)=(z:ℝ) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | insert i s hi ih =>
    obtain ⟨z,hz⟩ := h i (mem_insert_self _ _)
    obtain ⟨w,hw⟩ := ih (fun j hj => h j (mem_insert_of_mem hj))
    exact ⟨z+w,by rw [sum_insert hi,hz,hw,Int.cast_add]⟩

private theorem coefficient_even_integer (c : ℝ) {a b n h j : ℕ}
    (hb : 0<b) (hc : c^2=(a:ℝ)/b) (hh : h≤n) (hm : n+h=2*j) :
    ∃ z : ℤ, (nivenCoeff c b n h)*((n+h).factorial:ℝ)=(z:ℝ) := by
  let k := (n-h)/2
  have hk : 2*k=n-h := by dsimp [k]; omega
  have hkn : k≤n := by omega
  have hb0 : (b:ℝ)≠0 := by exact_mod_cast hb.ne'
  have he : (b:ℝ)^n*c^(n-h)=(b:ℝ)^(n-k)*(a:ℝ)^k := by
    rw [←hk,pow_mul,hc,div_pow,←pow_sub_mul_pow (b:ℝ) hkn]
    field_simp
  obtain ⟨d,hd⟩ := Nat.factorial_dvd_factorial (show n≤n+h by omega)
  have hd' : ((n+h).factorial:ℝ)=(n.factorial:ℝ)*(d:ℝ) := by exact_mod_cast hd
  let z : ℤ := (d:ℤ)*(-1)^h*(n.choose h:ℤ)*(b:ℤ)^(n-k)*(a:ℤ)^k
  refine ⟨z,?_⟩
  rw [nivenCoeff,hd']
  dsimp [z]
  push_cast
  calc
    _ = (d:ℝ)*(-1)^h*(n.choose h:ℝ)*((b:ℝ)^n*c^(n-h)) := by
      field_simp
    _ = _ := by rw [he]; ring

private theorem summand_even_integer (c : ℝ) {a b n h j : ℕ}
    (hb : 0<b) (hc : c^2=(a:ℝ)/b) (hh : h≤n) :
    ∃ z : ℤ, ((derivative^[2*j]) (C (nivenCoeff c b n h)*X^(n+h))).eval 0=(z:ℝ) := by
  rw [iterate_derivative_C_mul,iterate_derivative_X_pow_eq_C_mul]
  simp only [eval_mul,eval_C,eval_pow,eval_X]
  rcases lt_trichotomy (2*j) (n+h) with hlt|heq|hgt
  · refine ⟨0,?_⟩
    rw [zero_pow (by omega : n+h-2*j≠0)]
    simp
  · have he := coefficient_even_integer c hb hc hh heq.symm
    obtain ⟨z,hz⟩ := he
    have hdesc : (n+h).descFactorial (2*j)=(n+h).factorial := by
      rw [←heq,Nat.descFactorial_self]
    rw [hdesc,show n+h-2*j=0 by omega,pow_zero,mul_one]
    exact ⟨z,hz⟩
  · have hdesc : (n+h).descFactorial (2*j)=0 := Nat.descFactorial_eq_zero_iff_lt.mpr hgt
    rw [hdesc,Nat.cast_zero,zero_mul,mul_zero]
    exact ⟨0,by simp⟩

/-- Every even derivative's value at zero is an actual integer, under the
rational-square premise for the actual polynomial. Odd derivatives are not assumed integral.
Math Workspace anchor: h-b27438a9267c51fd -/
theorem niven_even_derivative_zero_integer (c : ℝ) {a b : ℕ}
    (hb : 0<b) (hc : c^2=(a:ℝ)/b) (n j : ℕ) :
    ∃ z : ℤ, ((derivative^[2*j]) (nivenEndpointPolynomial c b n)).eval 0=(z:ℝ) := by
  rw [niven_general_expansion,iterate_derivative_sum,eval_finset_sum]
  exact sum_int_values _ _ (fun h hh => summand_even_integer c hb hc (by have := mem_range.mp hh; omega))

private theorem niven_reflect (c b : ℝ) (n : ℕ) :
    (nivenEndpointPolynomial c b n).comp (C c-X)=nivenEndpointPolynomial c b n := by
  unfold nivenEndpointPolynomial
  simp only [mul_comp,pow_comp,C_comp,X_comp,sub_comp]
  ring

private theorem derivative_reflect (c : ℝ) (P : ℝ[X]) (k : ℕ) :
    (derivative^[k]) (P.comp (C c-X)) =
      C ((-1:ℝ)^k)*((derivative^[k]) P).comp (C c-X) := by
  induction k generalizing P with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply,derivative_comp,derivative_sub,derivative_C,derivative_X,zero_sub,neg_one_mul]
    -- Reflect once, then apply the n-fold derivative to the negation.
    rw [iterate_derivative_neg,ih,Function.iterate_succ_apply,pow_succ,mul_neg_one,map_neg]
    ring

/-- Reflection gives equality of every actual even derivative at both endpoints.
Math Workspace anchor: h-b27438a9267c51fd -/
theorem niven_even_derivative_endpoints_equal (c b : ℝ) (n j : ℕ) :
    ((derivative^[2*j]) (nivenEndpointPolynomial c b n)).eval c =
      ((derivative^[2*j]) (nivenEndpointPolynomial c b n)).eval 0 := by
  have h := derivative_reflect c (nivenEndpointPolynomial c b n) (2*j)
  rw [niven_reflect,pow_mul,neg_one_sq,one_pow,map_one,one_mul] at h
  have he := congrArg (fun p : ℝ[X] => p.eval c) h
  simpa only [eval_comp,eval_sub,eval_C,eval_X,sub_self] using he

/-- The whole even-derivative sum F_n has integral endpoints, both equal,
using actual individual even derivatives and the integer alternating sum.
Math Workspace anchor: h-b27438a9267c51fd -/
theorem niven_even_sum_integer_endpoints (c : ℝ) {a b : ℕ}
    (hb : 0<b) (hc : c^2=(a:ℝ)/b) (n : ℕ) :
    ∃ z : ℤ, (nivenEndpointSum c b n).eval 0=(z:ℝ) ∧
      (nivenEndpointSum c b n).eval c=(z:ℝ) := by
  have hEq : (nivenEndpointSum c b n).eval c=(nivenEndpointSum c b n).eval 0 := by
    simp only [nivenEndpointSum,polynomialEvenPartial,eval_finset_sum,eval_mul,eval_C]
    refine sum_congr rfl fun j _ => ?_
    rw [niven_even_derivative_endpoints_equal]
  have hInt : ∃ z : ℤ, (nivenEndpointSum c b n).eval 0=(z:ℝ) := by
    simp only [nivenEndpointSum,polynomialEvenPartial,eval_finset_sum,eval_mul,eval_C]
    refine sum_int_values _ _ fun j _ => ?_
    obtain ⟨z,hz⟩ := niven_even_derivative_zero_integer c hb hc n j
    refine ⟨(-1:ℤ)^j*z,?_⟩
    rw [hz]; push_cast; rfl
  obtain ⟨z,hz⟩ := hInt
  exact ⟨z,hz,hEq.trans hz⟩

/-- The actual Niven sine integral is a genuine integer under the
rational-square premise, using the actual boundary identity from the polynomial ODE.
Math Workspace anchor: h-b27438a9267c51fd -/
theorem niven_integral_integer {a b : ℕ} (hb : 0<b) (hc : Real.pi^2=(a:ℝ)/b) (n : ℕ) :
    ∃ z : ℤ, (∫ x in (0:ℝ)..Real.pi,
      (nivenEndpointPolynomial Real.pi b n).eval x*Real.sin x)=(z:ℝ) := by
  obtain ⟨z,h0,hc'⟩ := niven_even_sum_integer_endpoints Real.pi hb hc n
  refine ⟨z+z,?_⟩
  rw [niven_small_boundary_integral,h0,hc',Int.cast_add]

private theorem niven_eval (c b x : ℝ) (n : ℕ) :
    (nivenEndpointPolynomial c b n).eval x = b^n/(n.factorial:ℝ)*x^n*(c-x)^n := by
  simp [nivenEndpointPolynomial]

/-- The integral is strictly positive, bounded above by 2(a/4)^n/n!, and
therefore its upper bound tends to zero. This uses the actual integrand
and elementary extremum of x(π−x).
Math Workspace anchor: h-b27438a9267c51fd -/
theorem niven_integral_positive_small {a b : ℕ} (hb : 0<b) (hc : Real.pi^2=(a:ℝ)/b)
    (n : ℕ) :
    0 < (∫ x in (0:ℝ)..Real.pi, (nivenEndpointPolynomial Real.pi b n).eval x*Real.sin x) ∧
    (∫ x in (0:ℝ)..Real.pi, (nivenEndpointPolynomial Real.pi b n).eval x*Real.sin x)
      ≤ 2*((a:ℝ)/4)^n/(n.factorial:ℝ) := by
  have hb' : (0:ℝ)<b := by exact_mod_cast hb
  have hconst : (b:ℝ)*Real.pi^2=(a:ℝ) := by rw [hc]; field_simp
  let f (x : ℝ) := (nivenEndpointPolynomial Real.pi b n).eval x*Real.sin x
  let g (x : ℝ) := (((a:ℝ)/4)^n/(n.factorial:ℝ))*Real.sin x
  have hfcont : Continuous f := by
    unfold f
    exact (continuous_iff_continuousAt.mpr
      (fun x => ((nivenEndpointPolynomial Real.pi b n).hasDerivAt x).continuousAt)).mul Real.continuous_sin
  have hgcont : Continuous g := continuous_const.mul Real.continuous_sin
  have hf : IntervalIntegrable f MeasureTheory.volume 0 Real.pi := hfcont.intervalIntegrable 0 Real.pi
  have hg : IntervalIntegrable g MeasureTheory.volume 0 Real.pi := hgcont.intervalIntegrable 0 Real.pi
  refine ⟨intervalIntegral.intervalIntegral_pos_of_pos_on hf ?_ Real.pi_pos,?_⟩
  · intro x hx
    dsimp [f]
    rw [niven_eval]
    have hx0 : 0<x := hx.1
    have hxpi : 0<Real.pi-x := sub_pos.mpr hx.2
    have hs := Real.sin_pos_of_pos_of_lt_pi hx.1 hx.2
    positivity
  · have hle : ∀ x ∈ Icc 0 Real.pi, f x≤g x := by
      intro x hx
      have hx0 : 0≤x := hx.1
      have hxpi : 0≤Real.pi-x := sub_nonneg.mpr hx.2
      have hs := Real.sin_nonneg_of_nonneg_of_le_pi hx.1 hx.2
      have hbound : (b:ℝ)*(x*(Real.pi-x))≤(a:ℝ)/4 := by
        have hq : x*(Real.pi-x)≤Real.pi^2/4 := by nlinarith [sq_nonneg (x-Real.pi/2)]
        have hh := mul_le_mul_of_nonneg_left hq hb'.le
        rw [←mul_div_assoc,hconst] at hh
        exact hh
      have hpow := pow_le_pow_left₀ (mul_nonneg hb'.le (mul_nonneg hx0 hxpi)) hbound n
      dsimp [f,g]
      rw [niven_eval]
      have he : (b:ℝ)^n/(n.factorial:ℝ)*x^n*(Real.pi-x)^n =
          ((b:ℝ)*(x*(Real.pi-x)))^n/(n.factorial:ℝ) := by
        simp only [mul_pow]; ring
      rw [he]
      exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hpow (by positivity)) hs
    have hmono := intervalIntegral.integral_mono_on Real.pi_pos.le hf hg hle
    have he : (∫ x in (0:ℝ)..Real.pi,g x)=2*((a:ℝ)/4)^n/(n.factorial:ℝ) := by
      dsimp [g]
      rw [intervalIntegral.integral_const_mul,integral_sin,Real.cos_zero,Real.cos_pi]
      ring
    exact hmono.trans_eq he

/-- The actual factorial upper bound tends to zero.
Math Workspace anchor: h-b27438a9267c51fd -/
theorem niven_upper_tendsto (a : ℕ) :
    Tendsto (fun n : ℕ => 2*((a:ℝ)/4)^n/(n.factorial:ℝ)) atTop (𝓝 0) := by
  have h := (Real.summable_pow_div_factorial ((a:ℝ)/4)).tendsto_atTop_zero.const_mul (2:ℝ)
  simpa only [mul_zero,mul_div_assoc] using h

/-- The actual squared circle constant π² is irrational by the exact
even-endpoint integer/positive small integral contradiction. Consequently π
itself is irrational. This is not inferred from π irrationality alone.
Math Workspace anchor: h-b27438a9267c51fd -/
theorem pi_square_irrational_niven : Irrational (Real.pi^2) ∧ Irrational Real.pi := by
  have hsq : Irrational (Real.pi^2) := by
    rintro ⟨q,hq⟩
    have hq0 : 0<q := by exact_mod_cast (show (0:ℝ)<(q:ℝ) by rw [hq]; positivity)
    let a := q.num.natAbs
    let b := q.den
    have hnum : 0<q.num := Rat.num_pos.mpr hq0
    have hb : 0<b := q.den_pos
    have hc : Real.pi^2=(a:ℝ)/b := by
      rw [←hq,Rat.cast_def]
      have ha : (a:ℤ)=q.num := Int.natAbs_of_nonneg hnum.le
      exact congrArg (fun x : ℝ => x/(b:ℝ)) (by exact_mod_cast ha.symm)
    obtain ⟨N,hN⟩ := eventually_atTop.mp ((niven_upper_tendsto a).eventually_lt_const (show (0:ℝ)<1 by norm_num))
    let n := max N 1
    have hsmall := hN n (le_max_left _ _)
    obtain ⟨z,hz⟩ := niven_integral_integer hb hc n
    obtain ⟨hp,hu⟩ := niven_integral_positive_small hb hc n
    rw [hz] at hp hu
    have hzp : (0:ℤ)<z := by exact_mod_cast hp
    have hz1 : z<(1:ℤ) := by exact_mod_cast hu.trans_lt hsmall
    omega
  refine ⟨hsq,?_⟩
  rintro ⟨q,hq⟩
  apply hsq
  exact ⟨q^2,by rw [Rat.cast_pow,hq]⟩

end MathLibrary.ClassicalNumberTheory
