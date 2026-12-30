import MathLibrary.ClassicalNumberTheory.LogRationalApproximation
import Mathlib.NumberTheory.Real.Irrational

namespace MathLibrary.ClassicalNumberTheory
open Filter
open scoped Topology

/-- The actual integer-linear-form error is positive and bounded by L(4M)^n.
Math Workspace anchor: h-aca6de6f13c18808 -/
theorem logLinearForm_scaled_error (a b n : ℕ) (ha : 0<a) (hab : a<b) :
    ∃ A B : ℤ, 0<A ∧
      (A:ℝ)=(commonDenominator n:ℝ)*logLinearCoefficient a b n ∧
      (A:ℝ)*Real.log ((b:ℝ)/a)-(B:ℝ)=
        (commonDenominator n:ℝ)*logSmallIntegral a b n ∧
      0<(A:ℝ)*Real.log ((b:ℝ)/a)-(B:ℝ) ∧
      (A:ℝ)*Real.log ((b:ℝ)/a)-(B:ℝ) ≤
        Real.log ((b:ℝ)/a)*(4*logIntegralMax a b)^n := by
  obtain ⟨A,B,hAp,hA,hB,hE⟩ := logLinearForm_actual_integer_pair a b n ha hab
  have ha' : (0:ℝ)<a := by exact_mod_cast ha
  have hab' : (a:ℝ)<b := by exact_mod_cast hab
  have hD : (0:ℝ)<commonDenominator n := by exact_mod_cast commonDenominator_pos n
  have hDp : (commonDenominator n:ℝ)≤4^n := by exact_mod_cast commonDenominator_le_four_pow n
  have hI := logSmallIntegral_pos a b n ha' hab'
  have hU := logIntegral_upper a b ha' hab' n
  have he : (A:ℝ)*Real.log ((b:ℝ)/a)-(B:ℝ)=
      (commonDenominator n:ℝ)*logSmallIntegral a b n := by
    rw [hA,hB]
    ring
  refine ⟨A,B,hAp,hA,he,?_,?_⟩
  · rw [he]
    exact mul_pos hD hI
  · rw [he,mul_pow]
    calc
      _ ≤ (commonDenominator n:ℝ)*(Real.log ((b:ℝ)/a)*(logIntegralMax a b)^n) :=
        mul_le_mul_of_nonneg_left hU hD.le
      _ ≤ 4^n*(Real.log ((b:ℝ)/a)*(logIntegralMax a b)^n) :=
        mul_le_mul_of_nonneg_right hDp (hI.le.trans hU)
      _ = _ := by ring

/-- A nonzero positive real upper bound L(4M)^n tends to zero in the exact
sufficient range from the textbook.
Math Workspace anchor: h-aca6de6f13c18808 -/
theorem logLinearForm_bound_tendsto (a b : ℕ) (ha : 0<a) (hab : a<b)
    (hm : 4*logIntegralMax a b<1) :
    Tendsto (fun n : ℕ => Real.log ((b:ℝ)/a)*(4*logIntegralMax a b)^n) atTop (𝓝 0) := by
  have ha' : (0:ℝ)<a := by exact_mod_cast ha
  have hab' : (a:ℝ)<b := by exact_mod_cast hab
  have hM := (logIntegralKernel_maximum a b ha' hab').1
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (mul_nonneg (by norm_num : (0:ℝ)≤4) hM.le) hm).const_mul
    (Real.log ((b:ℝ)/a))

/-- The exact 18.3 sufficient condition, proved from the actual integer
linear forms. No independent irrationality theorem for a logarithm is used.
Math Workspace anchor: h-aca6de6f13c18808 -/
theorem log_irrational_of_integral_bound (a b : ℕ) (ha : 0<a) (hab : a<b)
    (hm : 4*logIntegralMax a b<1) : Irrational (Real.log ((b:ℝ)/a)) := by
  rintro ⟨q,hq⟩
  have hd : (0:ℝ)<q.den := by exact_mod_cast q.den_pos
  have hsmall : ∀ᶠ n : ℕ in atTop,
      Real.log ((b:ℝ)/a)*(4*logIntegralMax a b)^n < 1/(q.den:ℝ) :=
    (logLinearForm_bound_tendsto a b ha hab hm).eventually_lt_const (by positivity)
  obtain ⟨N,hN⟩ := eventually_atTop.mp hsmall
  obtain ⟨A,B,hAp,hA,hE,hpos,hU⟩ := logLinearForm_scaled_error a b N ha hab
  have hsmall' := hU.trans_lt (hN N le_rfl)
  have hq' : Real.log ((b:ℝ)/a) = (q.num:ℝ)/(q.den:ℝ) := by rw [←hq,Rat.cast_def]
  have hZ : (q.den:ℝ)*((A:ℝ)*Real.log ((b:ℝ)/a)-(B:ℝ)) =
      ((A*q.num-B*(q.den:ℤ):ℤ):ℝ) := by
    rw [hq']
    push_cast
    field_simp
  have hp := mul_pos hd hpos
  have hu := mul_lt_mul_of_pos_left hsmall' hd
  have h1 : (q.den:ℝ)*(1/(q.den:ℝ))=1 := by field_simp
  rw [hZ] at hp
  rw [hZ,h1] at hu
  have hp' : (0:ℤ)<A*q.num-B*(q.den:ℤ) := by exact_mod_cast hp
  have hu' : A*q.num-B*(q.den:ℤ)<1 := by exact_mod_cast hu
  omega

/-- The actual adjacent-endpoint maximum identity and sufficient condition.
Math Workspace anchor: h-aca6de6f13c18808 -/
theorem log_adjacent_integral_bound (a : ℕ) (ha : 0<a) :
    logIntegralMax (a:ℝ) ((a:ℝ)+1) =
      ((Real.sqrt ((a:ℝ)+1)+Real.sqrt (a:ℝ))^2)⁻¹ ∧
    logIntegralMax (a:ℝ) ((a:ℝ)+1) ≤ ((Real.sqrt 2+1)^2)⁻¹ ∧
    4*logIntegralMax (a:ℝ) ((a:ℝ)+1)<1 := by
  have h1 : (1:ℝ)≤a := by exact_mod_cast ha
  have ha' : (0:ℝ)<a := by positivity
  have hsa := Real.sqrt_le_sqrt h1
  rw [Real.sqrt_one] at hsa
  have hsb := Real.sqrt_le_sqrt (show (2:ℝ)≤(a:ℝ)+1 by linarith)
  have htwo : 1<Real.sqrt 2 := by simpa using Real.sqrt_lt_sqrt (by norm_num : (0:ℝ)≤1) (by norm_num : (1:ℝ)<2)
  have hsum : 0<Real.sqrt ((a:ℝ)+1)+Real.sqrt (a:ℝ) := by linarith
  have he : (Real.sqrt ((a:ℝ)+1)-Real.sqrt (a:ℝ))*(Real.sqrt ((a:ℝ)+1)+Real.sqrt (a:ℝ))=1 := by
    nlinarith [Real.sq_sqrt ha'.le,Real.sq_sqrt (show 0≤(a:ℝ)+1 by positivity)]
  have hdiff : Real.sqrt ((a:ℝ)+1)-Real.sqrt (a:ℝ) =
      (Real.sqrt ((a:ℝ)+1)+Real.sqrt (a:ℝ))⁻¹ := by
    exact (by simpa [one_div] using (eq_div_iff hsum.ne').mpr he : Real.sqrt ((a:ℝ)+1)-Real.sqrt (a:ℝ) = (Real.sqrt ((a:ℝ)+1)+Real.sqrt (a:ℝ))⁻¹)
  have hM : logIntegralMax (a:ℝ) ((a:ℝ)+1) =
      ((Real.sqrt ((a:ℝ)+1)+Real.sqrt (a:ℝ))^2)⁻¹ := by
    unfold logIntegralMax
    rw [hdiff,inv_pow]
  have hv : ((Real.sqrt 2+1)^2)⁻¹ < (1:ℝ)/4 := by
    rw [inv_eq_one_div,div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hle : ((Real.sqrt ((a:ℝ)+1)+Real.sqrt (a:ℝ))^2)⁻¹ ≤ ((Real.sqrt 2+1)^2)⁻¹ := by
    apply inv_anti₀ (by positivity)
    exact pow_le_pow_left₀ (by positivity) (by linarith) _
  refine ⟨hM,hM.trans_le hle,?_⟩
  linarith [hM.trans_le hle, hv]

/-- Every adjacent positive integer ratio has irrational logarithm.
Math Workspace anchor: h-aca6de6f13c18808 -/
theorem log_adjacent_irrational (a : ℕ) (ha : 0<a) :
    Irrational (Real.log (((a+1:ℕ):ℝ)/a)) := by
  apply log_irrational_of_integral_bound a (a+1) ha (by omega)
  push_cast
  exact (log_adjacent_integral_bound a ha).2.2

/-- The original particular value log 2.
Math Workspace anchor: h-aca6de6f13c18808 -/
theorem log_two_irrational : Irrational (Real.log 2) := by
  simpa using log_adjacent_irrational 1 (by decide)

end MathLibrary.ClassicalNumberTheory
