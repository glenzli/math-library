import MathLibrary.ClassicalNumberTheory.LogIntegralRootLimit
import Mathlib.Algebra.Order.Chebyshev

namespace MathLibrary.ClassicalNumberTheory

open Finset Filter
open scoped Topology

/-- The exact binomial coefficient C_n of the logarithm in the chapter.
Math Workspace anchor: h-8835d56f7ff1732a -/
noncomputable def logLinearCoefficient (a b : ℝ) (n : ℕ) : ℝ :=
  ∑ h ∈ range (n+1), (n.choose h : ℝ)^2 * a^(n-h)*b^h

private noncomputable def logCoefficientTerm (a b : ℝ) (n h : ℕ) : ℝ :=
  (n.choose h:ℝ)*(Real.sqrt a)^(n-h)*(Real.sqrt b)^h

private theorem logCoefficient_sum_sq (a b : ℝ) (ha : 0≤a) (hb : 0≤b) (n : ℕ) :
    (∑ h ∈ range (n+1), (logCoefficientTerm a b n h)^2) = logLinearCoefficient a b n := by
  unfold logLinearCoefficient
  refine sum_congr rfl fun h _ => ?_
  unfold logCoefficientTerm
  simp only [mul_pow,←pow_mul]
  rw [mul_comm (n-h) 2,mul_comm h 2,pow_mul,pow_mul,Real.sq_sqrt ha,Real.sq_sqrt hb]

private theorem logCoefficient_sum (a b : ℝ) (n : ℕ) :
    (∑ h ∈ range (n+1), logCoefficientTerm a b n h) = (Real.sqrt a+Real.sqrt b)^n := by
  rw [add_comm (Real.sqrt a) (Real.sqrt b),add_pow]
  refine sum_congr rfl fun h _ => ?_
  unfold logCoefficientTerm
  ring

/-- Exact Cauchy–Schwarz and positive-term bounds for the actual coefficients.
Math Workspace anchor: h-8835d56f7ff1732a -/
theorem logLinearCoefficient_bounds (a b : ℝ) (ha : 0≤a) (hb : 0≤b) (n : ℕ) :
    (Real.sqrt a+Real.sqrt b)^(2*n)/(n+1:ℝ) ≤ logLinearCoefficient a b n ∧
    logLinearCoefficient a b n ≤ (Real.sqrt a+Real.sqrt b)^(2*n) := by
  have hl := sq_sum_le_card_mul_sum_sq (s := range (n+1)) (f := logCoefficientTerm a b n)
  have hu := sum_sq_le_sq_sum_of_nonneg (s := range (n+1)) (f := logCoefficientTerm a b n)
    (fun h _ => by unfold logCoefficientTerm; positivity)
  rw [logCoefficient_sum_sq a b ha hb,logCoefficient_sum,←pow_mul,mul_comm n 2] at hl hu
  rw [card_range] at hl
  push_cast at hl
  exact ⟨(div_le_iff₀ (by positivity : 0<(n+1:ℝ))).mpr (by simpa [mul_comm] using hl),hu⟩

/-- Positivity of the exact coefficient.
Math Workspace anchor: h-8835d56f7ff1732a -/
theorem logLinearCoefficient_pos (a b : ℝ) (ha : 0<a) (hb : 0<b) (n : ℕ) :
    0 < logLinearCoefficient a b n :=
  (by positivity : 0 < (Real.sqrt a+Real.sqrt b)^(2*n)/(n+1:ℝ)).trans_le
    (logLinearCoefficient_bounds a b ha.le hb.le n).1

private theorem root_nat_succ_tendsto :
    Tendsto (fun n : ℕ => (n+1:ℝ)^((n:ℝ)⁻¹)) atTop (𝓝 1) := by
  have h0 : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have h2 : Tendsto (fun n : ℕ => (2:ℝ)^((n:ℝ)⁻¹)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (2:ℝ))).rpow h0 (Or.inl (by norm_num))
  have hn : Tendsto (fun n : ℕ => (n:ℝ)^((n:ℝ)⁻¹)) atTop (𝓝 1) := by
    simpa [one_div] using tendsto_rpow_div.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hu : Tendsto (fun n : ℕ => (2:ℝ)^((n:ℝ)⁻¹)*(n:ℝ)^((n:ℝ)⁻¹)) atTop (𝓝 1) := by
    simpa using h2.mul hn
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
  · exact Eventually.of_forall fun n => Real.one_le_rpow (by linarith [Nat.cast_nonneg (α := ℝ) n]) (inv_nonneg.mpr (Nat.cast_nonneg n))
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn0
    have hn1 : (1:ℝ)≤n := by exact_mod_cast hn0
    rw [←Real.mul_rpow (by norm_num : (0:ℝ)≤2) (Nat.cast_nonneg n)]
    apply Real.rpow_le_rpow (by positivity) (by linarith) (inv_nonneg.mpr (Nat.cast_nonneg n))

/-- The real nth-root limit of the actual C_n from the original sum.
Math Workspace anchor: h-8835d56f7ff1732a -/
theorem logLinearCoefficient_root_tendsto (a b : ℝ) (ha : 0<a) (hb : 0<b) :
    Tendsto (fun n : ℕ => (logLinearCoefficient a b n)^((n:ℝ)⁻¹)) atTop
      (𝓝 ((Real.sqrt a+Real.sqrt b)^2)) := by
  let S : ℝ := (Real.sqrt a+Real.sqrt b)^2
  have hS : 0<S := by dsimp [S]; positivity
  have hlow : Tendsto (fun n : ℕ => S/(n+1:ℝ)^((n:ℝ)⁻¹)) atTop (𝓝 S) := by
    simpa using tendsto_const_nhds.div root_nat_succ_tendsto (by norm_num : (1:ℝ)≠0)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    have hl := (logLinearCoefficient_bounds a b ha.le hb.le n).1
    change (Real.sqrt a+Real.sqrt b)^(2*n)/(n+1:ℝ) ≤ _ at hl
    rw [pow_mul] at hl
    change S^n/(n+1:ℝ) ≤ _ at hl
    have hr := Real.rpow_le_rpow (by positivity : 0≤S^n/(n+1:ℝ)) hl (inv_nonneg.mpr (Nat.cast_nonneg n))
    rw [Real.div_rpow (pow_nonneg hS.le _) (by positivity),Real.pow_rpow_inv_natCast hS.le hn.ne'] at hr
    exact hr
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    have hu := (logLinearCoefficient_bounds a b ha.le hb.le n).2
    rw [pow_mul] at hu
    change logLinearCoefficient a b n ≤ S^n at hu
    have hr := Real.rpow_le_rpow (logLinearCoefficient_pos a b ha hb n).le hu (inv_nonneg.mpr (Nat.cast_nonneg n))
    rw [Real.pow_rpow_inv_natCast hS.le hn.ne'] at hr
    exact hr

/-- Actual positive quotient of the integral and coefficient, with the
original ratio formula for its nth-root limit.
Math Workspace anchor: h-8835d56f7ff1732a -/
theorem logLinearApproximation_error_root (a b : ℝ) (ha : 0<a) (hab : a<b) :
    (∀ n : ℕ, 0<logSmallIntegral a b n/logLinearCoefficient a b n) ∧
    Tendsto (fun n : ℕ => (logSmallIntegral a b n/logLinearCoefficient a b n)^((n:ℝ)⁻¹)) atTop
      (𝓝 (((Real.sqrt b-Real.sqrt a)/(Real.sqrt b+Real.sqrt a))^2)) := by
  have hb := ha.trans hab
  have hs : 0 < (Real.sqrt a+Real.sqrt b)^2 := by positivity
  refine ⟨fun n => div_pos (logSmallIntegral_pos a b n ha hab) (logLinearCoefficient_pos a b ha hb n),?_⟩
  have h := (logIntegral_nth_root_tendsto a b ha hab).div (logLinearCoefficient_root_tendsto a b ha hb) hs.ne'
  have he : logIntegralMax a b/(Real.sqrt a+Real.sqrt b)^2 =
      (((Real.sqrt b-Real.sqrt a)/(Real.sqrt b+Real.sqrt a))^2) := by
    unfold logIntegralMax
    rw [div_pow,add_comm (Real.sqrt b) (Real.sqrt a)]
  rw [he] at h
  apply h.congr
  intro n
  exact (Real.div_rpow (logSmallIntegral_pos a b n ha hab).le
    (logLinearCoefficient_pos a b ha hb n).le _).symm

/-- The source's previously derived exact approximation identity is an
explicit premise; the ratio limit then applies to the actual rational B_n/A_n.
Math Workspace anchor: h-8835d56f7ff1732a -/
theorem logLinearRational_error_root (a b : ℝ) (ha : 0<a) (hab : a<b)
    (A B : ℕ → ℤ)
    (h : ∀ n : ℕ, Real.log (b/a)-(B n:ℝ)/(A n:ℝ) =
      logSmallIntegral a b n/logLinearCoefficient a b n) :
    (∀ n, (B n:ℝ)/(A n:ℝ) < Real.log (b/a)) ∧
    Tendsto (fun n : ℕ => (Real.log (b/a)-(B n:ℝ)/(A n:ℝ))^((n:ℝ)⁻¹)) atTop
      (𝓝 (((Real.sqrt b-Real.sqrt a)/(Real.sqrt b+Real.sqrt a))^2)) := by
  obtain ⟨hp,hlim⟩ := logLinearApproximation_error_root a b ha hab
  refine ⟨fun n => sub_pos.mp (by rw [h]; exact hp n),?_⟩
  simpa only [h] using hlim

/-- Same positive scale on both endpoints leaves the actual root ratio unchanged.
Math Workspace anchor: h-8835d56f7ff1732a -/
theorem logLinearApproximation_scale (a b c : ℝ) (_ha : 0<a) (_hab : a<b) (hc : 0<c) :
    (((Real.sqrt (c*b)-Real.sqrt (c*a))/(Real.sqrt (c*b)+Real.sqrt (c*a)))^2) =
      (((Real.sqrt b-Real.sqrt a)/(Real.sqrt b+Real.sqrt a))^2) := by
  rw [Real.sqrt_mul hc.le,Real.sqrt_mul hc.le]
  rw [←mul_sub,←mul_add,mul_div_mul_left _ _ (Real.sqrt_pos.mpr hc).ne']

end MathLibrary.ClassicalNumberTheory
