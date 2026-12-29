import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

set_option autoImplicit false

open Filter Finset
open scoped Topology BigOperators

namespace MathLibrary.AnalyticCombinatorics

noncomputable def realPowerGerm (α : ℝ) (z : ℂ) : ℂ :=
  Complex.exp (↑α * Complex.log (1 - z))

noncomputable def realPowerCoeff (α : ℝ) (n : ℕ) : ℝ :=
  (∏ j ∈ range n, ((j : ℝ) - α)) / (n.factorial : ℝ)

private theorem choose_product {K : Type*} [Field K] [CharZero K] (a : K) (n : ℕ) :
    Ring.choose a n = (∏ j ∈ range n, (a - (j : K))) / (n.factorial : K) := by
  have h : (descPochhammer ℤ n).smeval a = ∏ j ∈ range n, (a - (j : K)) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [descPochhammer_succ_right, Polynomial.smeval_mul, prod_range_succ, ih]
      congr 1
      simp [Polynomial.smeval_natCast]
  rw [Ring.choose_eq_smul, h, smul_eq_mul, div_eq_mul_inv, mul_comm]

/-- Exact Taylor series on the disk in Definition 4.1 (hence the coefficient
formula in (4.1)), not merely an algebraically defined coefficient sequence.
Math Workspace anchor: h-3fb646c75f9beafc -/
theorem realPowerGerm_series (α : ℝ) :
    HasFPowerSeriesOnBall (realPowerGerm α)
      (FormalMultilinearSeries.ofScalars ℂ fun n => (realPowerCoeff α n : ℂ)) 0 1 := by
  have h := Complex.one_add_cpow_hasFPowerSeriesOnBall_zero (a := (α : ℂ))
  change HasFPowerSeriesOnBall _ (FormalMultilinearSeries.ofScalars ℂ
      (fun n => Ring.choose (α : ℂ) n)) 0 1 at h
  have h' : HasFPowerSeriesOnBall (fun x : ℂ => (1 + x) ^ (α : ℂ))
      (FormalMultilinearSeries.ofScalars ℂ (fun n => Ring.choose (α : ℂ) n))
      ((-ContinuousLinearMap.id ℂ ℂ) 0) 1 := by simpa using h
  have hh := h'.compContinuousLinearMap
  rw [FormalMultilinearSeries.ofScalars_comp_neg_id] at hh
  have hcoeff : (fun k => (-1 : ℂ)^k * Ring.choose (α : ℂ) k) =
      (fun k => (realPowerCoeff α k : ℂ)) := by
    funext n
    rw [choose_product, realPowerCoeff]
    push_cast
    rw [← mul_div_assoc, ← (by simp : (-1 : ℂ)^#(range n) = (-1 : ℂ)^n), ← Finset.prod_neg]
    congr 1
    apply Finset.prod_congr rfl
    intro j hj
    ring
  rw [hcoeff] at hh
  apply HasFPowerSeriesOnBall.congr (by simpa [enorm_neg, enorm_eq_nnnorm, ContinuousLinearMap.nnnorm_id] using hh)
  intro z hz
  change (1 + -z) ^ (α : ℂ) = realPowerGerm α z
  have hn : 1 - z ≠ 0 := by
    have hz' : ‖z‖ < 1 := by simpa [← ENNReal.ofReal_one, Metric.eball_ofReal] using hz
    intro he
    have : z = 1 := by linear_combination -he
    rw [this, norm_one] at hz'
    exact (lt_irrefl 1 hz')
  rw [← sub_eq_add_neg, Complex.cpow_def, if_neg hn, realPowerGerm, mul_comm]

/-- Math Workspace anchor: h-3fb646c75f9beafc -/
theorem realPowerCoeff_signed_choose (α : ℝ) (n : ℕ) :
    realPowerCoeff α n = (-1 : ℝ)^n * Ring.choose α n := by
  rw [realPowerCoeff, choose_product, ← mul_div_assoc, ← (by simp : (-1 : ℝ)^#(range n) = (-1 : ℝ)^n), ← Finset.prod_neg]
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  ring

/-- Math Workspace anchor: h-3fb646c75f9beafc -/
theorem realPowerCoeff_nonzero (α : ℝ) (hα : ∀ k : ℤ, α ≠ (k : ℝ)) (n : ℕ) :
    realPowerCoeff α n ≠ 0 := by
  apply div_ne_zero _ (by positivity)
  apply Finset.prod_ne_zero_iff.mpr
  intro j hj
  exact sub_ne_zero.mpr (by simpa using (hα (j : ℤ)).symm)

/-- Math Workspace anchor: h-3fb646c75f9beafc -/
theorem realPowerCoeff_pos_of_negative (α : ℝ) (hα : α < 0) (n : ℕ) :
    0 < realPowerCoeff α n := by
  exact div_pos (Finset.prod_pos fun j _ => sub_pos.mpr (lt_of_lt_of_le hα (Nat.cast_nonneg j)))
    (by positivity)

/-- The sign formula, expressed without a sign-function convention:
multiplying by (-1) to the prescribed power gives a strictly positive number.
Math Workspace anchor: h-3fb646c75f9beafc -/
theorem realPowerCoeff_sign (α : ℝ) (m : ℕ) (hm : (m : ℝ) < α)
    (hm' : α < (m : ℝ) + 1) (n : ℕ) :
    0 < (-1 : ℝ)^(min n (m+1)) * realPowerCoeff α n := by
  let k := min n (m+1)
  have hk : k ≤ n := Nat.min_le_left ..
  have hkm : k ≤ m+1 := Nat.min_le_right ..
  rw [realPowerCoeff, ← mul_div_assoc]
  refine div_pos ?_ (by positivity)
  change 0 < (-1 : ℝ)^k * ∏ j ∈ range n, ((j : ℝ) - α)
  rw [show n = k+(n-k) by omega, Finset.prod_range_add, ← mul_assoc]
  have hsign : (-1 : ℝ)^k * ∏ j ∈ range k, ((j : ℝ) - α) =
      ∏ j ∈ range k, (α - (j : ℝ)) := by
    rw [← (by simp : (-1 : ℝ)^#(range k) = (-1 : ℝ)^k), ← Finset.prod_neg]
    apply Finset.prod_congr rfl
    intro j hj
    ring
  rw [hsign]
  refine mul_pos (Finset.prod_pos ?_) (Finset.prod_pos ?_)
  · intro j hj
    apply sub_pos.mpr
    apply lt_of_le_of_lt _ hm
    exact_mod_cast (by have := Finset.mem_range.mp hj; omega : j ≤ m)
  · intro j hj
    have hj' := Finset.mem_range.mp hj
    have hk' : k = m+1 := by dsimp [k] at *; omega
    apply sub_pos.mpr
    apply lt_of_lt_of_le hm'
    rw [← Nat.cast_one, ← Nat.cast_add]
    exact_mod_cast (by omega : m+1 ≤ k+j)

private theorem gamma_product (α : ℝ) (hα : ∀ k : ℤ, α ≠ (k : ℝ)) (n : ℕ) :
    Real.Gamma ((n : ℝ)-α) = Real.Gamma (-α) * ∏ j ∈ range n, ((j : ℝ)-α) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hn : (n : ℝ) - α ≠ 0 := sub_ne_zero.mpr (by simpa using (hα (n : ℤ)).symm)
    rw [Nat.cast_succ, show (n : ℝ) + 1 - α = ((n : ℝ)-α)+1 by ring,
      Real.Gamma_add_one hn, ih, Finset.prod_range_succ]
    ring

/-- Math Workspace anchor: h-2324dbad46aa5a89 -/
theorem realPowerCoeff_gamma (α : ℝ) (hα : ∀ k : ℤ, α ≠ (k : ℝ)) (n : ℕ) :
    realPowerCoeff α n = Real.Gamma ((n : ℝ)-α) /
      (Real.Gamma (-α) * Real.Gamma ((n : ℝ)+1)) := by
  have hg : Real.Gamma (-α) ≠ 0 := Real.Gamma_ne_zero (by
    intro m he
    apply hα (m : ℤ)
    simpa using neg_injective he)
  rw [realPowerCoeff, gamma_product α hα, Real.Gamma_nat_eq_factorial]
  field_simp


/-- The exact adjacent-term recurrence for every real parameter, including
integer parameters where some later coefficients vanish. -/
theorem realPowerCoeff_succ (α : ℝ) (n : ℕ) :
    realPowerCoeff α (n+1) = ((n : ℝ)-α) / ((n : ℝ)+1) * realPowerCoeff α n := by
  rw [realPowerCoeff, realPowerCoeff, Finset.prod_range_succ, Nat.factorial_succ]
  push_cast
  field_simp

theorem realPowerCoeff_shift_exact (α : ℝ) (n : ℕ) :
    realPowerCoeff (α+1) (n+1) =
      realPowerCoeff α (n+1) - realPowerCoeff α n ∧
    realPowerCoeff (α+1) (n+1) =
      -(α+1)/((n : ℝ)+1) * realPowerCoeff α n := by
  have h : realPowerCoeff (α+1) (n+1) =
      -(α+1)/((n : ℝ)+1) * realPowerCoeff α n := by
    rw [realPowerCoeff, realPowerCoeff, Finset.prod_range_succ', Nat.factorial_succ]
    push_cast
    have hp : ∏ j ∈ range n, ((j : ℝ)+1-(α+1)) = ∏ j ∈ range n, ((j : ℝ)-α) := by
      apply Finset.prod_congr rfl
      intro _ _
      ring
    rw [hp]
    field_simp
    ring
  refine ⟨?_, h⟩
  rw [h, realPowerCoeff_succ]
  field_simp
  ring

/-- The exact conclusion of Exercise 4.2, in its stated form n ≥ 1.
Math Workspace anchor: h-4dd2803eeda937a9 -/
theorem realPowerCoeff_shift (α : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    realPowerCoeff (α+1) n = realPowerCoeff α n - realPowerCoeff α (n-1) ∧
    realPowerCoeff (α+1) n = -(α+1)/(n : ℝ) * realPowerCoeff α (n-1) := by
  cases n with
  | zero => omega
  | succ n => simpa using realPowerCoeff_shift_exact α n

/-- Analytic identity behind the exact difference formula.
Math Workspace anchor: h-4dd2803eeda937a9 -/
theorem realPowerGerm_shift (α : ℝ) (z : ℂ) (hz : ‖z‖ < 1) :
    realPowerGerm (α+1) z = (1-z) * realPowerGerm α z := by
  have hn : 1-z ≠ 0 := by
    intro he
    have : z = 1 := by linear_combination -he
    rw [this, norm_one] at hz
    exact (lt_irrefl 1 hz)
  rw [realPowerGerm, realPowerGerm]
  push_cast
  rw [add_mul, Complex.exp_add, one_mul, Complex.exp_log hn, mul_comm]

/-- The exercise explicitly instructs using Theorem 4.6 only at the parameter α.
Here the consequence of that theorem needed by the exercise is an explicit
hypothesis, not a new axiom or a claim that Stirling's estimate is already proved.
Math Workspace anchor: h-4dd2803eeda937a9 -/
theorem realPowerCoeff_shift_limit (α : ℝ) (hα : ∀ k : ℤ, α ≠ (k : ℝ))
    (hlim : Tendsto (fun n : ℕ => (n : ℝ)^(α+1) * realPowerCoeff α n)
      atTop (𝓝 (1 / Real.Gamma (-α)))) :
    Tendsto (fun n : ℕ => (n : ℝ)^(α+2) * realPowerCoeff (α+1) n)
      atTop (𝓝 (1 / Real.Gamma (-α-1))) := by
  have hh : -α-1 ≠ 0 := by
    intro he
    apply hα (-1)
    push_cast
    linarith
  have hshift : Real.Gamma (-α) = (-α-1)*Real.Gamma (-α-1) := by
    rw [← Real.Gamma_add_one hh]
    congr 1
    ring
  have hg : Real.Gamma (-α-1) ≠ 0 := by
    apply Real.Gamma_ne_zero
    intro m h
    apply hα ((m : ℤ)-1)
    push_cast
    linarith
  have hconst : -(α+1)*(1/Real.Gamma (-α)) = 1/Real.Gamma (-α-1) := by
    rw [hshift]
    field_simp
    ring
  have hr : Tendsto (fun n : ℕ => ((n : ℝ)+1)/(n : ℝ)) atTop (𝓝 (1:ℝ)) := by
    have h := (show Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 1) from tendsto_const_nhds).add (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
    refine (show Tendsto (fun n : ℕ => 1+1/(n : ℝ)) atTop (𝓝 1) by simpa using h).congr' ?_
    filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    field_simp
  have hr' : Tendsto (fun n : ℕ => (((n : ℝ)+1)/(n : ℝ))^(α+1)) atTop (𝓝 1) := by
    simpa using hr.rpow tendsto_const_nhds (Or.inl one_ne_zero : (1:ℝ) ≠ 0 ∨ 0 < α+1)
  have hf := (hr'.mul hlim).const_mul (-(α+1))
  rw [one_mul, hconst] at hf
  apply (tendsto_add_atTop_iff_nat 1).mp
  refine hf.congr' ?_
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hs : 0 < (n : ℝ)+1 := by positivity
  rw [Nat.cast_add, Nat.cast_one]
  change -(α+1) * ((((n : ℝ)+1)/(n : ℝ))^(α+1) *
      ((n : ℝ)^(α+1) * realPowerCoeff α n)) =
    ((n : ℝ)+1)^(α+2) * realPowerCoeff (α+1) (n+1)
  rw [(realPowerCoeff_shift_exact α n).2, Real.div_rpow (le_of_lt hs) (le_of_lt hn')]
  have hp : ((n : ℝ)+1)^(α+2) = ((n : ℝ)+1)^(α+1) * ((n : ℝ)+1) := by
    rw [show α+2 = (α+1)+1 by ring, Real.rpow_add hs, Real.rpow_one]
  rw [hp]
  field_simp [Real.rpow_ne_zero _ hn'.ne']


/-- The normalized limit (but not the O(1/n) remainder) of Theorem 4.6.
Euler's Gamma limit supplies an independent exact proof of the limit.
Math Workspace anchor: h-68a513d06fc7ea5e -/
theorem realPowerCoeff_scaled_limit (α : ℝ) (hα : ∀ k : ℤ, α ≠ (k : ℝ)) :
    Tendsto (fun n : ℕ => (n : ℝ)^(α+1)*realPowerCoeff α n) atTop
      (𝓝 (1 / Real.Gamma (-α))) := by
  have hg : Real.Gamma (-α) ≠ 0 := Real.Gamma_ne_zero (by
    intro m he; apply hα (m : ℤ); simpa using neg_injective he)
  have h := (Real.GammaSeq_tendsto_Gamma (-α)).inv₀ hg
  have hratio : Tendsto (fun n : ℕ => 1-α/(n : ℝ)) atTop (𝓝 (1:ℝ)) := by
    simpa using (show Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 1) from tendsto_const_nhds).sub
      (tendsto_const_div_atTop_nhds_zero_nat α)
  have him : Tendsto (fun n : ℕ => (Real.GammaSeq (-α) n)⁻¹ / (1-α/(n : ℝ))) atTop
      (𝓝 ((Real.Gamma (-α))⁻¹ / 1)) := h.div hratio one_ne_zero
  rw [div_one, ← one_div] at him
  refine him.congr' ?_
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have ha : (n : ℝ)-α ≠ 0 := sub_ne_zero.mpr (by simpa using (hα (n : ℤ)).symm)
  have hrat : 1-α/(n : ℝ) ≠ 0 := by
    intro h0
    apply ha
    field_simp at h0
    linarith
  have hprod : (∏ j ∈ range (n+1), (-α+(j : ℝ))) =
      (∏ j ∈ range n, ((j : ℝ)-α)) * ((n : ℝ)-α) := by
    rw [Finset.prod_range_succ]
    congr 1
    · apply Finset.prod_congr rfl
      intro j hj
      ring
    · ring
  rw [Real.GammaSeq, hprod, realPowerCoeff, inv_div, Real.rpow_neg hn'.le,
    Real.rpow_add hn' α 1, Real.rpow_one]
  field_simp [Real.rpow_ne_zero _ hn'.ne']

/-- Exercise 4.2, now without assuming the normalized input limit.
Math Workspace anchor: h-4dd2803eeda937a9 -/
theorem realPowerCoeff_shift_limit_unconditional (α : ℝ)
    (hα : ∀ k : ℤ, α ≠ (k : ℝ)) :
    Tendsto (fun n : ℕ => (n : ℝ)^(α+2)*realPowerCoeff (α+1) n)
      atTop (𝓝 (1 / Real.Gamma (-α-1))) :=
  realPowerCoeff_shift_limit α hα (realPowerCoeff_scaled_limit α hα)


/-- Math Workspace anchor: h-68a513d06fc7ea5e -/
theorem gamma_leading_constant_pos (α : ℝ) (hα : α < 0) :
    0 < 1 / Real.Gamma (-α) :=
  one_div_pos.mpr (Real.Gamma_pos_of_pos (neg_pos.mpr hα))

/-- Math Workspace anchor: h-68a513d06fc7ea5e -/
theorem gamma_leading_constant_sign (α : ℝ) (hα : ∀ k : ℤ, α ≠ (k : ℝ))
    (m : ℕ) (hm : (m:ℝ) < α) (hm' : α < (m:ℝ)+1) :
    0 < (-1 : ℝ)^(m+1) * (1 / Real.Gamma (-α)) := by
  have hp := realPowerCoeff_sign α m hm hm' (m+1)
  rw [min_self, realPowerCoeff_gamma α hα] at hp
  have hp' : 0 < Real.Gamma (((m+1 : ℕ) : ℝ)-α) := by
    apply Real.Gamma_pos_of_pos
    push_cast
    linarith
  rw [Real.Gamma_nat_eq_factorial] at hp
  have hf : 0 < (((m+1).factorial : ℕ) : ℝ) := by positivity
  have he : (-1 : ℝ)^(m+1) *
      (Real.Gamma (((m+1 : ℕ) : ℝ)-α) / (Real.Gamma (-α)*(((m+1).factorial : ℕ) : ℝ))) =
      ((-1 : ℝ)^(m+1) * (1 / Real.Gamma (-α))) *
      (Real.Gamma (((m+1 : ℕ) : ℝ)-α) / (((m+1).factorial : ℕ) : ℝ)) := by
    ring
  rw [he] at hp
  exact pos_of_mul_pos_left hp (div_nonneg hp'.le hf.le)

/-- Math Workspace anchor: h-68a513d06fc7ea5e -/
theorem gamma_leading_constant_nonzero (α : ℝ) (hα : ∀ k : ℤ, α ≠ (k : ℝ)) :
    1/Real.Gamma (-α) ≠ 0 := by
  apply div_ne_zero one_ne_zero
  apply Real.Gamma_ne_zero
  intro m hm
  apply hα (m : ℤ)
  simpa using neg_injective hm

end MathLibrary.AnalyticCombinatorics
