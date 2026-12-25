import MathLibrary.Probability.NormalLimits.ImaginaryExponentialBound
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

open Complex Filter Set
open scoped Topology

namespace MathLibrary.Probability.NormalLimits

/-- The characteristic factor of a centered Bernoulli variable. -/
noncomputable def centeredBernoulliPhase (p s : ℝ) : ℂ :=
  (↑(1-p : ℝ) : ℂ) * exp (↑(-p*s : ℝ) * I) +
    (p : ℂ) * exp (↑((1-p)*s : ℝ) * I)

theorem centeredBernoulliPhase_remainder {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) (s : ℝ) :
    ‖centeredBernoulliPhase p s - 1 + ↑(s^2*p*(1-p)/2 : ℝ)‖ ≤
      |s|^3*p*(1-p)/6 := by
  let q := 1-p
  let r := fun x : ℝ => exp ((x : ℂ)*I) - 1 - (x : ℂ)*I + (x : ℂ)^2/2
  have hq : 0 ≤ q := sub_nonneg.mpr hp.2
  have hWeighted : centeredBernoulliPhase p s - 1 + ↑(s^2*p*(1-p)/2 : ℝ) =
      (q : ℂ) * r (-p*s) + (p : ℂ) * r (q*s) := by
    dsimp only [q, r, centeredBernoulliPhase]
    push_cast
    ring
  have hSq : p^2+q^2 ≤ 1 := by
    dsimp only [q] at hq ⊢
    nlinarith [mul_nonneg hp.1 hq]
  rw [hWeighted]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg hq, abs_of_nonneg hp.1]
  calc
    q*‖r (-p*s)‖ + p*‖r (q*s)‖ ≤ q*(|-p*s|^3/6) + p*(|q*s|^3/6) :=
      add_le_add (mul_le_mul_of_nonneg_left (norm_imaginary_exp_quadratic_remainder _) hq)
        (mul_le_mul_of_nonneg_left (norm_imaginary_exp_quadratic_remainder _) hp.1)
    _ = (|s|^3*p*q/6)*(p^2+q^2) := by
      rw [abs_mul, abs_neg, abs_of_nonneg hp.1, abs_mul, abs_of_nonneg hq]
      ring
    _ ≤ (|s|^3*p*q/6)*1 :=
      mul_le_mul_of_nonneg_left hSq (div_nonneg (mul_nonneg (mul_nonneg (by positivity) hp.1) hq) (by norm_num))
    _ = _ := by simp [q]

/-- Multiplying the one-factor remainder by the sample count leaves a bound proportional
to the reciprocal standard deviation. -/
theorem centeredBernoulliPhase_standardized_bound {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1)
    {n : ℕ} (hn : 0 < n) (t : ℝ) :
    let σ := Real.sqrt ((n : ℝ)*p*(1-p))
    ‖(n : ℂ) * (centeredBernoulliPhase p (t/σ)-1) + ↑(t^2/2 : ℝ)‖ ≤ |t|^3/(6*σ) := by
  let σ := Real.sqrt ((n : ℝ)*p*(1-p))
  let s := t/σ
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hq : 0 < 1-p := sub_pos.mpr hp.2
  have hv : 0 < (n : ℝ)*p*(1-p) := mul_pos (mul_pos hn' hp.1) hq
  have hσ : 0 < σ := Real.sqrt_pos.2 hv
  have hSq : σ^2 = (n : ℝ)*p*(1-p) := Real.sq_sqrt hv.le
  have hScale : (n : ℝ)*(s^2*p*(1-p)/2) = t^2/2 := by
    calc
      _ = (t^2*(n : ℝ)*p*(1-p))/(σ^2*2) := by dsimp only [s]; ring
      _ = (t^2*σ^2)/(σ^2*2) := by rw [hSq]; ring
      _ = _ := by field_simp [hσ.ne']
  have he : (n : ℂ)*(centeredBernoulliPhase p s-1) + ↑(t^2/2 : ℝ) =
      (n : ℂ)*(centeredBernoulliPhase p s-1+↑(s^2*p*(1-p)/2 : ℝ)) := by
    rw [← hScale]
    push_cast
    ring
  change ‖(n : ℂ)*(centeredBernoulliPhase p s-1) + ↑(t^2/2 : ℝ)‖ ≤ _
  rw [he, norm_mul, Complex.norm_natCast]
  calc
    _ ≤ (n : ℝ)*(|s|^3*p*(1-p)/6) :=
      mul_le_mul_of_nonneg_left (centeredBernoulliPhase_remainder ⟨hp.1.le,hp.2.le⟩ s) hn'.le
    _ = (|t|^3*((n : ℝ)*p*(1-p)))/(σ^3*6) := by
      dsimp only [s]
      rw [abs_div, abs_of_pos hσ, div_pow]
      ring
    _ = (|t|^3*σ^2)/(σ^3*6) := by rw [hSq]
    _ = _ := by field_simp [hσ.ne']; ring

/-- The same phase argument applies to a triangular array whenever the count variance diverges. -/
theorem centeredBernoulliPhase_tendsto_pow {p : ℕ → ℝ} (hp : ∀ᶠ n in atTop, p n ∈ Ioo (0 : ℝ) 1)
    (hVar : Tendsto (fun n : ℕ => (n : ℝ)*p n*(1-p n)) atTop atTop) (t : ℝ) :
    Tendsto (fun n : ℕ => centeredBernoulliPhase (p n)
        (t/Real.sqrt ((n : ℝ)*p n*(1-p n))) ^ n) atTop (𝓝 (exp (↑(-(t^2/2) : ℝ) : ℂ))) := by
  let a := fun n : ℕ => centeredBernoulliPhase (p n) (t/Real.sqrt ((n : ℝ)*p n*(1-p n)))
  have hScale : Tendsto (fun n : ℕ => 6*Real.sqrt ((n : ℝ)*p n*(1-p n))) atTop atTop := by
    exact (tendsto_const_mul_atTop_of_pos (by norm_num : (0 : ℝ) < 6)).2
      (Real.tendsto_sqrt_atTop.comp hVar)
  have hUpper : Tendsto (fun n : ℕ => |t|^3/(6*Real.sqrt ((n : ℝ)*p n*(1-p n)))) atTop (𝓝 0) := by
    have hInv := tendsto_inv_atTop_zero.comp hScale
    simpa only [div_eq_mul_inv, mul_zero] using (tendsto_const_nhds (x := |t|^3)).mul hInv
  have hFactor : Tendsto (fun n : ℕ => (n : ℂ)*(a n-1)) atTop (𝓝 (↑(-(t^2/2) : ℝ) : ℂ)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hUpper
      (Eventually.of_forall (fun n => norm_nonneg _)) ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ), hp] with n hn hnP
    change ‖(n : ℂ)*(a n-1) - ((-(t^2/2) : ℝ) : ℂ)‖ ≤ _
    rw [Complex.ofReal_neg, sub_neg_eq_add]
    exact centeredBernoulliPhase_standardized_bound hnP hn t
  have hPow := Complex.tendsto_one_add_pow_exp_of_tendsto hFactor
  have hEq (n : ℕ) : 1+(a n-1)=a n := by ring
  simpa only [hEq] using hPow

/-- The specific probability sequence in the exercise is interior from n=2 onward. -/
theorem reciprocalSquareRoot_probability_mem (n : ℕ) (hn : 2 ≤ n) :
    (Real.sqrt (n : ℝ))⁻¹ ∈ Ioo (0 : ℝ) 1 := by
  have hn' : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hs : 1 < Real.sqrt (n : ℝ) := by
    simpa only [Real.sqrt_one] using Real.sqrt_lt_sqrt (show (0 : ℝ) ≤ 1 by norm_num) hn'
  have hp : 0 < Real.sqrt (n : ℝ) := zero_lt_one.trans hs
  exact ⟨inv_pos.mpr hp, (inv_lt_one₀ hp).mpr hs⟩

/-- For p = 1/√n the count variance is √n−1 at positive indices and tends to infinity. -/
theorem reciprocalSquareRoot_count_variance_tendsto :
    Tendsto (fun n : ℕ => (n : ℝ)*(Real.sqrt (n : ℝ))⁻¹*(1-(Real.sqrt (n : ℝ))⁻¹)) atTop atTop := by
  have hsqrt : Tendsto (fun n : ℕ => Real.sqrt (n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hMinus : Tendsto (fun n : ℕ => Real.sqrt (n : ℝ)-1) atTop atTop := by
    apply tendsto_atTop.mpr
    intro b
    filter_upwards [hsqrt.eventually (eventually_ge_atTop (b+1))] with n hn
    have hn' : b+1 ≤ Real.sqrt (n : ℝ) := hn
    linarith
  refine hMinus.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  let r := Real.sqrt (n : ℝ)
  have hr : 0 < r := Real.sqrt_pos.mpr hn'
  change r-1 = (n : ℝ)*r⁻¹*(1-r⁻¹)
  rw [← Real.sq_sqrt hn'.le]
  change r-1 = r^2*r⁻¹*(1-r⁻¹)
  field_simp [hr.ne']

end MathLibrary.Probability.NormalLimits
