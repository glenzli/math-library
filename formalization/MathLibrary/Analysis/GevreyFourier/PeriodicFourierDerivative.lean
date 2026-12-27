import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

namespace MathLibrary.Analysis

open MeasureTheory Set
open scoped ContDiff ENat

local notation "τ" => (2 * Real.pi)
local notation "C₂π" => (fourierCoeffOn (by positivity : (0 : ℝ) < 2 * Real.pi))

private theorem periodic_iteratedDeriv_complex {f : ℝ → ℂ} {T : ℝ}
    (hPeriodic : Function.Periodic f T) (n : ℕ) :
    Function.Periodic (iteratedDeriv n f) T := by
  intro x
  have hTranslated : (fun t => f (t + T)) = f := funext hPeriodic
  have hDerivative := congrFun (iteratedDeriv_comp_add_const n f T) x
  simpa only [hTranslated] using hDerivative.symm

private theorem fourierCoeffOn_two_pi_deriv_step {f f' : ℝ → ℂ}
    (hEnd : f τ = f 0)
    (hDeriv : ∀ x : ℝ, HasDerivAt f (f' x) x)
    (hIntegrable : IntervalIntegrable f' volume 0 τ) (k : ℤ) :
    C₂π f' k = (Complex.I * (k : ℂ)) * C₂π f k := by
  by_cases hk : k = 0
  · subst k
    rw [fourierCoeffOn_eq_integral]
    simp only [neg_zero, fourier_zero, one_smul, Int.cast_zero, mul_zero, zero_mul]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hDeriv x) hIntegrable,
      hEnd, sub_self, smul_zero]
  · have hK : (k : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hk
    have hParts := fourierCoeffOn_of_hasDerivAt (by positivity : (0 : ℝ) < τ) hk
      (fun x _ => hDeriv x) hIntegrable
    simp only [hEnd, sub_self, mul_zero, zero_sub, Complex.ofReal_zero, sub_zero,
      Complex.ofReal_mul, Complex.ofReal_ofNat] at hParts
    field_simp [Real.pi_pos.ne', Complex.I_ne_zero, hK] at hParts
    rw [← hParts]
    ring

/-- The normalized Fourier coefficient over one `2π` period of the
`n`-th derivative is the original coefficient times `(ik)^n`. -/
theorem fourierCoeffOn_two_pi_iteratedDeriv {f : ℝ → ℂ} (hSmooth : ContDiff ℝ ∞ f)
    (hPeriodic : Function.Periodic f τ) (n : ℕ) (k : ℤ) :
    C₂π (iteratedDeriv n f) k = (Complex.I * (k : ℂ)) ^ n * C₂π f k := by
  induction n with
  | zero => simp only [iteratedDeriv_zero, pow_zero, one_mul]
  | succ n ih =>
      have hEnd : iteratedDeriv n f τ = iteratedDeriv n f 0 := by
        simpa only [zero_add] using periodic_iteratedDeriv_complex hPeriodic n 0
      have hDiff := hSmooth.differentiable_iteratedDeriv n
        (WithTop.coe_lt_coe.mpr (ENat.coe_lt_top n))
      have hDeriv (x : ℝ) : HasDerivAt (iteratedDeriv n f) (iteratedDeriv (n + 1) f x) x := by
        rw [iteratedDeriv_succ]
        exact (hDiff x).hasDerivAt
      have hInt : IntervalIntegrable (iteratedDeriv (n + 1) f) volume 0 τ :=
        (hSmooth.continuous_iteratedDeriv (n + 1)
          (WithTop.coe_le_coe.mpr le_top)).intervalIntegrable 0 τ
      rw [fourierCoeffOn_two_pi_deriv_step hEnd hDeriv hInt, ih, pow_succ]
      ring

/-- The norm of each normalized Fourier coefficient is bounded by a uniform
bound on the function over a full period. -/
theorem norm_fourierCoeffOn_two_pi_le_of_bound {f : ℝ → ℂ} {B : ℝ}
    (hB : ∀ t ∈ Icc (0 : ℝ) τ, ‖f t‖ ≤ B) (k : ℤ) :
    ‖C₂π f k‖ ≤ B := by
  have hτ : 0 < τ := by positivity
  rw [fourierCoeffOn_eq_integral, sub_zero, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (by positivity : 0 ≤ 1 / τ)]
  have hInt :
      ‖∫ t in 0..τ, fourier (-k) (t : AddCircle τ) • f t‖ ≤ B * τ := by
    have hNorm (t : ℝ) (ht : t ∈ Set.uIoc 0 τ) :
        ‖fourier (-k) (t : AddCircle τ) • f t‖ ≤ B := by
      rw [Set.uIoc_of_le hτ.le] at ht
      rw [norm_smul, fourier_apply, Circle.norm_coe, one_mul]
      exact hB t (Ioc_subset_Icc_self ht)
    simpa only [sub_zero, abs_of_pos hτ] using
      intervalIntegral.norm_integral_le_of_norm_le_const hNorm
  calc
    _ ≤ (1 / τ) * (B * τ) := mul_le_mul_of_nonneg_left hInt (by positivity)
    _ = B := by field_simp [Real.pi_pos.ne']

/-- A uniform bound for one full period of the `n`-th derivative controls
`|k|^n` times the coefficient at every integer frequency. -/
theorem abs_int_pow_mul_norm_fourierCoeffOn_two_pi_le {f : ℝ → ℂ}
    (hSmooth : ContDiff ℝ ∞ f) (hPeriodic : Function.Periodic f τ)
    {n : ℕ} {B : ℝ} (hB : ∀ t ∈ Icc (0 : ℝ) τ, ‖iteratedDeriv n f t‖ ≤ B) (k : ℤ) :
    |(k : ℝ)| ^ n * ‖C₂π f k‖ ≤ B := by
  have h := norm_fourierCoeffOn_two_pi_le_of_bound hB k
  rw [fourierCoeffOn_two_pi_iteratedDeriv hSmooth hPeriodic, norm_mul, norm_pow,
    norm_mul, Complex.norm_I, one_mul, Complex.norm_intCast] at h
  exact h

end MathLibrary.Analysis
