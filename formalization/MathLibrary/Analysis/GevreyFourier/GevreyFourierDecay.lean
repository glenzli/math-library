import MathLibrary.Analysis.GevreyFourier.FourierNormalization
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace MathLibrary.Analysis

open MeasureTheory Set
open scoped ContDiff ENat FourierTransform

/-- Optimizing over integral derivative orders gives a uniform stretched-exponential bound. -/
theorem exists_stretched_exp_bound_of_factorial_power_bounds {s A B : ℝ}
    (hs : 0 < s) (hA : 0 < A) (hB : 0 < B) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ {r u : ℝ}, 0 ≤ r →
      (∀ n : ℕ, r ^ n * u ≤ B * A ^ n * (n.factorial : ℝ) ^ s) →
      u ≤ C * Real.exp (-(c * r ^ (1 / s))) := by
  let c := (Real.log 2 / 2) / (2 * A) ^ (1 / s)
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨2 * B, c, by positivity, by dsimp [c]; positivity, ?_⟩
  intro r u hr hBound
  let R := (r / (2 * A)) ^ (1 / s)
  have hR : 0 ≤ R := Real.rpow_nonneg (by positivity) _
  have hExponent : c * r ^ (1 / s) = Real.log 2 / 2 * R := by
    dsimp [c, R]
    rw [Real.div_rpow hr (by positivity)]
    ring
  rw [hExponent]
  by_cases hLarge : 2 ≤ R
  · let n := ⌊R⌋₊
    have hn : (n : ℝ) ≤ R := Nat.floor_le hR
    have hFloor : R < (n : ℝ) + 1 := Nat.lt_floor_add_one R
    have hHalf : R / 2 ≤ (n : ℝ) := by linarith
    have hRpow : R ^ s = r / (2 * A) := by
      dsimp [R]
      rw [← Real.rpow_mul (by positivity), one_div, inv_mul_cancel₀ hs.ne', Real.rpow_one]
    have hrpos : 0 < r := by
      apply (div_pos_iff_of_pos_right (by positivity : (0 : ℝ) < 2 * A)).mp
      rw [← hRpow]
      exact Real.rpow_pos_of_pos (by linarith) _
    have hnBound : A * (n : ℝ) ^ s ≤ r / 2 := by
      calc
        A * (n : ℝ) ^ s ≤ A * R ^ s :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg n) hn hs.le) hA.le
        _ = r / 2 := by rw [hRpow]; field_simp
    have hFact : (n.factorial : ℝ) ^ s ≤ ((n : ℝ) ^ s) ^ n := by
      calc
        (n.factorial : ℝ) ^ s ≤ ((n : ℝ) ^ n) ^ s :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast n.factorial_le_pow) hs.le
        _ = ((n : ℝ) ^ s) ^ n := by
          rw [← Real.rpow_natCast (n : ℝ) n, ← Real.rpow_mul (Nat.cast_nonneg n),
            mul_comm (n : ℝ) s, Real.rpow_mul (Nat.cast_nonneg n), Real.rpow_natCast]
    have hOptimized : r ^ n * u ≤ B * (A * (n : ℝ) ^ s) ^ n := by
      rw [mul_pow, ← mul_assoc]
      exact (hBound n).trans (mul_le_mul_of_nonneg_left hFact (by positivity))
    have hRatio : (A * (n : ℝ) ^ s) / r ≤ 1 / 2 := by
      apply (div_le_iff₀ hrpos).mpr
      simpa only [div_eq_mul_inv, one_mul, mul_comm r] using hnBound
    calc
      u ≤ B * (A * (n : ℝ) ^ s) ^ n / r ^ n :=
        (le_div_iff₀ (pow_pos hrpos n)).mpr (by rwa [mul_comm u])
      _ = B * ((A * (n : ℝ) ^ s) / r) ^ n := by rw [div_pow, mul_div_assoc]
      _ ≤ B * (1 / 2 : ℝ) ^ n :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hRatio n) hB.le
      _ ≤ B * Real.exp (-(Real.log 2 / 2 * R)) := by
        apply mul_le_mul_of_nonneg_left _ hB.le
        calc
          (1 / 2 : ℝ) ^ n = Real.exp ((n : ℝ) * -Real.log 2) := by
            rw [Real.exp_nat_mul, Real.exp_neg, Real.exp_log (by norm_num), one_div]
          _ ≤ Real.exp (-(Real.log 2 / 2 * R)) := by
            apply Real.exp_le_exp.mpr
            nlinarith [mul_le_mul_of_nonneg_right hHalf hlog.le]
      _ ≤ 2 * B * Real.exp (-(Real.log 2 / 2 * R)) := by gcongr; linarith
  · have hZero : u ≤ B := by simpa using hBound 0
    have hExp : (1 / 2 : ℝ) ≤ Real.exp (-(Real.log 2 / 2 * R)) := by
      rw [show (1 / 2 : ℝ) = Real.exp (-Real.log 2) by
        rw [Real.exp_neg, Real.exp_log (by norm_num), one_div]]
      apply Real.exp_le_exp.mpr
      nlinarith [mul_le_mul_of_nonneg_right (le_of_not_ge hLarge) hlog.le]
    calc
      u ≤ B := hZero
      _ = (2 * B) * (1 / 2 : ℝ) := by ring
      _ ≤ (2 * B) * Real.exp (-(Real.log 2 / 2 * R)) :=
        mul_le_mul_of_nonneg_left hExp (by positivity)

private theorem norm_mul_rescaled_fourier_le_iterated_derivative {f : ℝ → ℂ}
    (hf : ContDiff ℝ ∞ f) (hfInt : ∀ n : ℕ, Integrable (iteratedDeriv n f))
    (n : ℕ) (ξ : ℝ) :
    |ξ| ^ n * ‖𝓕 f (ξ / (2 * Real.pi))‖ ≤ ∫ x, ‖iteratedDeriv n f x‖ := by
  have h := congrFun (Real.fourier_iteratedDeriv (n := n) hf (fun k _ => hfInt k) le_top)
    (ξ / (2 * Real.pi))
  have hScale : (2 : ℂ) * Real.pi * Complex.I * ((ξ / (2 * Real.pi) : ℝ) : ℂ) =
      (ξ : ℂ) * Complex.I := by
    push_cast
    field_simp [show (Real.pi : ℂ) ≠ 0 by exact_mod_cast Real.pi_ne_zero]
  simp only [hScale] at h
  have hNorm := congrArg norm h
  simp only [norm_smul, norm_pow, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    Complex.norm_I, mul_one] at hNorm
  rw [← hNorm]
  rw [Real.fourier_real_eq]
  simpa only [Circle.norm_smul] using
    norm_integral_le_integral_norm (fun x : ℝ => Real.fourierChar (-(x * (ξ / (2 * Real.pi)))) •
      iteratedDeriv n f x)

/-- The compactly supported Gevrey estimate gives stretched-exponential Fourier decay
for the convention with phase `-x ξ` and no normalization factor in front of the integral.

Math Workspace anchor: h-96eaff0a01ab03bb
-/
theorem exists_stretched_exp_fourier_bound {f : ℝ → ℂ} {s A C : ℝ}
    (hs : 1 ≤ s) (hA : 0 < A) (hC : 0 < C) (hf : ContDiff ℝ ∞ f)
    (hSupp : HasCompactSupport f)
    (hG : ∀ (n : ℕ) (x : ℝ), ‖iteratedDeriv n f x‖ ≤ C * A ^ n * (n.factorial : ℝ) ^ s) :
    ∃ C₁ c₁ : ℝ, 0 < C₁ ∧ 0 < c₁ ∧ ∀ ξ : ℝ,
      ‖∫ x : ℝ, Complex.exp (-(x : ℂ) * ξ * Complex.I) * f x‖ ≤
        C₁ * Real.exp (-(c₁ * |ξ| ^ (1 / s))) := by
  obtain ⟨a, ha⟩ := hSupp.bddBelow
  obtain ⟨b, hb⟩ := hSupp.bddAbove
  have hSupport (n : ℕ) : tsupport (iteratedDeriv n f) ⊆ Icc a b := by
    induction n with
    | zero =>
      rw [iteratedDeriv_zero]
      exact fun _ hx => ⟨ha hx, hb hx⟩
    | succ n ih =>
      rw [iteratedDeriv_succ]
      exact tsupport_deriv_subset.trans ih
  have hInt (n : ℕ) : Integrable (iteratedDeriv n f) :=
    (hf.continuous_iteratedDeriv n (WithTop.coe_le_coe.mpr le_top)).integrable_of_hasCompactSupport
      (isCompact_Icc.of_isClosed_subset isClosed_closure (hSupport n))
  let B := max (b - a) 1 * C
  have hB : 0 < B := mul_pos (lt_of_lt_of_le zero_lt_one (le_max_right _ _)) hC
  have hL1 (n : ℕ) : (∫ x, ‖iteratedDeriv n f x‖) ≤ B * A ^ n * (n.factorial : ℝ) ^ s := by
    let D := C * A ^ n * (n.factorial : ℝ) ^ s
    have hDom (x : ℝ) : ‖iteratedDeriv n f x‖ ≤ (Icc a b).indicator (fun _ => D) x := by
      by_cases hx : x ∈ Icc a b
      · simpa only [indicator_of_mem hx] using hG n x
      · have hz : x ∉ Function.support (iteratedDeriv n f) :=
          fun hsx => hx (hSupport n (subset_tsupport _ hsx))
        rw [indicator_of_notMem hx, Function.notMem_support.mp hz, norm_zero]
    have hFinite : volume (Icc a b) ≠ ⊤ := isCompact_Icc.measure_lt_top.ne
    have hDomInt : Integrable ((Icc a b).indicator (fun _ => D)) :=
      (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const hFinite)
    calc
      (∫ x, ‖iteratedDeriv n f x‖) ≤ ∫ x, (Icc a b).indicator (fun _ => D) x :=
        integral_mono (hInt n).norm hDomInt hDom
      _ = max (b - a) 0 * D := by
        rw [integral_indicator measurableSet_Icc, setIntegral_const, Real.volume_real_Icc, smul_eq_mul]
      _ ≤ max (b - a) 1 * D := mul_le_mul_of_nonneg_right (max_le_max_left _ zero_le_one) (by
        dsimp [D]
        positivity)
      _ = B * A ^ n * (n.factorial : ℝ) ^ s := by simp only [D, B, mul_assoc]
  obtain ⟨C₁, c₁, hC₁, hc₁, hOpt⟩ :=
    exists_stretched_exp_bound_of_factorial_power_bounds (zero_lt_one.trans_le hs) hA hB
  refine ⟨C₁, c₁, hC₁, hc₁, fun ξ => ?_⟩
  rw [← fourier_rescaled_eq_integral]
  exact hOpt (abs_nonneg ξ) fun n =>
    (norm_mul_rescaled_fourier_le_iterated_derivative hf hInt n ξ).trans (hL1 n)

end MathLibrary.Analysis
