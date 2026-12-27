import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace MathLibrary.Analysis

open MeasureTheory Set

/-- The full real-line moment of a positive stretched exponential is integrable and
has the Gamma integral obtained by splitting at zero. -/
theorem stretched_exp_moment_integrable_and_integral_eq {c β : ℝ}
    (hc : 0 < c) (hβ : 0 < β) (n : ℕ) :
    Integrable (fun x : ℝ => |x| ^ n * Real.exp (-c * |x| ^ β)) ∧
      (∫ x : ℝ, |x| ^ n * Real.exp (-c * |x| ^ β)) =
        2 * (c ^ (-((n : ℝ) + 1) / β) * (1 / β) * Real.Gamma (((n : ℝ) + 1) / β)) := by
  have hIntegral : (∫ x : ℝ, |x| ^ n * Real.exp (-c * |x| ^ β)) =
      2 * (c ^ (-((n : ℝ) + 1) / β) * (1 / β) * Real.Gamma (((n : ℝ) + 1) / β)) := by
    calc
      _ = 2 * ∫ x in Ioi (0 : ℝ), x ^ n * Real.exp (-c * x ^ β) := integral_comp_abs
      _ = _ := by
        have hGamma := integral_rpow_mul_exp_neg_mul_rpow (q := (n : ℝ))
          hβ (neg_one_lt_zero.trans_le (Nat.cast_nonneg n)) hc
        simpa only [Real.rpow_natCast] using congrArg (fun z : ℝ => 2 * z) hGamma
  have hPos : 0 < ∫ x : ℝ, |x| ^ n * Real.exp (-c * |x| ^ β) := by
    rw [hIntegral]
    exact mul_pos two_pos
      (mul_pos (mul_pos (Real.rpow_pos_of_pos hc _) (one_div_pos.mpr hβ))
        (Real.Gamma_pos_of_pos (div_pos (by positivity) hβ)))
  exact ⟨Integrable.of_integral_ne_zero hPos.ne', hIntegral⟩

/-- The nonnegative exponential series bounds every stretched-exponential power with
one factorial estimate, including the zero-th power. -/
theorem stretched_exp_power_le_factorial {b s r : ℝ}
    (hb : 0 < b) (hs : 0 < s) (hr : 0 ≤ r) (n : ℕ) :
    r ^ n * Real.exp (-b * r ^ (1 / s)) ≤
      ((s / b) ^ s) ^ n * (n.factorial : ℝ) ^ s := by
  let t := r ^ (1 / s)
  let rate := b / s
  have hRate : 0 < rate := div_pos hb hs
  have ht : 0 ≤ t := Real.rpow_nonneg hr _
  have hBase : 0 ≤ rate * t := mul_nonneg hRate.le ht
  have hFac : 0 < (n.factorial : ℝ) := by positivity
  have hSeries : (rate * t) ^ n * Real.exp (-(rate * t)) ≤ (n.factorial : ℝ) := by
    rw [Real.exp_neg, ← div_eq_mul_inv]
    apply (div_le_iff₀ (Real.exp_pos _)).mpr
    rw [mul_comm (n.factorial : ℝ) (Real.exp (rate * t))]
    exact (div_le_iff₀ hFac).mp (Real.pow_div_factorial_le_exp (rate * t) hBase n)
  have hRaised := Real.rpow_le_rpow (by positivity) hSeries hs.le
  have hBasePower : (rate * t) ^ s = rate ^ s * r := by
    rw [Real.mul_rpow hRate.le ht]
    dsimp [t]
    rw [← Real.rpow_mul hr, show 1 / s * s = 1 by field_simp, Real.rpow_one]
  have hPower : ((rate * t) ^ n) ^ s = (rate ^ s) ^ n * r ^ n := by
    rw [← Real.rpow_natCast_mul hBase, mul_comm (n : ℝ), Real.rpow_mul_natCast hBase,
      hBasePower, mul_pow]
  have hExp : (Real.exp (-(rate * t))) ^ s = Real.exp (-b * t) := by
    rw [← Real.exp_mul]
    congr 1
    dsimp [rate]
    field_simp
  rw [Real.mul_rpow (pow_nonneg hBase n) (Real.exp_pos _).le, hPower, hExp] at hRaised
  have hDiv : r ^ n * Real.exp (-b * t) ≤ (n.factorial : ℝ) ^ s / (rate ^ s) ^ n := by
    apply (le_div_iff₀ (pow_pos (Real.rpow_pos_of_pos hRate _) n)).mpr
    simpa only [mul_assoc, mul_left_comm, mul_comm] using hRaised
  have hInverse : (rate ^ s)⁻¹ = (s / b) ^ s := by
    rw [← Real.inv_rpow hRate.le]
    dsimp [rate]
    rw [inv_div]
  rw [div_eq_mul_inv, ← inv_pow, hInverse, mul_comm ((n.factorial : ℝ) ^ s)] at hDiv
  exact hDiv

/-- One exponential-factorial estimate controls the real Fourier moments of a
stretched-exponential majorant.

Math Workspace anchor: h-daa85f2065cb71d7
-/
theorem stretched_exp_moment_bound {c s : ℝ} (hc : 0 < c) (hs : 1 ≤ s) :
    ∃ C A : ℝ, 0 < C ∧ 0 < A ∧ ∀ n : ℕ,
      (∀ x : ℝ, 0 ≤ |x| ^ n * Real.exp (-c * |x| ^ (1 / s))) ∧
      Measurable (fun x : ℝ => |x| ^ n * Real.exp (-c * |x| ^ (1 / s))) ∧
      Integrable (fun x : ℝ => |x| ^ n * Real.exp (-c * |x| ^ (1 / s))) ∧
      (∫ x : ℝ, |x| ^ n * Real.exp (-c * |x| ^ (1 / s))) ≤
        C * A ^ n * (n.factorial : ℝ) ^ s := by
  have hsPos : 0 < s := lt_of_lt_of_le zero_lt_one hs
  let b := c / 2
  let p := 1 / s
  let A := (s / b) ^ s
  let C := ∫ x : ℝ, Real.exp (-b * |x| ^ p)
  have hb : 0 < b := div_pos hc two_pos
  have hp : 0 < p := one_div_pos.mpr hsPos
  have hA : 0 < A := Real.rpow_pos_of_pos (div_pos hsPos hb) _
  obtain ⟨hWeight, hWeightIntegral⟩ :
      Integrable (fun x : ℝ => Real.exp (-b * |x| ^ p)) ∧
        C = 2 * (b ^ (-(0 + 1) / p) * (1 / p) * Real.Gamma ((0 + 1) / p)) := by
    simpa only [pow_zero, one_mul, Nat.cast_zero] using
      stretched_exp_moment_integrable_and_integral_eq hb hp 0
  have hC : 0 < C := by
    rw [hWeightIntegral]
    exact mul_pos two_pos
      (mul_pos (mul_pos (Real.rpow_pos_of_pos hb _) (one_div_pos.mpr hp))
        (Real.Gamma_pos_of_pos (div_pos (by positivity) hp)))
  refine ⟨C, A, hC, hA, ?_⟩
  intro n
  have hMoment := (stretched_exp_moment_integrable_and_integral_eq hc hp n).1
  have hContinuous : Continuous (fun x : ℝ => |x| ^ n * Real.exp (-c * |x| ^ p)) :=
    (continuous_abs.pow n).mul
      (continuous_const.mul ((Real.continuous_rpow_const hp.le).comp continuous_abs)).rexp
  refine ⟨fun x => by positivity, hContinuous.measurable, hMoment, ?_⟩
  have hBound (x : ℝ) : |x| ^ n * Real.exp (-c * |x| ^ p) ≤
      (A ^ n * (n.factorial : ℝ) ^ s) * Real.exp (-b * |x| ^ p) := by
    have hSplit : Real.exp (-c * |x| ^ p) =
        Real.exp (-b * |x| ^ p) * Real.exp (-b * |x| ^ p) := by
      rw [← Real.exp_add]
      congr 1
      dsimp [b]
      ring
    rw [hSplit, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (stretched_exp_power_le_factorial hb hsPos (abs_nonneg x) n)
      (Real.exp_pos _).le
  calc
    _ ≤ ∫ x : ℝ, (A ^ n * (n.factorial : ℝ) ^ s) * Real.exp (-b * |x| ^ p) :=
      integral_mono hMoment (hWeight.const_mul _) hBound
    _ = _ := by
      rw [integral_const_mul]
      change (A ^ n * (n.factorial : ℝ) ^ s) * C = C * A ^ n * (n.factorial : ℝ) ^ s
      ring

end MathLibrary.Analysis
