import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open Asymptotics Filter MeasureTheory Set
open scoped NNReal Topology

namespace MathLibrary.Analysis.WhitneyFiniteOrder

private theorem integral_mul_shift (C p a b : ℝ) :
    (∫ t in a..b, C * (t - p)) = C / 2 * ((b - p)^2 - (a - p)^2) := by
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_sub_right (fun t : ℝ => t) p, integral_id]
  ring

/-- Integrating the Lipschitz bound along the segment from `q` to `x` uses exactly the
increase in the squared distance from `p`, in either direction along the real line. -/
theorem abs_intervalIntegral_lipschitz_sub_le_half_sq_diff
    {g : ℝ → ℝ} {M : ℝ≥0} (hg : LipschitzWith M g) {p q x : ℝ}
    (hq : q ∈ uIcc p x) :
    |∫ t in q..x, (g t - g p)| ≤ (M : ℝ) / 2 * (|x - p|^2 - |q - p|^2) := by
  have hAbs : Continuous (fun t => |g t - g p|) := (hg.continuous.sub continuous_const).abs
  have hDist (t : ℝ) : |g t - g p| ≤ (M : ℝ) * |t - p| := by
    simpa only [Real.dist_eq] using hg.dist_le_mul t p
  rcases le_total p x with hpx | hxp
  · rw [uIcc_of_le hpx] at hq
    have hAffine : Continuous (fun t : ℝ => (M : ℝ) * (t - p)) :=
      continuous_const.mul (continuous_id.sub continuous_const)
    calc
      _ ≤ ∫ t in q..x, |g t - g p| := intervalIntegral.abs_integral_le_integral_abs hq.2
      _ ≤ ∫ t in q..x, (M : ℝ) * (t - p) :=
        intervalIntegral.integral_mono_on hq.2 (hAbs.intervalIntegrable _ _)
          (hAffine.intervalIntegrable _ _) (fun t ht => by
            have hpt : p ≤ t := hq.1.trans ht.1
            simpa only [abs_of_nonneg (sub_nonneg.mpr hpt)] using hDist t)
      _ = _ := by
        rw [integral_mul_shift, abs_of_nonneg (sub_nonneg.mpr hpx),
          abs_of_nonneg (sub_nonneg.mpr hq.1)]
  · rw [uIcc_of_ge hxp] at hq
    have hAffine : Continuous (fun t : ℝ => (M : ℝ) * (p - t)) :=
      continuous_const.mul (continuous_const.sub continuous_id)
    have hNeg (t : ℝ) : (M : ℝ) * (p - t) = -((M : ℝ) * (t - p)) := by ring
    calc
      _ = |∫ t in x..q, (g t - g p)| := by
        rw [intervalIntegral.integral_symm x q, abs_neg]
      _ ≤ ∫ t in x..q, |g t - g p| := intervalIntegral.abs_integral_le_integral_abs hq.1
      _ ≤ ∫ t in x..q, (M : ℝ) * (p - t) :=
        intervalIntegral.integral_mono_on hq.1 (hAbs.intervalIntegrable _ _)
          (hAffine.intervalIntegrable _ _) (fun t ht => by
            have htp : t ≤ p := ht.2.trans hq.2
            simpa only [abs_of_nonpos (sub_nonpos.mpr htp), neg_sub] using hDist t)
      _ = _ := by
        simp_rw [hNeg]
        rw [intervalIntegral.integral_neg, integral_mul_shift,
          abs_of_nonpos (sub_nonpos.mpr hxp), abs_of_nonpos (sub_nonpos.mpr hq.2)]
        ring

/-- The sharp remainder at the side endpoint and the integral along the remaining part of
  the segment give the same quadratic remainder at its final point. -/
theorem abs_quadratic_remainder_le_of_intervalIntegral_from_side
    {F g : ℝ → ℝ} {M : ℝ≥0} (hg : LipschitzWith M g) {p q x : ℝ}
    (hq : q ∈ uIcc p x)
    (hEndpoint : |F q - F p - g p * (q - p)| ≤ (M : ℝ) / 2 * |q - p|^2)
    (hIntegral : F x - F q = ∫ t in q..x, g t) :
    |F x - F p - g p * (x - p)| ≤ (M : ℝ) / 2 * |x - p|^2 := by
  have hSubtract : F x - F q - g p * (x - q) = ∫ t in q..x, (g t - g p) := by
    rw [intervalIntegral.integral_sub (hg.continuous.intervalIntegrable _ _)
      intervalIntegrable_const, ← hIntegral, intervalIntegral.integral_const, smul_eq_mul]
    ring
  calc
    _ = |(F q - F p - g p * (q - p)) + (F x - F q - g p * (x - q))| := by
      congr 1
      ring
    _ ≤ |F q - F p - g p * (q - p)| + |F x - F q - g p * (x - q)| := abs_add_le _ _
    _ ≤ (M : ℝ) / 2 * |q - p|^2 + (M : ℝ) / 2 * (|x - p|^2 - |q - p|^2) := by
      rw [hSubtract]
      exact add_le_add hEndpoint (abs_intervalIntegral_lipschitz_sub_le_half_sq_diff hg hq)
    _ = _ := by ring

/-- A quadratic remainder in a neighborhood verifies the stated scalar derivative. -/
theorem hasDerivAt_of_quadratic_remainder {F : ℝ → ℝ} {p d C : ℝ}
    (hRemainder : ∀ᶠ t in 𝓝 p, |F t - F p - d * (t - p)| ≤ C * |t - p|^2) :
    HasDerivAt F d p := by
  have hBig : (fun t => F t - F p - d * (t - p)) =O[𝓝 p] (fun t => |t - p|^2) := by
    apply IsBigOWith.isBigO (c := C)
    refine IsBigOWith.of_bound ?_
    filter_upwards [hRemainder] with t ht
    simpa only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (|t - p|))] using ht
  have hPower : (fun t : ℝ => |t - p|^2) =o[𝓝 p] (fun t : ℝ => t - p) := by
    simpa only [Real.norm_eq_abs] using (isLittleO_pow_sub_sub p (m := 2) (by norm_num))
  apply HasDerivAt.of_isLittleO
  exact (hBig.trans_isLittleO hPower).congr_left (fun t => by rw [smul_eq_mul, mul_comm d (t - p)])

end MathLibrary.Analysis.WhitneyFiniteOrder
