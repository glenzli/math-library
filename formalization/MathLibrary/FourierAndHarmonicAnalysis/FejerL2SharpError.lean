import MathLibrary.FourierAndHarmonicAnalysis.PeriodicConvolutionCoefficients
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Ring

open Filter MeasureTheory
open scoped Convolution ENNReal Topology

namespace MathLibrary.FourierAndHarmonicAnalysis

noncomputable section

local instance : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
local notation "circleHaar" => (@AddCircle.haarAddCircle (2 * Real.pi) inferInstance)

private theorem fejer_kernel_integrable (n : ℕ) : Integrable (fejer_kernel n) circleHaar :=
  (continuous_fejer_kernel n).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- Math Workspace anchor: h-0bcff9f93b42bafc

The Fejér kernel has the nonnegative triangular Fourier coefficients. -/
theorem fourierCoeff_fejer_kernel (n : ℕ) (k : ℤ) :
    fourierCoeff (fejer_kernel n) k = (↑(max (fejer_weight n k) 0) : ℂ) := by
  have hband : k ∈ frequency_band n ↔ k.natAbs ≤ n := by
    simp only [frequency_band, Finset.mem_Icc]
    omega
  rw [show fejer_kernel n = _ from funext (fejer_kernel_frequency n),
    fourier_coeff_sum_modes_indicator]
  simp only [hband]
  have hn : 0 < (n : ℝ) + 1 := by positivity
  by_cases h : k.natAbs ≤ n
  · rw [if_pos h, max_eq_left]
    unfold fejer_weight
    apply sub_nonneg.mpr
    rw [div_le_iff₀ hn, one_mul]
    exact_mod_cast Nat.le_succ_of_le h
  · rw [if_neg h, max_eq_right, Complex.ofReal_zero]
    unfold fejer_weight
    apply sub_nonpos.mpr
    rw [le_div_iff₀ hn, one_mul]
    exact_mod_cast Nat.succ_le_of_lt (Nat.lt_of_not_ge h)

/-- Fejér convolution as the actual `L²` class for normalized Haar measure. -/
def fejer_convolution_l2 (n : ℕ) (f : Lp ℂ 2 circleHaar) : Lp ℂ 2 circleHaar :=
  (memLp_periodic_convolution (Lp.memLp f) (fejer_kernel_integrable n)).toLp _

/-- The `L²` class agrees almost everywhere with the defining convolution integral. -/
theorem coe_fejer_convolution_l2 (n : ℕ) (f : Lp ℂ 2 circleHaar) :
    ⇑(fejer_convolution_l2 n f) =ᵐ[circleHaar] periodic_convolution f (fejer_kernel n) :=
  (memLp_periodic_convolution (Lp.memLp f) (fejer_kernel_integrable n)).coeFn_toLp

/-- Math Workspace anchor: h-0bcff9f93b42bafc

Subtracting the input subtracts one from the convolution multiplier at each frequency. -/
theorem fourierCoeff_fejer_convolution_l2_sub (n : ℕ) (f : Lp ℂ 2 circleHaar) (k : ℤ) :
    fourierCoeff (⇑(fejer_convolution_l2 n f - f)) k =
      (fourierCoeff (fejer_kernel n) k - 1) * fourierCoeff f k := by
  have hg := (Lp.memLp (fejer_convolution_l2 n f)).integrable (by norm_num)
  have hf := (Lp.memLp f).integrable (by norm_num)
  calc
    _ = fourierCoeff (⇑(fejer_convolution_l2 n f) - ⇑f) k :=
      congrFun (fourierCoeff_congr_ae (Lp.coeFn_sub (fejer_convolution_l2 n f) f)) k
    _ = fourierCoeff (fejer_convolution_l2 n f) k - fourierCoeff f k := by
      simp only [fourierCoeff, Pi.sub_apply, smul_sub,
        integral_sub (hg.fourier_smul (-k)) (hf.fourier_smul (-k))]
    _ = _ := by
      rw [fourierCoeff_congr_ae (coe_fejer_convolution_l2 n f),
        fourierCoeff_periodic_convolution (Lp.memLp f) (fejer_kernel_integrable n)]
      ring

private theorem hasSum_fourierCoeff_norm_sq (f : Lp ℂ 2 circleHaar) :
    HasSum (fun k => ‖fourierCoeff f k‖ ^ 2) (‖f‖ ^ 2) := by
  have h : HasSum (fun k => ‖fourierBasis.repr f k‖ ^ 2) (‖fourierBasis.repr f‖ ^ 2) := by
    apply_mod_cast lp.hasSum_norm ?_ (fourierBasis.repr f)
    simp
  simpa only [fourierBasis_repr, LinearIsometryEquiv.norm_map] using h

/-- Math Workspace anchor: h-0bcff9f93b42bafc

Parseval computes the squared error by the actual Fejér multipliers. -/
theorem fejer_convolution_l2_error_sq (n : ℕ) (f : Lp ℂ 2 circleHaar) :
    ‖fejer_convolution_l2 n f - f‖ ^ 2 =
      ∑' k : ℤ, ‖fourierCoeff (fejer_kernel n) k - 1‖ ^ 2 * ‖fourierCoeff f k‖ ^ 2 := by
  rw [← (hasSum_fourierCoeff_norm_sq (fejer_convolution_l2 n f - f)).tsum_eq]
  simp only [fourierCoeff_fejer_convolution_l2_sub, norm_mul, mul_pow]

private theorem fejer_coefficient_error_dominated (n : ℕ) (k : ℤ) (z : ℂ) :
    ‖fourierCoeff (fejer_kernel n) k - 1‖ ^ 2 * ‖z‖ ^ 2 ≤ ‖z‖ ^ 2 := by
  have hmax₀ : 0 ≤ max (fejer_weight n k) 0 := le_max_right _ _
  have hmax₁ : max (fejer_weight n k) 0 ≤ 1 := by
    apply max_le _ zero_le_one
    exact sub_le_self _ (div_nonneg (Nat.cast_nonneg _) (by positivity))
  have hnorm : ‖fourierCoeff (fejer_kernel n) k - 1‖ ≤ 1 := by
    rw [fourierCoeff_fejer_kernel, ← Complex.ofReal_one, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  simpa only [one_pow, one_mul] using mul_le_mul_of_nonneg_right hsq (sq_nonneg ‖z‖)

/-- Math Workspace anchor: h-0bcff9f93b42bafc

The error for any normalized-circle `L²` input is at most its norm. -/
theorem norm_fejer_convolution_l2_sub_le (n : ℕ) (f : Lp ℂ 2 circleHaar) :
    ‖fejer_convolution_l2 n f - f‖ ≤ ‖f‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1
  refine hasSum_le (fun k => ?_) (hasSum_fourierCoeff_norm_sq (fejer_convolution_l2 n f - f))
    (hasSum_fourierCoeff_norm_sq f)
  simpa only [fourierCoeff_fejer_convolution_l2_sub, norm_mul, mul_pow] using
    fejer_coefficient_error_dominated n k (fourierCoeff f k)

/-- Math Workspace anchor: h-0bcff9f93b42bafc

The character at frequency `n + 1` is annihilated by the order `n` kernel. -/
theorem fejer_convolution_l2_cutoff_zero (n : ℕ) :
    fejer_convolution_l2 n (fourierLp 2 ((n : ℤ) + 1)) = 0 := by
  let k : ℤ := (n : ℤ) + 1
  have hk : n < k.natAbs := by
    have heq : k = ((n + 1 : ℕ) : ℤ) := by simp [k]
    rw [heq, Int.natAbs_natCast]
    exact Nat.lt_succ_self n
  have hf : Integrable (fourier k : PeriodicCircle → ℂ) circleHaar :=
    (fourier k).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hzero (x : PeriodicCircle) : periodic_convolution (fourier k) (fejer_kernel n) x = 0 := by
    rw [← fejer_mean_convolution (fourier k) hf, fejer_mean_mode, if_pos hk]
  have hrep (x : PeriodicCircle) :
      periodic_convolution (⇑(fourierLp 2 k)) (fejer_kernel n) x =
        periodic_convolution (fourier k) (fejer_kernel n) x := by
    unfold periodic_convolution
    rw [← convolution_mul_swap, ← convolution_mul_swap,
      convolution_congr _ (coeFn_fourierLp (T := 2 * Real.pi) 2 k) (Filter.EventuallyEq.rfl)]
  change fejer_convolution_l2 n (fourierLp 2 k) = 0
  apply Lp.ext
  filter_upwards [coe_fejer_convolution_l2 n (fourierLp 2 k),
    Lp.coeFn_zero (E := ℂ) (p := 2) (μ := circleHaar)] with x hx hz
  rw [hx, hrep x, hzero x, hz]
  rfl

/-- Math Workspace anchor: h-0bcff9f93b42bafc

The supremum of the Fejér convolution error on the `L²` unit ball is exactly one. -/
theorem sSup_fejer_convolution_l2_error (n : ℕ) :
    sSup {r : ℝ | ∃ f : Lp ℂ 2 circleHaar, ‖f‖ ≤ 1 ∧ r = ‖fejer_convolution_l2 n f - f‖} = 1 := by
  let S : Set ℝ := {r | ∃ f : Lp ℂ 2 circleHaar, ‖f‖ ≤ 1 ∧ r = ‖fejer_convolution_l2 n f - f‖}
  change sSup S = 1
  let f : Lp ℂ 2 circleHaar := fourierLp 2 ((n : ℤ) + 1)
  have hnorm : ‖f‖ = 1 := orthonormal_fourier.norm_eq_one _
  have hzero : fejer_convolution_l2 n f = 0 := fejer_convolution_l2_cutoff_zero n
  have herror : ‖fejer_convolution_l2 n f - f‖ = 1 := by rw [hzero, zero_sub, norm_neg, hnorm]
  have hone : (1 : ℝ) ∈ S := ⟨f, hnorm.le, herror.symm⟩
  have hupper : ∀ r ∈ S, r ≤ 1 := by
    rintro r ⟨g, hg, rfl⟩
    exact (norm_fejer_convolution_l2_sub_le n g).trans hg
  exact le_antisymm (csSup_le ⟨1, hone⟩ hupper) (le_csSup ⟨1, hupper⟩ hone)

private theorem tendsto_fourierCoeff_fejer_kernel (k : ℤ) :
    Tendsto (fun n : ℕ => fourierCoeff (fejer_kernel n) k) atTop (𝓝 1) := by
  have hquot :=
    (tendsto_const_div_atTop_nhds_zero_nat (k.natAbs : ℝ)).comp (tendsto_add_atTop_nat 1)
  have hweight : Tendsto (fun n : ℕ => fejer_weight n k) atTop (𝓝 (1 : ℝ)) := by
    simpa only [fejer_weight, Function.comp_apply, Nat.cast_add, Nat.cast_one, sub_zero] using
      (tendsto_const_nhds (x := (1 : ℝ))).sub hquot
  have hmax := hweight.max (tendsto_const_nhds (x := (0 : ℝ)))
  simpa only [Function.comp_apply, fourierCoeff_fejer_kernel, max_eq_left (zero_le_one : (0 : ℝ) ≤ 1),
    Complex.ofReal_one] using (Complex.continuous_ofReal.tendsto (max (1 : ℝ) 0)).comp hmax

/-- Math Workspace anchor: h-0bcff9f93b42bafc

For each fixed `L²` input the errors tend to zero, despite the exact unit-ball supremum. -/
theorem tendsto_norm_fejer_convolution_l2_sub (f : Lp ℂ 2 circleHaar) :
    Tendsto (fun n : ℕ => ‖fejer_convolution_l2 n f - f‖) atTop (𝓝 0) := by
  have hterm (k : ℤ) : Tendsto (fun n : ℕ =>
      ‖fourierCoeff (fejer_kernel n) k - 1‖ ^ 2 * ‖fourierCoeff f k‖ ^ 2) atTop (𝓝 (0 : ℝ)) := by
    have h := ((tendsto_fourierCoeff_fejer_kernel k).sub (tendsto_const_nhds (x := (1 : ℂ)))).norm
    simpa using (h.pow 2).mul (tendsto_const_nhds (x := ‖fourierCoeff f k‖ ^ 2))
  have hdom : ∀ᶠ n : ℕ in atTop, ∀ k : ℤ,
      ‖‖fourierCoeff (fejer_kernel n) k - 1‖ ^ 2 * ‖fourierCoeff f k‖ ^ 2‖ ≤
        ‖fourierCoeff f k‖ ^ 2 := by
    refine Eventually.of_forall fun n k => ?_
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
    exact fejer_coefficient_error_dominated n k (fourierCoeff f k)
  have hsq : Tendsto (fun n : ℕ => ‖fejer_convolution_l2 n f - f‖ ^ 2) atTop (𝓝 0) := by
    simp_rw [fejer_convolution_l2_error_sq]
    simpa only [tsum_zero] using
      tendsto_tsum_of_dominated_convergence (hasSum_fourierCoeff_norm_sq f).summable hterm hdom
  have h := (Real.continuous_sqrt.tendsto 0).comp hsq
  change Tendsto (fun n : ℕ => Real.sqrt (‖fejer_convolution_l2 n f - f‖ ^ 2))
    atTop (𝓝 (Real.sqrt 0)) at h
  simpa only [Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _), Real.sqrt_zero] using h

end

end MathLibrary.FourierAndHarmonicAnalysis
