import MathLibrary.Analysis.TrigonometricAbelExamples
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

/-!
# The radial and boundary sums of the cosine harmonic series

For real parameters with `|r| < 1`, we take real parts of the complex
logarithm series. At radius one the sum is the limit of ordered partial sums.
-/

open Filter Finset
open scoped Topology BigOperators

namespace MathLibrary.Analysis

private noncomputable def cosine_phase (θ : ℝ) : ℂ := Complex.exp ((θ : ℂ) * Complex.I)

private theorem cosine_phase_power_re (θ : ℝ) (n : ℕ) :
    ((cosine_phase θ) ^ n).re = Real.cos ((n : ℝ) * θ) := by
  unfold cosine_phase
  rw [← Complex.exp_nat_mul, show (n : ℂ) * ((θ : ℂ) * Complex.I) =
    (((n : ℝ) * θ : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_ofReal_mul_I_re]

private theorem cosine_phase_mul_norm (θ r : ℝ) : ‖(r : ℂ) * cosine_phase θ‖ = |r| := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, cosine_phase, Complex.norm_exp_ofReal_mul_I, mul_one]

private theorem cosine_phase_mul_power_re (θ r : ℝ) (n : ℕ) :
    (((r : ℂ) * cosine_phase θ) ^ n).re = r ^ n * Real.cos ((n : ℝ) * θ) := by
  rw [mul_pow, ← Complex.ofReal_pow, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, cosine_phase_power_re]

private theorem cosine_phase_sub_normSq (θ r : ℝ) :
    Complex.normSq (1 - (r : ℂ) * cosine_phase θ) = 1 - 2 * Real.cos θ * r + r ^ 2 := by
  have hr : ((r : ℂ) * cosine_phase θ).re = r * Real.cos θ := by
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      cosine_phase, Complex.exp_ofReal_mul_I_re]
  have hs : Complex.normSq ((r : ℂ) * cosine_phase θ) = r ^ 2 := by
    rw [Complex.normSq_eq_norm_sq, cosine_phase_mul_norm, sq_abs]
  rw [Complex.normSq_sub, map_one, hs, one_mul, Complex.conj_re, hr]
  ring

/-- The real quadratic in the cosine radial sum is positive at every
interior radius. -/
theorem cosine_radial_denominator_pos (θ : ℝ) {r : ℝ} (hr : |r| < 1) :
    0 < 1 - 2 * Real.cos θ * r + r ^ 2 := by
  rw [← cosine_phase_sub_normSq]
  apply Complex.normSq_pos.mpr
  intro h
  have heq : (r : ℂ) * cosine_phase θ = 1 := (sub_eq_zero.mp h).symm
  have hnorm : ‖(r : ℂ) * cosine_phase θ‖ < 1 := (cosine_phase_mul_norm θ r).symm ▸ hr
  rw [heq, norm_one] at hnorm
  exact (lt_irrefl _) hnorm

/-- Inside the unit interval, the unweighted cosine geometric series has
the rational value obtained from the real part of the complex geometric sum. -/
theorem cosine_geometric_radial_sum (θ : ℝ) {r : ℝ} (hr : |r| < 1) :
    Summable (fun n : ℕ ↦ r ^ n * Real.cos ((n : ℝ) * θ)) ∧
      (1 - 2 * Real.cos θ * r + r ^ 2) * (∑' n : ℕ, r ^ n * Real.cos ((n : ℝ) * θ)) =
        1 - Real.cos θ * r := by
  let z : ℂ := (r : ℂ) * cosine_phase θ
  have hz : ‖z‖ < 1 := by simpa only [z, cosine_phase_mul_norm] using hr
  have h := Complex.hasSum_re (hasSum_geometric_of_norm_lt_one hz)
  change HasSum (fun n : ℕ ↦ (z ^ n).re) ((1 - z)⁻¹).re at h
  have hden := cosine_radial_denominator_pos θ hr
  have hvalue : ((1 - z)⁻¹).re = (1 - Real.cos θ * r) / (1 - 2 * Real.cos θ * r + r ^ 2) := by
    change ((1 - (r : ℂ) * cosine_phase θ)⁻¹).re = _
    rw [Complex.inv_re, cosine_phase_sub_normSq, Complex.sub_re, Complex.one_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, cosine_phase,
      Complex.exp_ofReal_mul_I_re, mul_comm r]
  rw [hvalue] at h
  simp_rw [show ∀ n : ℕ, (z ^ n).re = r ^ n * Real.cos ((n : ℝ) * θ) from cosine_phase_mul_power_re θ r] at h
  refine ⟨h.summable, ?_⟩
  rw [h.tsum_eq]
  field_simp [hden.ne']

/-- The cosine harmonic radial series is the real part of the complex
logarithm series on the open unit disk. -/
theorem hasSum_cosine_harmonic_radial (θ : ℝ) {r : ℝ} (hr : |r| < 1) :
    HasSum (fun n : ℕ ↦ cosine_harmonic_term n θ * r ^ (n + 1))
      (-(1 / 2 : ℝ) * Real.log (1 - 2 * Real.cos θ * r + r ^ 2)) := by
  let z : ℂ := (r : ℂ) * cosine_phase θ
  have hz : ‖z‖ < 1 := by simpa only [z, cosine_phase_mul_norm] using hr
  have h := Complex.hasSum_re (Complex.hasSum_taylorSeries_neg_log hz)
  have hvalue : (-Complex.log (1 - z)).re = -(1 / 2 : ℝ) * Real.log (1 - 2 * Real.cos θ * r + r ^ 2) := by
    rw [Complex.neg_re, Complex.log_re, ← cosine_phase_sub_normSq, Complex.normSq_eq_norm_sq, Real.log_pow]
    ring
  rw [hvalue] at h
  have hterm (n : ℕ) : (z ^ n / (n : ℂ)).re = Real.cos ((n : ℝ) * θ) * r ^ n / (n : ℝ) := by
    rw [← Complex.ofReal_natCast, Complex.div_ofReal_re, cosine_phase_mul_power_re, mul_comm (r ^ n)]
  simp_rw [hterm] at h
  have hs := (hasSum_nat_add_iff' 1).mpr h
  simpa only [sum_range_one, Nat.cast_zero, div_zero, sub_zero, Nat.cast_succ,
    cosine_harmonic_term, div_mul_eq_mul_div] using hs

/-- The interior derivative of the cosine harmonic radial sum satisfies
`(1 - 2r cos θ + r²) F'(r) = cos θ - r`. -/
theorem hasDerivAt_cosine_harmonic_radial (θ : ℝ) {r : ℝ} (hr : |r| < 1) :
    HasDerivAt (fun t : ℝ ↦ ∑' n : ℕ, cosine_harmonic_term n θ * t ^ (n + 1))
      ((Real.cos θ - r) / (1 - 2 * Real.cos θ * r + r ^ 2)) r := by
  let D (t : ℝ) := 1 - 2 * Real.cos θ * t + t ^ 2
  have hD : HasDerivAt D (2 * r - 2 * Real.cos θ) r := by
    have hid : HasDerivAt id 1 r := hasDerivAt_id r
    convert ((hasDerivAt_const r (1 : ℝ)).sub (hid.const_mul (2 * Real.cos θ))).add (hid.pow 2) using 1
    simp only [id_eq, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one]
    ring
  have hDne : D r ≠ 0 := (cosine_radial_denominator_pos θ hr).ne'
  have hlog : HasDerivAt (fun t ↦ -(1 / 2 : ℝ) * Real.log (D t)) ((Real.cos θ - r) / D r) r := by
    convert (hD.log hDne).const_mul (-(1 / 2 : ℝ)) using 1
    ring
  apply hlog.congr_of_eventuallyEq
  have hnear : ∀ᶠ t : ℝ in 𝓝 r, |t| < 1 := (isOpen_lt continuous_abs continuous_const).mem_nhds hr
  exact hnear.mono fun _ ht ↦ (hasSum_cosine_harmonic_radial θ ht).tsum_eq

/-- At every angle in `(0,2π)`, the ordinary ordered cosine harmonic series
has the exact boundary sum obtained from its radial logarithm. -/
theorem cosine_harmonic_boundary_sum {θ : ℝ} (hθ₀ : 0 < θ) (hθπ : θ < 2 * Real.pi) :
    Tendsto (fun N : ℕ ↦ ∑ n ∈ range N, cosine_harmonic_term n θ) atTop
      (𝓝 (-(1 / 2 : ℝ) * Real.log (2 - 2 * Real.cos θ))) ∧
    -(1 / 2 : ℝ) * Real.log (2 - 2 * Real.cos θ) = -Real.log (2 * Real.sin (θ / 2)) := by
  let a (n : ℕ) := Real.cos ((n : ℝ) * θ) / (n : ℝ)
  let D (r : ℝ) := 1 - 2 * Real.cos θ * r + r ^ 2
  obtain ⟨S, hS⟩ := (trig_harmonic_series_pointwise hθ₀ hθπ).1
  have ha (n : ℕ) : a (n + 1) = cosine_harmonic_term n θ := by simp [a, cosine_harmonic_term]
  have ha₀ : a 0 = 0 := by simp [a]
  have hprefix : Tendsto (fun N : ℕ ↦ ∑ n ∈ range N, a n) atTop (𝓝 S) := by
    apply (tendsto_add_atTop_iff_nat 1).mp
    simpa only [sum_range_succ', ha₀, add_zero, ha] using hS
  obtain ⟨F, _, hFcont, hF1, hinterior⟩ := tendstoUniformlyOn_powerSeries_closed_of_ordered_endpoint hprefix
  have hFleft : Tendsto F (𝓝[<] 1) (𝓝 S) := by
    rw [← hF1, ← nhdsWithin_Ico_eq_nhdsLT (by norm_num : 0 < (1 : ℝ))]
    exact (hFcont 1 (by simp)).mono_left (nhdsWithin_mono _ Set.Ico_subset_Icc_self)
  have hradial (r : ℝ) (hr : r ∈ Set.Ico (0 : ℝ) 1) :
      F r = -(1 / 2 : ℝ) * Real.log (D r) := by
    rw [(hinterior r hr).2]
    have hr' : |r| < 1 := by simpa only [abs_of_nonneg hr.1] using hr.2
    have hsum := hasSum_cosine_harmonic_radial θ hr'
    have hshift : HasSum (fun n : ℕ ↦ a (n + 1) * r ^ (n + 1))
        (-(1 / 2 : ℝ) * Real.log (D r) - ∑ n ∈ range 1, a n * r ^ n) := by
      simpa only [sum_range_one, ha₀, zero_mul, sub_zero, ha, D] using hsum
    exact ((hasSum_nat_add_iff' 1).mp hshift).tsum_eq
  have hlog : Tendsto (fun r ↦ -(1 / 2 : ℝ) * Real.log (D r)) (𝓝[<] 1) (𝓝 S) := by
    apply hFleft.congr'
    filter_upwards [Ioo_mem_nhdsLT (show 0 < (1 : ℝ) by norm_num)] with r hr
    exact hradial r ⟨hr.1.le, hr.2⟩
  have hsin : 0 < Real.sin (θ / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hdouble : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
    calc
      _ = Real.cos (2 * (θ / 2)) := by ring_nf
      _ = _ := Real.cos_two_mul_eq_one_sub (θ / 2)
  have hD1 : D 1 = 2 - 2 * Real.cos θ := by dsimp [D]; ring
  have hsq : 2 - 2 * Real.cos θ = (2 * Real.sin (θ / 2)) ^ 2 := by rw [hdouble]; ring
  have hDpos : 0 < D 1 := by rw [hD1, hsq]; positivity
  have hDcont : Continuous D := ((continuous_const.sub (continuous_const.mul continuous_id)).add (continuous_id.pow 2))
  have hcont : ContinuousAt (fun r ↦ -(1 / 2 : ℝ) * Real.log (D r)) 1 :=
    continuousAt_const.mul ((Real.continuousAt_log hDpos.ne').comp hDcont.continuousAt)
  have hlimit : Tendsto (fun r ↦ -(1 / 2 : ℝ) * Real.log (D r)) (𝓝[<] 1)
      (𝓝 (-(1 / 2 : ℝ) * Real.log (2 - 2 * Real.cos θ))) := by
    simpa only [hD1] using hcont.tendsto.mono_left (show 𝓝[<] (1 : ℝ) ≤ 𝓝 1 from nhdsWithin_le_nhds)
  have hSval := tendsto_nhds_unique hlog hlimit
  refine ⟨by simpa only [hSval] using hS, ?_⟩
  rw [hsq, Real.log_pow]
  ring

end MathLibrary.Analysis
