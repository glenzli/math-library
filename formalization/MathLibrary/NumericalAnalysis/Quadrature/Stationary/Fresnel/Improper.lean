import MathLibrary.NumericalAnalysis.Quadrature.Stationary.Moments.Quadratic
import MathLibrary.NumericalAnalysis.Quadrature.Stationary.Fresnel.Tail
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # The Fresnel improper integral and its truncation error -/

open Complex Filter MeasureTheory Set intervalIntegral
open MathLibrary.NumericalAnalysis.Quadrature.Filon (wave wave_eq_exp wave_norm)
open scoped Topology Interval

namespace MathLibrary.NumericalAnalysis.Quadrature.Stationary

noncomputable section

/-- The right-half-plane Gaussian parameter used in the source. -/
def dampedParameter (κ ω η : ℝ) : ℂ := (η : ℂ) - Complex.ofReal (κ * ω / 2) * I

theorem dampedParameter_re (κ ω η : ℝ) : (dampedParameter κ ω η).re = η := by
  simp [dampedParameter]

theorem dampedParameter_norm_slope {κ ω : ℝ} (hκ : κ = -1 ∨ κ = 1) (hω : 0 < ω) (η : ℝ) :
    ω ≤ ‖(-2 : ℂ) * dampedParameter κ ω η‖ := by
  have im : ((-2 : ℂ) * dampedParameter κ ω η).im = κ * ω := by
    simp [dampedParameter, Complex.mul_im]
    ring
  have bound := Complex.abs_im_le_norm ((-2 : ℂ) * dampedParameter κ ω η)
  rw [im, abs_mul, abs_of_pos hω] at bound
  rcases hκ with rfl | rfl <;> simpa using bound

private theorem dampedParameter_ne {κ ω : ℝ} (hκ : κ = -1 ∨ κ = 1) (hω : 0 < ω) (η : ℝ) :
    dampedParameter κ ω η ≠ 0 := by
  intro hzero
  have bound := dampedParameter_norm_slope hκ hω η
  rw [hzero, mul_zero, norm_zero] at bound
  exact (not_lt_of_ge bound) hω

/-- The zero-damping boundary is the actual oscillatory quadratic kernel. -/
theorem gaussianKernel_at_zero_damping (κ ω u : ℝ) :
    gaussianKernel (dampedParameter κ ω 0) u = quadraticWave κ ω u := by
  rw [gaussianKernel, quadraticWave_eq_exp]
  congr 1
  simp [dampedParameter]
  ring

/-- The principal complex power on either open imaginary axis. -/
theorem imaginary_axis_cpow {κ r : ℝ} (hκ : κ = -1 ∨ κ = 1) (hr : 0 < r) (s : ℝ) :
    ((r : ℂ) * ((κ : ℂ) * I)) ^ (s : ℂ) = (r ^ s : ℝ) * wave (κ * s) (Real.pi / 2) := by
  have k0 : κ ≠ 0 := by rcases hκ with rfl | rfl <;> norm_num
  have kI : (κ : ℂ) * I ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr k0) I_ne_zero
  have logAxis : Complex.log ((κ : ℂ) * I) = (κ : ℂ) * ((Real.pi : ℂ) / 2) * I := by
    rcases hκ with rfl | rfl
    · simp only [Complex.ofReal_neg, Complex.ofReal_one, neg_one_mul, log_neg_I]
    · simp [log_I]
  rw [Complex.cpow_def_of_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne') kI),
    Complex.log_ofReal_mul hr kI, logAxis, add_mul, Complex.exp_add,
    ← Complex.ofReal_mul, ← Complex.ofReal_exp, ← Real.rpow_def_of_pos hr, wave_eq_exp]
  congr 1
  push_cast
  ring

/-- The whole-line main term, with the source's positive square root and signed phase. -/
def fresnelMain (κ ω : ℝ) : ℂ := wave κ (Real.pi / 4) * Real.sqrt (2 * Real.pi / ω)

theorem fresnelMain_norm (κ ω : ℝ) :
    ‖fresnelMain κ ω‖ = Real.sqrt (2 * Real.pi / ω) := by
  rw [fresnelMain, norm_mul, wave_norm, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), one_mul]

/-- Math Workspace anchor: h-64f4eb6c3118bf97
The whole-line main terms for the two opposite phases are complex conjugates. -/
theorem fresnelMain_phase_neg (κ ω : ℝ) : fresnelMain (-κ) ω = star (fresnelMain κ ω) := by
  change _ = (starRingEnd ℂ) _
  unfold fresnelMain
  rw [map_mul, Complex.conj_ofReal]
  congr 1
  rw [wave_eq_exp, wave_eq_exp, ← Complex.exp_conj]
  congr 1
  simp only [Complex.ofReal_neg, map_mul, Complex.conj_ofReal, Complex.conj_I, neg_mul, mul_neg]

private theorem gaussian_boundary_base {κ ω : ℝ} (hκ : κ = -1 ∨ κ = 1) (hω : 0 < ω) :
    (Real.pi : ℂ) / dampedParameter κ ω 0 =
      Complex.ofReal (2 * Real.pi / ω) * ((κ : ℂ) * I) := by
  have ω0 : (ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω.ne'
  apply (div_eq_iff (dampedParameter_ne hκ hω 0)).mpr
  unfold dampedParameter
  push_cast
  rcases hκ with rfl | rfl
  all_goals
    simp only [Complex.ofReal_neg, Complex.ofReal_one, one_mul, neg_one_mul]
    field_simp [ω0]
    ring_nf
    rw [pow_two I, Complex.I_mul_I]
    ring

private theorem gaussian_boundary_value {κ ω : ℝ} (hκ : κ = -1 ∨ κ = 1) (hω : 0 < ω) :
    ((Real.pi : ℂ) / dampedParameter κ ω 0) ^ (1 / 2 : ℂ) = fresnelMain κ ω := by
  have rp : 0 < 2 * Real.pi / ω := by positivity
  rw [gaussian_boundary_base hκ hω]
  have half : (1 / 2 : ℂ) = Complex.ofReal (1 / 2 : ℝ) := by push_cast; ring
  rw [half, imaginary_axis_cpow hκ rp, fresnelMain, Real.sqrt_eq_rpow, mul_comm]
  congr 1
  rw [wave_eq_exp, wave_eq_exp]
  congr 1
  push_cast
  ring

private theorem gaussian_cutoff_continuous (κ ω L : ℝ) :
    Continuous (fun η : ℝ => ∫ x in (0 : ℝ)..L, gaussianKernel (dampedParameter κ ω η) x) := by
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume) _ 0 L
  unfold Function.uncurry gaussianKernel dampedParameter
  fun_prop

/-- Math Workspace anchor: h-84ee15f375cfe050
Removing the damping on finite intervals and using the uniform tail gives the ordinary Fresnel half-line value. -/
theorem fresnel_half_value {κ ω : ℝ} (hκ : κ = -1 ∨ κ = 1) (hω : 0 < ω) :
    gaussianHalf (dampedParameter κ ω 0) = fresnelMain κ ω / 2 := by
  let p := dampedParameter κ ω
  let compact := fun η R : ℝ => ∫ x in (0 : ℝ)..R, gaussianKernel (p η) x
  let value := fun η : ℝ => ((Real.pi : ℂ) / p η) ^ (1 / 2 : ℂ) / 2
  have p0 := dampedParameter_ne hκ hω 0
  have param_cont : Continuous p := by unfold p dampedParameter; fun_prop
  have on_slit : (Real.pi : ℂ) / p 0 ∈ slitPlane := by
    change (Real.pi : ℂ) / dampedParameter κ ω 0 ∈ slitPlane
    rw [gaussian_boundary_base hκ hω, Complex.mem_slitPlane_iff]
    right
    have rad_pos : 0 < 2 * Real.pi / ω := by positivity
    have k_ne : κ ≠ 0 := by rcases hκ with rfl | rfl <;> norm_num
    simpa [Complex.mul_im, Complex.mul_I_re, Complex.mul_I_im] using mul_ne_zero rad_pos.ne' k_ne
  have limit_value : Tendsto value (𝓝[>] (0 : ℝ)) (𝓝 (fresnelMain κ ω / 2)) := by
    let quotient := fun η : ℝ => (Real.pi : ℂ) / p η
    have cq : ContinuousAt quotient 0 := continuousAt_const.div param_cont.continuousAt p0
    have outer : ContinuousAt (fun z : ℂ => z ^ (1 / 2 : ℂ)) (quotient 0) := continuousAt_cpow_const on_slit
    have powered : ContinuousAt (fun η : ℝ => (quotient η) ^ (1 / 2 : ℂ)) 0 := outer.comp cq
    have boundary : value 0 = fresnelMain κ ω / 2 :=
      congrArg (fun z : ℂ => z / 2) (gaussian_boundary_value hκ hω)
    rw [← boundary]
    exact (powered.div_const (2 : ℂ)).tendsto.mono_left nhdsWithin_le_nhds
  have limit_cutoff (R : ℝ) (_ : 0 < R) :
      Tendsto (fun η => compact η R) (𝓝[>] (0 : ℝ)) (𝓝 (compact 0 R)) :=
    (gaussian_cutoff_continuous κ ω R).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have bound_cutoff (R : ℝ) (hR : 0 < R) :
      ∀ᶠ η in 𝓝[>] (0 : ℝ), ‖value η - compact η R‖ ≤ (2 / ω) * R⁻¹ := by
    filter_upwards [self_mem_nhdsWithin] with η hη
    have hp : 0 < (p η).re := by
      change 0 < (dampedParameter κ ω η).re
      rwa [dampedParameter_re]
    have p_ne := dampedParameter_ne hκ hω η
    change ‖((Real.pi : ℂ) / p η) ^ (1 / 2 : ℂ) / 2 -
      (∫ x in (0 : ℝ)..R, gaussianKernel (p η) x)‖ ≤ _
    rw [← gaussian_half_of_pos hp, gaussian_half_minus_cutoff hp.le p_ne hR]
    calc
      _ ≤ 2 / (‖(-2 : ℂ) * p η‖ * R) := gaussian_tail_improper_bound hp.le p_ne hR
      _ ≤ 2 / (ω * R) := div_le_div_of_nonneg_left (by norm_num) (mul_pos hω hR)
        (mul_le_mul_of_nonneg_right (dampedParameter_norm_slope hκ hω η) hR.le)
      _ = _ := by ring
  have improper := gaussian_half_tendsto (by simp [dampedParameter_re]) p0
  have error_decay : Tendsto (fun R : ℝ => (2 / ω) * R⁻¹) atTop (𝓝 0) := by
    simpa using tendsto_inv_atTop_zero.const_mul (2 / ω)
  exact improper_eq_of_uniform_tail limit_value limit_cutoff bound_cutoff improper error_decay

private theorem even_quadratic_interval (κ ω A : ℝ) :
    (∫ u in -A..0, quadraticWave κ ω u) = ∫ u in (0 : ℝ)..A, quadraticWave κ ω u := by
  have even (x : ℝ) : quadraticWave κ ω (-x) = quadraticWave κ ω x := quadraticWave_even κ ω x
  simpa only [zero_sub, neg_zero, even] using
    (intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := A) (quadraticWave κ ω) 0).symm

/-- Math Workspace anchor: h-84ee15f375cfe050
Both halves converge separately, with the same Fresnel half-line value. -/
theorem fresnel_improper_halves {κ ω : ℝ} (hκ : κ = -1 ∨ κ = 1) (hω : 0 < ω) :
    Tendsto (fun R : ℝ => ∫ x in (0 : ℝ)..R, quadraticWave κ ω x) atTop (𝓝 (fresnelMain κ ω / 2)) ∧
      Tendsto (fun R : ℝ => ∫ x in -R..0, quadraticWave κ ω x) atTop (𝓝 (fresnelMain κ ω / 2)) := by
  have damped := gaussian_half_tendsto (c := dampedParameter κ ω 0)
    (by rw [dampedParameter_re]) (dampedParameter_ne hκ hω 0)
  rw [fresnel_half_value hκ hω] at damped
  simp only [gaussianKernel_at_zero_damping] at damped
  exact ⟨damped, damped.congr (fun R => (even_quadratic_interval κ ω R).symm)⟩

theorem quadratic_wave_not_integrable (κ ω : ℝ) : ¬ Integrable (quadraticWave κ ω) := by
  intro h
  have norm_h : Integrable (fun _ : ℝ => (1 : ℝ)) := by simpa only [quadraticWave_norm] using h.norm
  have finite := (integrable_const_iff_isFiniteMeasure one_ne_zero).mp norm_h
  have contradiction := finite.measure_univ_lt_top
  rw [Real.volume_univ] at contradiction
  exact (lt_irrefl _ contradiction)

private theorem half_cutoff_bound {κ ω : ℝ} (hκ : κ = -1 ∨ κ = 1) (hω : 0 < ω)
    {L : ℝ} (hL : 0 < L) :
    ‖(∫ x in (0 : ℝ)..L, quadraticWave κ ω x) - fresnelMain κ ω / 2‖ ≤ (2 / ω) * L⁻¹ := by
  let c := dampedParameter κ ω 0
  have positive : 0 ≤ c.re := by simp [c, dampedParameter_re]
  have nonzero := dampedParameter_ne hκ hω 0
  have eq := gaussian_half_minus_cutoff positive nonzero hL
  change gaussianHalf (dampedParameter κ ω 0) -
    (∫ x in (0 : ℝ)..L, gaussianKernel (dampedParameter κ ω 0) x) = gaussianTail c L at eq
  rw [fresnel_half_value hκ hω] at eq
  simp only [gaussianKernel_at_zero_damping] at eq
  rw [norm_sub_rev, eq]
  calc
    _ ≤ 2 / (‖(-2 : ℂ) * c‖ * L) := gaussian_tail_improper_bound positive nonzero hL
    _ ≤ 2 / (ω * L) := div_le_div_of_nonneg_left (by norm_num) (mul_pos hω hL)
      (mul_le_mul_of_nonneg_right (dampedParameter_norm_slope hκ hω 0) hL.le)
    _ = _ := by ring

/-- Math Workspace anchor: h-84ee15f375cfe050
The exact two-tailed truncation estimate of Proposition 16.1. -/
theorem fresnel_truncation_bound {κ ω A B : ℝ} (hκ : κ = -1 ∨ κ = 1) (hω : 0 < ω)
    (hA : 0 < A) (hB : 0 < B) :
    ‖fresnelMoment κ ω A B - fresnelMain κ ω‖ ≤ (2 / ω) * (A⁻¹ + B⁻¹) := by
  let left := ∫ x in (0 : ℝ)..A, quadraticWave κ ω x
  let right := ∫ x in (0 : ℝ)..B, quadraticWave κ ω x
  have split : fresnelMoment κ ω A B - fresnelMain κ ω =
      (left - fresnelMain κ ω / 2) + (right - fresnelMain κ ω / 2) := by
    rw [fresnelMoment, ← integral_add_adjacent_intervals
      ((quadraticWave_continuous κ ω).intervalIntegrable (-A) 0)
      ((quadraticWave_continuous κ ω).intervalIntegrable 0 B), even_quadratic_interval]
    dsimp [left, right]
    ring
  rw [split]
  exact (norm_add_le _ _).trans ((add_le_add
    (half_cutoff_bound hκ hω hA) (half_cutoff_bound hκ hω hB)).trans_eq (by ring))

/-- Math Workspace anchor: h-b5b8edd67e8b8c35
The two phases in Exercise 16.1 have the requested common bound, and are conjugates. -/
theorem fresnel_tail_exercise {ω : ℝ} (hω : 0 < ω) :
    ‖fresnelMoment 1 ω 1 2 - fresnelMain 1 ω‖ ≤ 3 / ω ∧
      ‖fresnelMoment (-1) ω 1 2 - fresnelMain (-1) ω‖ ≤ 3 / ω ∧
      fresnelMain (-1) ω = star (fresnelMain 1 ω) ∧
      fresnelMoment (-1) ω 1 2 = star (fresnelMoment 1 ω 1 2) := by
  have budget : 2 / ω * ((1 : ℝ)⁻¹ + (2 : ℝ)⁻¹) = 3 / ω := by ring
  refine ⟨(fresnel_truncation_bound (Or.inr rfl) hω (by norm_num) (by norm_num)).trans_eq budget,
    (fresnel_truncation_bound (Or.inl rfl) hω (by norm_num) (by norm_num)).trans_eq budget,
    fresnelMain_phase_neg 1 ω, ?_⟩
  unfold fresnelMoment
  simp_rw [show ∀ u : ℝ, quadraticWave (-1) ω u = star (quadraticWave 1 ω u) from
    fun u => quadraticWave_phase_neg 1 ω u]
  have mapped := (Complex.conjCLE : ℂ →L[ℝ] ℂ).intervalIntegral_comp_comm (μ := volume)
    ((quadraticWave_continuous 1 ω).intervalIntegrable (-1) 2)
  exact mapped

end
end MathLibrary.NumericalAnalysis.Quadrature.Stationary
