import MathLibrary.NumericalAnalysis.Quadrature.Filon.Panel.Weights
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Exact finite Fresnel moments and the affine fitted rule -/

open Complex MeasureTheory Set intervalIntegral
open MathLibrary.NumericalAnalysis.Quadrature.Filon (wave wave_eq_exp wave_hasDerivAt wave_norm)

namespace MathLibrary.NumericalAnalysis.Quadrature.Stationary

noncomputable section

/-- The quadratic phase in the source, expressed using the preceding chapter's complex wave. -/
def quadraticWave (κ ω u : ℝ) : ℂ := wave (κ * ω) (u ^ 2 / 2)

theorem quadraticWave_eq_exp (κ ω u : ℝ) :
    quadraticWave κ ω u = Complex.exp ((Complex.ofReal (κ * ω / 2)) * (u : ℂ) ^ 2 * I) := by
  rw [quadraticWave, wave_eq_exp]
  congr 1
  push_cast
  ring

theorem quadraticWave_continuous (κ ω : ℝ) : Continuous (quadraticWave κ ω) := by
  change Continuous (fun u : ℝ => quadraticWave κ ω u)
  simp_rw [quadraticWave_eq_exp]
  fun_prop

theorem quadraticWave_even (κ ω : ℝ) : Function.Even (quadraticWave κ ω) := by
  intro u
  simp [quadraticWave]

theorem quadraticWave_norm (κ ω u : ℝ) : ‖quadraticWave κ ω u‖ = 1 := wave_norm _ _

theorem quadraticWave_phase_neg (κ ω u : ℝ) :
    quadraticWave (-κ) ω u = star (quadraticWave κ ω u) := by
  rw [quadraticWave_eq_exp, quadraticWave_eq_exp]
  change _ = (starRingEnd ℂ) (Complex.exp _)
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, map_pow, Complex.conj_ofReal, Complex.conj_I, neg_mul, neg_div,
    Complex.ofReal_neg, mul_neg]

/-- The factor multiplying u in the derivative of the quadratic wave. -/
def quadraticSlope (κ ω : ℝ) : ℂ := Complex.ofReal (κ * ω) * I

theorem quadraticSlope_norm {κ ω : ℝ} (hκ : κ = -1 ∨ κ = 1) (hω : 0 < ω) :
    ‖quadraticSlope κ ω‖ = ω := by
  rw [quadraticSlope, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul,
    abs_of_pos hω]
  rcases hκ with rfl | rfl <;> simp

theorem quadraticSlope_ne_zero {κ ω : ℝ} (hκ : κ = -1 ∨ κ = 1) (hω : 0 < ω) :
    quadraticSlope κ ω ≠ 0 :=
  norm_pos_iff.mp ((quadraticSlope_norm hκ hω).symm ▸ hω)

theorem quadraticWave_deriv (κ ω u : ℝ) :
    HasDerivAt (quadraticWave κ ω) (quadraticSlope κ ω * (u : ℂ) * quadraticWave κ ω u) u := by
  have inner : HasDerivAt (fun t : ℝ => t ^ 2 / 2) u u := by
    convert ((hasDerivAt_id u).pow 2).div_const 2 using 1
    simp
  have chain := (wave_hasDerivAt (κ * ω) (u ^ 2 / 2)).scomp u inner
  convert chain using 1
  rw [quadraticSlope, quadraticWave]
  change _ = (u : ℂ) * (Complex.ofReal (κ * ω) * I * wave (κ * ω) (u ^ 2 / 2))
  ring

/-- The finite oscillatory integral of a real amplitude on the signed spans. -/
def quadraticIntegral (ψ : ℝ → ℝ) (κ ω A B : ℝ) : ℂ :=
  ∫ u in -A..B, (ψ u : ℂ) * quadraticWave κ ω u

/-- The zeroth Fresnel moment on the actual finite integration interval. -/
def fresnelMoment (κ ω A B : ℝ) : ℂ := ∫ u in -A..B, quadraticWave κ ω u

/-- Math Workspace anchor: h-420230b46c513ba2
On a finite interval, scaling the variable removes the positive frequency from the phase. -/
theorem fresnel_scale {κ ω : ℝ} (hω : 0 < ω) (A B : ℝ) :
    fresnelMoment κ ω A B =
      (Real.sqrt ω : ℂ)⁻¹ * fresnelMoment κ 1 (Real.sqrt ω * A) (Real.sqrt ω * B) := by
  let r := Real.sqrt ω
  have hr : 0 < r := Real.sqrt_pos.mpr hω
  have hr2 : r ^ 2 = ω := Real.sq_sqrt hω.le
  have phase (u : ℝ) : quadraticWave κ 1 (r * u) = quadraticWave κ ω u := by
    rw [quadraticWave_eq_exp, quadraticWave_eq_exp]
    congr 1
    push_cast
    rw [mul_pow, ← Complex.ofReal_pow, hr2]
    ring
  have adjust := intervalIntegral.smul_integral_comp_mul_left (a := -A) (b := B) (quadraticWave κ 1) r
  simp only [phase, mul_neg] at adjust
  change (r : ℂ) * fresnelMoment κ ω A B = fresnelMoment κ 1 (r * A) (r * B) at adjust
  rw [← adjust, ← mul_assoc, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hr.ne'), one_mul]

/-- Math Workspace anchor: h-420230b46c513ba2
The exact first moment follows from the primitive obtained by absorbing the factor u. -/
theorem quadratic_first_moment {κ ω : ℝ} (hκ : κ = -1 ∨ κ = 1) (hω : 0 < ω) (a b : ℝ) :
    (∫ u in a..b, (u : ℂ) * quadraticWave κ ω u) =
      (quadraticWave κ ω b - quadraticWave κ ω a) / quadraticSlope κ ω := by
  have nonzero := quadraticSlope_ne_zero hκ hω
  have primitive (u : ℝ) :
      HasDerivAt (fun t : ℝ => quadraticWave κ ω t / quadraticSlope κ ω)
        ((u : ℂ) * quadraticWave κ ω u) u := by
    convert (quadraticWave_deriv κ ω u).div_const (quadraticSlope κ ω) using 1
    rw [mul_assoc, mul_comm (quadraticSlope κ ω), mul_div_cancel_right₀ _ nonzero]
  have integral := integral_eq_sub_of_hasDerivAt (a := a) (b := b) (fun v _ => primitive v)
    ((Complex.continuous_ofReal.mul (quadraticWave_continuous κ ω)).intervalIntegrable a b)
  rw [integral, sub_div]

/-- The fitted rule integrates the tangent amplitude, keeping the two finite moments. -/
def fittedRule (ψ first : ℝ → ℝ) (κ ω A B : ℝ) : ℂ :=
  quadraticIntegral (fun u => ψ 0 + first 0 * u) κ ω A B

private theorem interval_const_mul {a b : ℝ} (c : ℂ) (f : ℝ → ℂ) :
    (∫ u in a..b, c * f u) = c * ∫ u in a..b, f u :=
  intervalIntegral.integral_const_mul c f

theorem quadratic_affine_integral {κ ω : ℝ} (hκ : κ = -1 ∨ κ = 1) (hω : 0 < ω)
    (c m A B : ℝ) :
    quadraticIntegral (fun u => c + m * u) κ ω A B =
      (c : ℂ) * fresnelMoment κ ω A B +
        (m : ℂ) * ((quadraticWave κ ω B - quadraticWave κ ω A) / quadraticSlope κ ω) := by
  have split (u : ℝ) : (Complex.ofReal (c + m * u)) * quadraticWave κ ω u =
      (c : ℂ) * quadraticWave κ ω u + (m : ℂ) * ((u : ℂ) * quadraticWave κ ω u) := by
    rw [Complex.ofReal_add, Complex.ofReal_mul]
    ring
  have h₁ : Continuous (fun u => (c : ℂ) * quadraticWave κ ω u) :=
    continuous_const.mul (quadraticWave_continuous κ ω)
  have h₂ : Continuous (fun u : ℝ => (m : ℂ) * ((u : ℂ) * quadraticWave κ ω u)) :=
    continuous_const.mul (Complex.continuous_ofReal.mul (quadraticWave_continuous κ ω))
  unfold quadraticIntegral fresnelMoment
  simp_rw [split]
  rw [intervalIntegral.integral_add (h₁.intervalIntegrable _ _) (h₂.intervalIntegrable _ _),
    interval_const_mul (a := -A) (b := B) (c : ℂ) (quadraticWave κ ω),
    interval_const_mul (a := -A) (b := B) (m : ℂ) (fun u : ℝ => (u : ℂ) * quadraticWave κ ω u),
    quadratic_first_moment hκ hω, quadraticWave_even κ ω A]

/-- Math Workspace anchor: h-420230b46c513ba2
Both exact weights in the textbook fitted rule are obtained by integrating the tangent. -/
theorem fitted_rule_weights (ψ first : ℝ → ℝ) {κ ω : ℝ} (hκ : κ = -1 ∨ κ = 1) (hω : 0 < ω)
    (A B : ℝ) :
    fittedRule ψ first κ ω A B =
      (ψ 0 : ℂ) * fresnelMoment κ ω A B +
        (first 0 : ℂ) * ((quadraticWave κ ω B - quadraticWave κ ω A) / quadraticSlope κ ω) :=
  quadratic_affine_integral hκ hω (ψ 0) (first 0) A B

/-- Math Workspace anchor: h-af18ddcc1cd2e473
The actual affine integral on the asymmetric interval in Exercise 16.3. -/
theorem affine_fresnel_exercise {ω : ℝ} (hω : 0 < ω) :
    quadraticIntegral (fun u => 3 + 2 * u) 1 ω 1 2 =
      3 * fresnelMoment 1 ω 1 2 +
        2 * ((Complex.exp (2 * (ω : ℂ) * I) - Complex.exp ((ω : ℂ) * I / 2)) / ((ω : ℂ) * I)) := by
  rw [quadratic_affine_integral (Or.inr rfl) hω, quadraticWave_eq_exp, quadraticWave_eq_exp, quadraticSlope]
  push_cast
  ring_nf

/-- Math Workspace anchor: h-eceec707d2c27b59
The odd linear term cancels on the exercise's symmetric interval. -/
theorem affine_fresnel_exercise_symmetric {ω : ℝ} (hω : 0 < ω) :
    quadraticIntegral (fun u => 3 + 2 * u) 1 ω 2 2 = 3 * fresnelMoment 1 ω 2 2 ∧
      (∫ u in (-2 : ℝ)..2, (u : ℂ) * quadraticWave 1 ω u) = 0 := by
  constructor
  · rw [quadratic_affine_integral (Or.inr rfl) hω]
    simp
  · rw [quadratic_first_moment (Or.inr rfl) hω, quadraticWave_even, sub_self, zero_div]

end
end MathLibrary.NumericalAnalysis.Quadrature.Stationary
