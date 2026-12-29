import MathLibrary.MathematicalRelativity.FLRWExponentialDistances
import MathLibrary.MathematicalRelativity.FLRWRedshiftDrift

/-! Direct integration of repeated fixed-source light paths for the exponential scale. -/

open Set MeasureTheory
open scoped Interval

namespace MathLibrary.MathematicalRelativity

/-- The explicit emission clock for a constant-Hubble scale at fixed comoving radius.
Math Workspace anchor: h-f7dbe41261309aa3 -/
noncomputable def flrwExponentialEmission (H χ t : ℝ) : ℝ :=
  -Real.log (Real.exp (-H*t)+H*χ)/H

private theorem exponential_emission_identity {H χ : ℝ} (hH : 0 < H) (hχ : 0 < χ) (t : ℝ) :
    Real.exp (-H*flrwExponentialEmission H χ t) = Real.exp (-H*t)+H*χ := by
  have hPos : 0 < Real.exp (-H*t)+H*χ := add_pos (Real.exp_pos _) (mul_pos hH hχ)
  unfold flrwExponentialEmission
  convert Real.exp_log hPos using 2
  field_simp [hH.ne']

private theorem exponential_drift_scale_derivative (H t : ℝ) :
    HasDerivAt (flrwExponentialScale H 0) (H*flrwExponentialScale H 0 t) t := by
  have h := ((hasDerivAt_id t).const_mul H).exp
  have hf : flrwExponentialScale H 0 = fun q => Real.exp (H*q) := by
    funext q
    simp [flrwExponentialScale]
  rw [hf]
  simpa only [id_eq, mul_one, mul_comm] using h

/-- In the same cosmic time coordinate, the Hubble rate of the exponential scale is exactly H.
Math Workspace anchor: h-f7dbe41261309aa3 -/
theorem flrw_exponential_hubble (H : ℝ) :
    flrwCosmicHubble (flrwExponentialScale H 0) = fun _ => H := by
  funext t
  rw [flrwCosmicHubble, (exponential_drift_scale_derivative H t).deriv]
  exact mul_div_cancel_right₀ H (Real.exp_pos _).ne'

private theorem exponential_inverse_scale_integral {H : ℝ} (hH : 0 < H) (em obs : ℝ) :
    (∫ t in em..obs, (flrwExponentialScale H 0 t)⁻¹) =
      (Real.exp (-H*em)-Real.exp (-H*obs))/H := by
  let F : ℝ → ℝ := fun t => -(Real.exp (-H*t))/H
  have hF (q : ℝ) : HasDerivAt F (flrwExponentialScale H 0 q)⁻¹ q := by
    have hx := (((hasDerivAt_id q).const_mul (-H)).exp.neg).div_const H
    convert hx using 1
    simp only [flrwExponentialScale, sub_zero, ← Real.exp_neg, neg_mul, mul_one, id_eq]
    field_simp [hH.ne']
  have hc : Continuous (fun t => (flrwExponentialScale H 0 t)⁻¹) := by
    change Continuous (fun t => (Real.exp (H*(t-0)))⁻¹)
    exact ((Real.continuous_exp.comp (continuous_const.mul (continuous_id.sub continuous_const)))).inv₀
      (fun _ => (Real.exp_pos _).ne')
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun q _ => hF q) (hc.intervalIntegrable em obs)]
  dsimp [F]
  ring

private theorem exponential_redshift_closed {H χ : ℝ} (hH : 0 < H) (hχ : 0 < χ) (t : ℝ) :
    flrwSameSourceRedshift (flrwExponentialScale H 0) (flrwExponentialEmission H χ) t =
      H*χ*Real.exp (H*t) := by
  have hEx : Real.exp (H*t) * Real.exp (-H*t) = 1 := by
    rw [← Real.exp_add, show H*t + -H*t = 0 by ring, Real.exp_zero]
  simp only [flrwSameSourceRedshift, flrwExponentialScale, sub_zero, div_eq_mul_inv, ← Real.exp_neg]
  rw [← neg_mul, exponential_emission_identity hH hχ t, mul_add, hEx]
  ring

/-- The explicit exponential clock solves the real fixed-source integral, and its actual
first and second receiving-time derivatives agree with the general drift formulas.
Math Workspace anchor: h-f7dbe41261309aa3 -/
theorem flrw_exponential_same_source_drift {H χ : ℝ} (hH : 0 < H) (hχ : 0 < χ) (obs : ℝ) :
    let a := flrwExponentialScale H 0
    let emit := flrwExponentialEmission H χ
    let Z := flrwSameSourceRedshift a emit
    let rate := flrwCosmicHubble a
    emit obs < obs ∧
      (∫ t in emit obs..obs, (a t)⁻¹) =
        (Real.exp (-H*emit obs)-Real.exp (-H*obs))/H ∧
      (∫ t in emit obs..obs, (a t)⁻¹) = χ ∧
      Z obs = H*χ*Real.exp (H*obs) ∧
      HasDerivAt Z (H*Z obs) obs ∧ HasDerivAt (deriv Z) (H^2*Z obs) obs ∧
      (1+Z obs)*rate obs-rate (emit obs) = H*Z obs ∧
      rate obs*deriv Z obs+(1+Z obs)*deriv rate obs-deriv rate (emit obs)/(1+Z obs) =
        H^2*Z obs := by
  let a := flrwExponentialScale H 0
  let emit := flrwExponentialEmission H χ
  let Z := flrwSameSourceRedshift a emit
  let rate := flrwCosmicHubble a
  have hE : Real.exp (-H*emit obs) = Real.exp (-H*obs)+H*χ :=
    exponential_emission_identity hH hχ obs
  have hlt : Real.exp (-H*obs) < Real.exp (-H*emit obs) := by
    rw [hE]
    linarith [mul_pos hH hχ]
  have hOrder : emit obs < obs := by
    apply lt_of_not_ge
    intro hGe
    linarith only [mul_le_mul_of_nonneg_left hGe hH.le, Real.exp_lt_exp.mp hlt]
  have hInt := exponential_inverse_scale_integral hH (emit obs) obs
  have hConst : (∫ t in emit obs..obs, (a t)⁻¹) = χ := by
    rw [hInt, hE, add_sub_cancel_left, mul_div_cancel_left₀ χ hH.ne']
  have hZEq : Z = fun t => H*χ*Real.exp (H*t) :=
    funext (exponential_redshift_closed hH hχ)
  have hZ (q : ℝ) : HasDerivAt Z (H*Z q) q := by
    have h := (((hasDerivAt_id q).const_mul H).exp.const_mul (H*χ))
    rw [hZEq]
    convert h using 1
    simp only [id_eq, mul_one]
    ring
  have hZPrime : deriv Z = fun t => H*Z t := funext (fun t => (hZ t).deriv)
  have hZ₂ : HasDerivAt (deriv Z) (H^2*Z obs) obs := by
    rw [hZPrime]
    convert (hZ obs).const_mul H using 1
    ring
  have hr : rate = fun _ => H := flrw_exponential_hubble H
  refine ⟨hOrder, hInt, hConst, congrFun hZEq obs, hZ obs, hZ₂, ?_, ?_⟩
  · change (1+Z obs)*rate obs-rate (emit obs) = H*Z obs
    rw [hr]
    ring
  · change rate obs*deriv Z obs+(1+Z obs)*deriv rate obs-deriv rate (emit obs)/(1+Z obs) =
        H^2*Z obs
    rw [hr, hZPrime]
    simp
    ring

end MathLibrary.MathematicalRelativity
