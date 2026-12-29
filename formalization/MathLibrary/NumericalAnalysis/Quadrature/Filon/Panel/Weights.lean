import MathLibrary.NumericalAnalysis.Quadrature.TanhSinh.Infinite.FourierBound
import MathLibrary.NumericalAnalysis.Quadrature.Trapezoidal.SinglePanel
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

/-! # The single-panel Filon weights for a linear phase -/

open Complex Filter MeasureTheory Set intervalIntegral
open MathLibrary.NumericalAnalysis.Quadrature.Trapezoidal
open scoped Topology Interval

namespace MathLibrary.NumericalAnalysis.Quadrature.Filon

noncomputable section

/-- The oscillating factor is the chapter 14 Fourier phase at negative angular frequency. -/
def wave (ω x : ℝ) : ℂ := TanhSinh.fourierPhase (fun _ => 1) (-ω) (x : ℂ)

theorem wave_eq_exp (ω x : ℝ) : wave ω x = Complex.exp ((ω : ℂ) * (x : ℂ) * I) := by
  simp [wave, TanhSinh.fourierPhase]

@[simp] theorem wave_zero_frequency (x : ℝ) : wave 0 x = 1 := by simp [wave_eq_exp]

theorem wave_continuous (ω : ℝ) : Continuous (wave ω) := by
  change Continuous (fun x : ℝ => wave ω x)
  simp_rw [wave_eq_exp]
  fun_prop

theorem wave_norm (ω x : ℝ) : ‖wave ω x‖ = 1 := by
  rw [wave_eq_exp, Complex.norm_exp, Complex.mul_I_re, Complex.mul_im]
  simp

theorem wave_hasDerivAt (ω x : ℝ) :
    HasDerivAt (wave ω) (((ω : ℂ) * I) * wave ω x) x := by
  have differential := ((Complex.hasDerivAt_exp ((ω : ℂ) * (x : ℂ) * I)).comp (x : ℂ)
    (((hasDerivAt_id (x : ℂ)).const_mul (ω : ℂ)).mul_const I)).comp_ofReal
  convert differential using 1
  · funext t
    exact wave_eq_exp ω t
  · simp [wave_eq_exp, mul_comm]

private theorem wave_frequency_deriv (ω x : ℝ) :
    HasDerivAt (fun v : ℝ => wave v x) ((x : ℂ) * I * wave ω x) ω := by
  have differential := ((Complex.hasDerivAt_exp ((ω : ℂ) * (x : ℂ) * I)).comp (ω : ℂ)
    (((hasDerivAt_id (ω : ℂ)).mul_const (x : ℂ)).mul_const I)).comp_ofReal
  convert differential using 1
  · funext t
    exact wave_eq_exp t x
  · simp [wave_eq_exp, mul_comm]

/-- Integrate the actual weighted amplitude with its exact complex phase. -/
def oscillatoryIntegral (f : ℝ → ℝ) (ω a b : ℝ) : ℂ :=
  ∫ x in a..b, (f x : ℂ) * wave ω x

/-- On a single panel only the amplitude is replaced, using its affine secant. -/
def filonPanel (f : ℝ → ℝ) (ω a b : ℝ) : ℂ :=
  oscillatoryIntegral (secant f a b) ω a b

/-- The rule on an ordered mesh uses the secant separately on each consecutive panel. -/
def filonRule (f : ℝ → ℝ) (ω : ℝ) (nodes : ℕ → ℝ) (n : ℕ) : ℂ :=
  ∑ j ∈ Finset.range n, filonPanel f ω (nodes j) (nodes (j + 1))

/-- The primitive for a constant amplitude at any nonzero angular frequency. -/
theorem integral_wave {ω : ℝ} (hω : ω ≠ 0) (a b : ℝ) :
    (∫ x in a..b, wave ω x) = (wave ω b - wave ω a) / ((ω : ℂ) * I) := by
  have frequency_ne : (ω : ℂ) * I ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hω) I_ne_zero
  simp_rw [wave_eq_exp, show ∀ x : ℝ, (ω : ℂ) * (x : ℂ) * I = ((ω : ℂ) * I) * (x : ℂ) from
    fun _ => by ring]
  exact integral_exp_mul_complex frequency_ne

/-- Math Workspace anchor: h-a0a037a63697ff38
The normalized zeroth moment in the panel formula. -/
theorem unit_wave_integral (z : ℝ) :
    (∫ t in (-1 : ℝ)..1, wave z t) = (2 : ℂ) * (Real.sinc z : ℂ) := by
  by_cases hz : z = 0
  · subst z
    simp only [wave_zero_frequency, Real.sinc_zero, Complex.ofReal_one, mul_one, intervalIntegral.integral_const]
    change Complex.ofReal ((1 : ℝ) - (-1 : ℝ)) * 1 = 2
    norm_num
  have scale := intervalIntegral.smul_integral_comp_mul_left
    (a := (-1 : ℝ)) (b := 1) (fun t : ℝ => Complex.exp ((t : ℂ) * I)) z
  simp only [mul_neg, mul_one] at scale
  rw [integral_exp_mul_I_eq_sinc] at scale
  change (z : ℂ) * (∫ t in (-1 : ℝ)..1, Complex.exp (((z * t : ℝ) : ℂ) * I)) =
    (2 : ℂ) * (z : ℂ) * (Real.sinc z : ℂ) at scale
  apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hz)
  calc
    _ = (2 : ℂ) * (z : ℂ) * (Real.sinc z : ℂ) := by
      simpa only [wave_eq_exp, Complex.ofReal_mul] using scale
    _ = _ := by ring

private theorem unit_integral_const_mul (c : ℂ) (g : ℝ → ℂ) :
    (∫ t in (-1 : ℝ)..1, c * g t) = c * ∫ t in (-1 : ℝ)..1, g t :=
  intervalIntegral.integral_const_mul c g

private theorem unit_sinc_derivative (z : ℝ) :
    DifferentiableAt ℝ Real.sinc z ∧
      (∫ t in (-1 : ℝ)..1, (t : ℂ) * wave z t) = -(2 : ℂ) * I * Complex.ofReal (deriv Real.sinc z) := by
  let d := fun (v t : ℝ) => (t : ℂ) * I * wave v t
  have cont (v : ℝ) : Continuous (d v) := by
    dsimp [d]
    exact (Complex.continuous_ofReal.mul continuous_const).mul (wave_continuous v)
  have within (t : ℝ) (ht : t ∈ Ι (-1 : ℝ) 1) (v : ℝ) : ‖d v t‖ ≤ 1 := by
    have htc : t ∈ Icc (-1 : ℝ) 1 := by
      simpa [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] using uIoc_subset_uIcc ht
    simpa only [d, norm_mul, Complex.norm_I, wave_norm, mul_one, Complex.norm_real, Real.norm_eq_abs]
      using (abs_le.mpr htc)
  have differentiated := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (a := (-1 : ℝ)) (b := 1) (bound := fun _ : ℝ => 1)
    (F := wave) (F' := d) (s := univ) (x₀ := z) univ_mem
    (Eventually.of_forall (fun v => (wave_continuous v).aestronglyMeasurable))
    ((wave_continuous z).intervalIntegrable (-1) 1) (cont z |>.aestronglyMeasurable)
    (Eventually.of_forall (fun t ht v _ => within t ht v))
    (continuous_const.intervalIntegrable _ _) (Eventually.of_forall (fun t _ v _ =>
      wave_frequency_deriv v t))).2
  let J := ∫ t in (-1 : ℝ)..1, (t : ℂ) * wave z t
  have factor :
      (∫ t in (-1 : ℝ)..1, d z t) = I * J := by
    calc
      _ = ∫ t in (-1 : ℝ)..1, I * ((t : ℂ) * wave z t) := by
        congr 1
        funext t
        dsimp [d]
        ring
      _ = _ := unit_integral_const_mul I (fun t : ℝ => (t : ℂ) * wave z t)
  simp_rw [unit_wave_integral] at differentiated
  rw [factor] at differentiated
  have normalized : HasDerivAt (fun v : ℝ => (Real.sinc v : ℂ)) ((1 / 2 : ℂ) * (I * J)) z := by
    convert differentiated.const_mul (1 / 2 : ℂ) using 1
    funext v
    ring
  have real_deriv : HasDerivAt Real.sinc (((1 / 2 : ℂ) * (I * J)).re) z := by
    simpa only [Function.comp_def, Complex.reCLM_apply, Complex.ofReal_re] using
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt z normalized
  have exact_deriv : ((1 / 2 : ℂ) * (I * J)) = Complex.ofReal (deriv Real.sinc z) := by
    rw [real_deriv.deriv]
    exact normalized.unique real_deriv.ofReal_comp
  refine ⟨real_deriv.differentiableAt, ?_⟩
  change J = _
  rw [← exact_deriv]
  calc
    J = -(I * I) * J := by simp [Complex.I_mul_I]
    _ = -(2 : ℂ) * I * ((1 / 2 : ℂ) * (I * J)) := by ring

theorem sinc_differentiable : Differentiable ℝ Real.sinc :=
  fun z => (unit_sinc_derivative z).1

/-- Math Workspace anchor: h-a0a037a63697ff38
The normalized first moment uses the actual derivative of the continuous sinc function. -/
theorem unit_wave_first_moment (z : ℝ) :
    (∫ t in (-1 : ℝ)..1, (t : ℂ) * wave z t) = -(2 : ℂ) * I * Complex.ofReal (deriv Real.sinc z) :=
  (unit_sinc_derivative z).2

theorem sinc_deriv_zero : deriv Real.sinc 0 = 0 := by
  have h := unit_wave_first_moment 0
  have integral : (∫ t in (-1 : ℝ)..1, (t : ℂ)) = 0 := by
    rw [intervalIntegral.integral_ofReal, integral_id]
    norm_num
  simp only [wave_zero_frequency, mul_one, integral] at h
  have real_zero := congrArg Complex.im h
  simpa [Complex.mul_im, Complex.mul_re] using real_zero.symm

theorem sinc_deriv_of_ne_zero {z : ℝ} (hz : z ≠ 0) :
    deriv Real.sinc z = (z * Real.cos z - Real.sin z) / z ^ 2 := by
  have quotient := (Real.hasDerivAt_sin z).div (hasDerivAt_id z) hz
  have original := quotient.congr_of_eventuallyEq (by
    filter_upwards [eventually_ne_nhds hz] with v hv
    exact Real.sinc_of_ne_zero hv)
  rw [original.deriv]
  simp [mul_comm]

/-- Math Workspace anchor: h-a0a037a63697ff38
The panel formula uses the midpoint, the two samples and the sinc moments. -/
theorem filon_panel_weights (f : ℝ → ℝ) (ω : ℝ) {a b : ℝ} (hab : a < b) :
    filonPanel f ω a b =
      wave ω ((a + b) / 2) * (Complex.ofReal (b - a)) *
        ((Complex.ofReal ((f a + f b) / 2)) * (Real.sinc (ω * ((b - a) / 2)) : ℂ) -
          I * (Complex.ofReal ((f b - f a) / 2)) * Complex.ofReal (deriv Real.sinc (ω * ((b - a) / 2)))) := by
  let r := (b - a) / 2
  let m := (a + b) / 2
  let z := ω * r
  let mean := (f a + f b) / 2
  let slope := (f b - f a) / 2
  have left : r * (-1 : ℝ) + m = a := by dsimp [r, m]; ring
  have right : r * (1 : ℝ) + m = b := by dsimp [r, m]; ring
  have secant_local (t : ℝ) : secant f a b (r * t + m) = mean + slope * t := by
    rw [secant_eq_weights f hab.ne]
    dsimp [r, m, mean, slope]
    field_simp [sub_pos.mpr hab |>.ne']
    ring
  have phase_local (t : ℝ) : wave ω (r * t + m) = wave ω m * wave z t := by
    simp only [wave_eq_exp, ← Complex.exp_add, z, Complex.ofReal_add, Complex.ofReal_mul]
    congr 1
    ring
  have normalized :
      filonPanel f ω a b = (r : ℂ) * (∫ t in (-1 : ℝ)..1, (secant f a b (r * t + m) : ℂ) * wave ω (r * t + m)) := by
    have subst := intervalIntegral.smul_integral_comp_mul_add (a := (-1 : ℝ)) (b := 1)
      (fun t : ℝ => (secant f a b t : ℂ) * wave ω t) r m
    rw [left, right] at subst
    change (r : ℂ) * (∫ t in (-1 : ℝ)..1, (secant f a b (r * t + m) : ℂ) * wave ω (r * t + m)) =
      filonPanel f ω a b at subst
    exact subst.symm
  rw [normalized]
  have split (t : ℝ) :
      (secant f a b (r * t + m) : ℂ) * wave ω (r * t + m) =
        wave ω m * ((mean : ℂ) * wave z t + (slope : ℂ) * ((t : ℂ) * wave z t)) := by
    rw [secant_local, phase_local, Complex.ofReal_add, Complex.ofReal_mul]
    ring
  have c₁ : Continuous (fun t : ℝ => (mean : ℂ) * wave z t) :=
    continuous_const.mul (wave_continuous z)
  have c₂ : Continuous (fun t : ℝ => (slope : ℂ) * ((t : ℂ) * wave z t)) :=
    continuous_const.mul (Complex.continuous_ofReal.mul (wave_continuous z))
  simp_rw [split]
  rw [unit_integral_const_mul (wave ω m) (fun t : ℝ =>
      (mean : ℂ) * wave z t + (slope : ℂ) * ((t : ℂ) * wave z t)),
    intervalIntegral.integral_add (c₁.intervalIntegrable _ _) (c₂.intervalIntegrable _ _),
    unit_integral_const_mul (mean : ℂ) (wave z),
    unit_integral_const_mul (slope : ℂ) (fun t : ℝ => (t : ℂ) * wave z t),
    unit_wave_integral, unit_wave_first_moment]
  change (r : ℂ) * (wave ω m * ((mean : ℂ) * (2 * (Real.sinc z : ℂ)) +
    (slope : ℂ) * (-2 * I * Complex.ofReal (deriv Real.sinc z)))) =
      wave ω m * (Complex.ofReal (b - a)) *
        ((mean : ℂ) * (Real.sinc z : ℂ) - I * (slope : ℂ) * Complex.ofReal (deriv Real.sinc z))
  have width : (Complex.ofReal (b - a)) = 2 * (r : ℂ) := by
    dsimp [r]
    push_cast
    ring
  rw [width]
  ring

theorem filon_zero_frequency (f : ℝ → ℝ) {a b : ℝ} (hab : a < b) :
    filonPanel f 0 a b = (trapezoidal_integral f 1 a b : ℂ) := by
  simp only [filonPanel, oscillatoryIntegral, wave_zero_frequency, mul_one]
  rw [intervalIntegral.integral_ofReal, integral_secant f hab.ne]

/-- Math Workspace anchor: h-8cb4eb1e23978af7
The affine exercise uses the single-panel formula with endpoints −1 and 3. -/
theorem affine_exercise_formula (ω : ℝ) :
    oscillatoryIntegral (fun x => 1 + 2 * x) ω (-1) 1 =
      2 * (Real.sinc ω : ℂ) - 4 * I * Complex.ofReal (deriv Real.sinc ω) := by
  let f := fun x : ℝ => 1 + 2 * x
  have exact_line : secant f (-1) 1 = f := by
    funext t
    simpa only [f, add_comm (2 * t) 1] using
      (secant_eq_affine_of_endpoints f (a := -1) (b := 1) (m := 2) (q := 1) (by norm_num)
        (by simp [f, add_comm]) (by simp [f, add_comm]) t)
  have rule : filonPanel f ω (-1) 1 = oscillatoryIntegral f ω (-1) 1 := by
    rw [filonPanel, exact_line]
  rw [← rule, filon_panel_weights f ω (by norm_num)]
  norm_num [f, wave_eq_exp]
  ring

/-- Math Workspace anchor: h-7467d74e17c1a1aa
The exact values at π and at zero in the paired affine solution. -/
theorem affine_exercise_values :
    oscillatoryIntegral (fun x => 1 + 2 * x) Real.pi (-1) 1 = 4 * I / (Real.pi : ℂ) ∧
      oscillatoryIntegral (fun x => 1 + 2 * x) 0 (-1) 1 = 2 := by
  constructor
  · rw [affine_exercise_formula, Real.sinc_of_ne_zero Real.pi_pos.ne',
      sinc_deriv_of_ne_zero Real.pi_pos.ne', Real.sin_pi, Real.cos_pi]
    push_cast
    have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
    field_simp
    ring
  · simp [affine_exercise_formula, sinc_deriv_zero]

end
end MathLibrary.NumericalAnalysis.Quadrature.Filon
