import MathLibrary.NumericalAnalysis.Quadrature.Filon.Panel.Weights
import MathLibrary.NumericalAnalysis.Quadrature.Trapezoidal.Composite
import MathLibrary.NumericalAnalysis.Interpolation.Remainder.Error

/-! # The two Filon error bounds on a single panel -/

open Complex Finset Filter MeasureTheory Set intervalIntegral
open MathLibrary.NumericalAnalysis.Quadrature.Trapezoidal
open MathLibrary.NumericalAnalysis.Interpolation
open scoped Topology

namespace MathLibrary.NumericalAnalysis.Quadrature.Filon

noncomputable section

/-- The secant slope determined by the endpoint samples. -/
def secantSlope (f : ℝ → ℝ) (a b : ℝ) : ℝ := (f b - f a) / (b - a)

/-- The real error of the affine interpolant. -/
def secantResidual (f : ℝ → ℝ) (a b x : ℝ) : ℝ := f x - secant f a b x

theorem secant_affine (f : ℝ → ℝ) {a b : ℝ} (ab : a < b) (x : ℝ) :
    secant f a b x = secantSlope f a b * x + (f a - secantSlope f a b * a) := by
  apply secant_eq_affine_of_endpoints f ab.ne
  · ring
  · unfold secantSlope
    field_simp [(sub_pos.mpr ab).ne']
    ring

theorem secant_continuous (f : ℝ → ℝ) {a b : ℝ} (ab : a < b) :
    Continuous (secant f a b) := by
  change Continuous (fun x : ℝ => secant f a b x)
  simp_rw [secant_affine f ab]
  fun_prop

private theorem secant_deriv (f : ℝ → ℝ) {a b : ℝ} (ab : a < b) (x : ℝ) :
    HasDerivAt (secant f a b) (secantSlope f a b) x := by
  simp_rw [show secant f a b = fun t => secantSlope f a b * t + (f a - secantSlope f a b * a)
    from funext (secant_affine f ab)]
  simpa using (((hasDerivAt_id x).const_mul (secantSlope f a b)).add_const
    (f a - secantSlope f a b * a))

private def jet (f first second : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0 => f
  | 1 => first
  | _ + 2 => second

private theorem jet_smooth {f first second : ℝ → ℝ} {a b : ℝ} (sm : C2OnInterval f first second a b) :
    ClosedIntervalDerivatives f (jet f first second) 2 a b where
  value := rfl
  continuous := by
    intro k hk
    interval_cases k
    · exact sm.continuous_f
    · exact sm.continuous_first
    · exact sm.continuous_second
  next := by
    intro k hk x hx
    interval_cases k
    · exact sm.deriv_f x hx
    · exact sm.deriv_first x hx

/-- Math Workspace anchor: h-8fe2f2476cb529ec
The two-point Lagrange error of Chapter 3, applied to the actual secant. -/
theorem secant_pointwise_bound {f first second : ℝ → ℝ} {a b M x : ℝ} (ab : a < b)
    (sm : C2OnInterval f first second a b) (curvature : ∀ t ∈ Icc a b, |second t| ≤ M)
    (hx : x ∈ Icc a b) : |secantResidual f a b x| ≤ M / 2 * trapezoidalKernel a b x := by
  let nodes : Fin 2 → ℝ := ![a, b]
  let p : Polynomial ℝ := Polynomial.C (secantSlope f a b) * Polynomial.X +
    Polynomial.C (f a - secantSlope f a b * a)
  have p_eval (t : ℝ) : p.eval t = secant f a b t := by
    rw [secant_affine f ab]
    simp [p]
  have degree : p.natDegree ≤ 1 := by
    apply (Polynomial.natDegree_add_le _ _).trans
    apply max_le
    · exact Polynomial.natDegree_mul_le.trans (by simp)
    · rw [Polynomial.natDegree_C]
      exact zero_le_one
  have distinct : Function.Injective nodes := by
    intro i j eq
    fin_cases i <;> fin_cases j <;> simp_all [nodes, ab.ne, ab.ne']
  have inside (i : Fin 2) : nodes i ∈ Icc a b := by
    fin_cases i
    · exact left_mem_Icc.mpr ab.le
    · exact right_mem_Icc.mpr ab.le
  have samples (i : Fin 2) : p.eval (nodes i) = f (nodes i) := by
    rw [p_eval]
    fin_cases i
    · exact secant_left f a b
    · exact secant_right f ab.ne
  have error := lagrange_error_bound (n := 1) distinct inside (jet_smooth sm) degree samples hx
    (fun t ht => curvature t ht)
  rw [p_eval, Fin.prod_univ_two] at error
  change |secantResidual f a b x| ≤ _ at error
  have v : |x - a| * |x - b| = trapezoidalKernel a b x := by
    rw [trapezoidalKernel, abs_of_nonneg (sub_nonneg.mpr hx.1), abs_of_nonpos (sub_nonpos.mpr hx.2)]
    ring
  simpa [nodes, v] using error

theorem oscillatory_integrable {f : ℝ → ℝ} {a b : ℝ} (ab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) (ω : ℝ) :
    IntervalIntegrable (fun x : ℝ => (f x : ℂ) * wave ω x) volume a b :=
  (((Complex.continuous_ofReal.continuousOn.comp hf (mapsTo_univ _ _)).mul
    (wave_continuous ω).continuousOn)).intervalIntegrable_of_Icc ab

private theorem error_integral {f : ℝ → ℝ} {a b : ℝ} (ab : a < b)
    (hf : ContinuousOn f (Icc a b)) (ω : ℝ) :
    oscillatoryIntegral f ω a b - filonPanel f ω a b = oscillatoryIntegral (secantResidual f a b) ω a b := by
  unfold filonPanel oscillatoryIntegral
  rw [← intervalIntegral.integral_sub (oscillatory_integrable ab.le hf ω)
    (oscillatory_integrable ab.le (secant_continuous f ab).continuousOn ω)]
  congr 1
  funext t
  rw [secantResidual, Complex.ofReal_sub, sub_mul]

private theorem weighted_norm_integral {g : ℝ → ℝ} {a b : ℝ} (ab : a ≤ b) (ω : ℝ) :
    ‖oscillatoryIntegral g ω a b‖ ≤ ∫ x in a..b, |g x| := by
  unfold oscillatoryIntegral
  simpa only [norm_mul, wave_norm, mul_one, Complex.norm_real, Real.norm_eq_abs] using
    (intervalIntegral.norm_integral_le_integral_norm (f := fun x => (g x : ℂ) * wave ω x) ab)

/-- Math Workspace anchor: h-8fe2f2476cb529ec
The integrated interpolation remainder gives the exact low-frequency panel constant. -/
theorem filon_panel_low_error {f first second : ℝ → ℝ} {a b M : ℝ} (ab : a < b)
    (sm : C2OnInterval f first second a b) (curvature : ∀ t ∈ Icc a b, |second t| ≤ M) (ω : ℝ) :
    ‖oscillatoryIntegral f ω a b - filonPanel f ω a b‖ ≤ M * (b - a) ^ 3 / 12 := by
  rw [error_integral ab sm.continuous_f]
  have continuous_residual : ContinuousOn (secantResidual f a b) (Icc a b) :=
    sm.continuous_f.sub (secant_continuous f ab).continuousOn
  have kernel_cont : Continuous (fun t : ℝ => M / 2 * trapezoidalKernel a b t) := by
    unfold trapezoidalKernel
    fun_prop
  calc
    _ ≤ ∫ t in a..b, |secantResidual f a b t| := weighted_norm_integral ab.le ω
    _ ≤ ∫ t in a..b, M / 2 * trapezoidalKernel a b t :=
      intervalIntegral.integral_mono_on ab.le (continuous_residual.abs.intervalIntegrable_of_Icc ab.le)
        (kernel_cont.intervalIntegrable _ _) (fun t ht => secant_pointwise_bound ab sm curvature ht)
    _ = _ := by rw [intervalIntegral.integral_const_mul, integral_trapezoidalKernel]; ring

private theorem first_derivative_within {f first second : ℝ → ℝ} {a b : ℝ}
    (ab : a < b) (sm : C2OnInterval f first second a b) {t : ℝ} (ht : t ∈ Icc a b) :
    HasDerivWithinAt first (second t) (Icc a b) t := by
  exact (sm.second_within ab ht).congr_of_mem
    (fun v hv => ((sm.first_within ab hv).derivWithin (uniqueDiffOn_Icc ab v hv)).symm) ht

/-- Math Workspace anchor: h-8fe2f2476cb529ec
Each one-sided endpoint derivative of the residual differs from zero by at most Mℓ/2. -/
theorem filon_endpoint_slope_bounds {f first second : ℝ → ℝ} {a b M : ℝ} (ab : a < b)
    (sm : C2OnInterval f first second a b) (curvature : ∀ t ∈ Icc a b, |second t| ≤ M) :
    |first a - secantSlope f a b| ≤ M * (b - a) / 2 ∧
      |first b - secantSlope f a b| ≤ M * (b - a) / 2 := by
  have width : 0 < b - a := sub_pos.mpr ab
  have integrate_first := integral_eq_sub_of_hasDerivAt_of_le ab.le sm.continuous_f sm.deriv_f
    (sm.continuous_first.intervalIntegrable_of_Icc ab.le)
  have lip (u v : ℝ) (hu : u ∈ Icc a b) (hv : v ∈ Icc a b) : |first u - first v| ≤ M * |u - v| := by
    simpa only [Real.norm_eq_abs] using (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun _ hx => first_derivative_within ab sm hx)
      (fun t ht => by simpa only [Real.norm_eq_abs] using curvature t ht) hv hu
  have integrated_distance (e : ℝ) (he : e = a ∨ e = b) :
      (∫ t in a..b, M * |e - t|) = M * (b - a) ^ 2 / 2 := by
    rcases he with left | right
    · rw [left]
      have flip : ∀ t ∈ uIcc a b, |a - t| = t - a := by
        intro t ht
        rw [uIcc_of_le ab.le] at ht
        rw [abs_of_nonpos (sub_nonpos.mpr ht.1), neg_sub]
      calc
        _ = ∫ t in a..b, M * (t - a) := intervalIntegral.integral_congr (fun t ht => by rw [flip t ht])
        _ = _ := by
          have sub_int : (∫ t in a..b, t - a) = (∫ t in a..b, t) - ∫ _ in a..b, a :=
            intervalIntegral.integral_sub (f := fun t : ℝ => t) (g := fun _ : ℝ => a)
              (continuous_id.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _)
          rw [intervalIntegral.integral_const_mul, sub_int, integral_id, intervalIntegral.integral_const, smul_eq_mul]
          ring
    · rw [right]
      have flip : ∀ t ∈ uIcc a b, |b - t| = b - t := by
        intro t ht
        rw [uIcc_of_le ab.le] at ht
        exact abs_of_nonneg (sub_nonneg.mpr ht.2)
      calc
        _ = ∫ t in a..b, M * (b - t) := intervalIntegral.integral_congr (fun t ht => by rw [flip t ht])
        _ = _ := by
          have sub_int : (∫ t in a..b, b - t) = (∫ _ in a..b, b) - ∫ t in a..b, t :=
            intervalIntegral.integral_sub (f := fun _ : ℝ => b) (g := fun t : ℝ => t)
              (continuous_const.intervalIntegrable _ _) (continuous_id.intervalIntegrable _ _)
          rw [intervalIntegral.integral_const_mul, sub_int, integral_id, intervalIntegral.integral_const, smul_eq_mul]
          ring
  have endpoint (e : ℝ) (he : e ∈ Icc a b) (ends : e = a ∨ e = b) :
      |first e - secantSlope f a b| ≤ M * (b - a) / 2 := by
    have mean :
        first e - secantSlope f a b = (∫ t in a..b, first e - first t) / (b - a) := by
      rw [secantSlope, intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _)
        (sm.continuous_first.intervalIntegrable_of_Icc ab.le), intervalIntegral.integral_const, smul_eq_mul,
        integrate_first]
      field_simp [width.ne']
    rw [mean, abs_div, abs_of_pos width]
    have estimate :
        |∫ t in a..b, first e - first t| ≤ M * (b - a) ^ 2 / 2 := by
      have normbound := intervalIntegral.norm_integral_le_integral_norm (μ := volume)
        (f := fun t : ℝ => first e - first t) ab.le
      have integrable : IntervalIntegrable (fun t => |first e - first t|) volume a b :=
        (continuousOn_const.sub sm.continuous_first).abs.intervalIntegrable_of_Icc ab.le
      have dominator : Continuous (fun t : ℝ => M * |e - t|) := by fun_prop
      rw [← integrated_distance e ends]
      exact (by simpa only [Real.norm_eq_abs] using normbound :
        |∫ t in a..b, first e - first t| ≤ ∫ t in a..b, |first e - first t|).trans
        (intervalIntegral.integral_mono_on ab.le integrable (dominator.intervalIntegrable _ _)
          (fun t ht => lip e t he ht))
    exact (div_le_div_of_nonneg_right estimate width.le).trans_eq (by field_simp [width.ne'])
  exact ⟨endpoint a (left_mem_Icc.mpr ab.le) (Or.inl rfl),
    endpoint b (right_mem_Icc.mpr ab.le) (Or.inr rfl)⟩

/-- One integration by parts with the exact complex exponential primitive. -/
theorem integrate_wave_by_parts {g dg : ℝ → ℂ} {a b ω : ℝ} (ab : a < b) (hω : ω ≠ 0)
    (hg : ContinuousOn g (Icc a b)) (hdg : ContinuousOn dg (Icc a b))
    (derivative : ∀ x ∈ Ioo a b, HasDerivAt g (dg x) x) :
    (∫ x in a..b, g x * wave ω x) =
      (g b * wave ω b - g a * wave ω a - ∫ x in a..b, dg x * wave ω x) / ((ω : ℂ) * I) := by
  let freq := (ω : ℂ) * I
  let primitive := fun x : ℝ => wave ω x / freq
  have freq_ne : freq ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hω) I_ne_zero
  have primitive_derivative (x : ℝ) : HasDerivAt primitive (wave ω x) x := by
    convert (wave_hasDerivAt ω x).div_const freq using 1
    change wave ω x = freq * wave ω x / freq
    rw [mul_comm freq, mul_div_cancel_right₀ _ freq_ne]
  have pcont : Continuous primitive :=
    (wave_continuous ω).div_const freq
  have parts := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (v := primitive) (v' := wave ω) (by simpa only [uIcc_of_le ab.le] using hg) pcont.continuousOn
    (by simpa only [min_eq_left ab.le, max_eq_right ab.le] using derivative)
    (fun x _ => primitive_derivative x)
    (hdg.intervalIntegrable_of_Icc ab.le) ((wave_continuous ω).intervalIntegrable a b)
  unfold primitive at parts
  simp_rw [← mul_div_assoc, intervalIntegral.integral_div] at parts
  calc
    _ = g b * wave ω b / freq - g a * wave ω a / freq - (∫ x in a..b, dg x * wave ω x) / freq := parts
    _ = _ := by dsimp [freq]; ring

/-- Math Workspace anchor: h-8fe2f2476cb529ec
The exact second integration by parts keeps both endpoint slope terms. -/
theorem filon_panel_error_expansion {f first second : ℝ → ℝ} {a b ω : ℝ}
    (ab : a < b) (hω : ω ≠ 0) (sm : C2OnInterval f first second a b) :
    oscillatoryIntegral f ω a b - filonPanel f ω a b =
      -((first b - secantSlope f a b : ℝ) * wave ω b -
        (first a - secantSlope f a b : ℝ) * wave ω a) / (((ω : ℂ) * I) ^ 2) +
      oscillatoryIntegral second ω a b / (((ω : ℂ) * I) ^ 2) := by
  let e := fun t : ℝ => (secantResidual f a b t : ℂ)
  let e' := fun t : ℝ => ((first t - secantSlope f a b : ℝ) : ℂ)
  let e'' := fun t : ℝ => (second t : ℂ)
  have ce : ContinuousOn e (Icc a b) :=
    Complex.continuous_ofReal.continuousOn.comp
      (sm.continuous_f.sub (secant_continuous f ab).continuousOn) (mapsTo_univ _ _)
  have ce' : ContinuousOn e' (Icc a b) :=
    Complex.continuous_ofReal.continuousOn.comp (sm.continuous_first.sub continuousOn_const) (mapsTo_univ _ _)
  have ce'' : ContinuousOn e'' (Icc a b) :=
    Complex.continuous_ofReal.continuousOn.comp sm.continuous_second (mapsTo_univ _ _)
  have de (t : ℝ) (ht : t ∈ Ioo a b) : HasDerivAt e (e' t) t :=
    ((sm.deriv_f t ht).sub (secant_deriv f ab t)).ofReal_comp
  have de' (t : ℝ) (ht : t ∈ Ioo a b) : HasDerivAt e' (e'' t) t :=
    ((sm.deriv_first t ht).sub_const (secantSlope f a b)).ofReal_comp
  have zero_a : e a = 0 := by simp [e, secantResidual, secant_left]
  have zero_b : e b = 0 := by simp [e, secantResidual, secant_right f ab.ne]
  rw [error_integral ab sm.continuous_f, oscillatoryIntegral]
  change (∫ t in a..b, e t * wave ω t) = _
  rw [integrate_wave_by_parts ab hω ce ce' de, zero_a, zero_b, zero_mul, zero_mul, sub_self,
    integrate_wave_by_parts ab hω ce' ce'' de']
  unfold e' e'' oscillatoryIntegral
  ring

/-- Math Workspace anchor: h-8fe2f2476cb529ec
The two endpoint slope terms and the integral contribute exactly the source's high-frequency bound. -/
theorem filon_panel_high_error {f first second : ℝ → ℝ} {a b M ω : ℝ} (ab : a < b) (hω : ω ≠ 0)
    (sm : C2OnInterval f first second a b) (curvature : ∀ t ∈ Icc a b, |second t| ≤ M) :
    ‖oscillatoryIntegral f ω a b - filonPanel f ω a b‖ ≤ 2 * M * (b - a) / |ω| ^ 2 := by
  obtain ⟨left, right⟩ := filon_endpoint_slope_bounds ab sm curvature
  have curv_norm : ‖oscillatoryIntegral second ω a b‖ ≤ M * (b - a) := by
    refine (weighted_norm_integral ab.le ω).trans ?_
    have constant := intervalIntegral.integral_mono_on (μ := volume) ab.le
      (sm.continuous_second.abs.intervalIntegrable_of_Icc ab.le) (continuous_const.intervalIntegrable a b)
      curvature
    simpa only [intervalIntegral.integral_const, smul_eq_mul, mul_comm] using constant
  have boundary :
      ‖((first b - secantSlope f a b : ℝ) : ℂ) * wave ω b -
        ((first a - secantSlope f a b : ℝ) : ℂ) * wave ω a‖ ≤ M * (b - a) := by
    refine (norm_sub_le _ _).trans ?_
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, wave_norm, mul_one]
    linarith
  have freq_norm : ‖((ω : ℂ) * I) ^ 2‖ = |ω| ^ 2 := by
    simp only [norm_pow, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, mul_one]
  rw [filon_panel_error_expansion ab hω sm]
  refine (norm_add_le _ _).trans ?_
  simp only [norm_div, norm_neg, freq_norm]
  have pos : 0 ≤ |ω| ^ 2 := sq_nonneg _
  calc
    _ ≤ M * (b - a) / |ω| ^ 2 + M * (b - a) / |ω| ^ 2 :=
      add_le_add (div_le_div_of_nonneg_right boundary pos) (div_le_div_of_nonneg_right curv_norm pos)
    _ = _ := by ring

end
end MathLibrary.NumericalAnalysis.Quadrature.Filon
