import MathLibrary.NumericalAnalysis.Quadrature.Stationary.Quartic.PowerGamma
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # The quartic stationary point and its fractional-power scale -/

open Complex Filter MeasureTheory Set intervalIntegral
open MathLibrary.NumericalAnalysis.Quadrature.Filon
open scoped Topology Interval

namespace MathLibrary.NumericalAnalysis.Quadrature.Stationary

noncomputable section

private theorem power_weight_tail {p : ℝ} (hp : p < 0) {b : ℂ}
    (hb : 0 ≤ b.re) (normb : 1 ≤ ‖b‖) {R T : ℝ} (hR : 0 < R) (hT : R ≤ T) :
    ‖∫ x in R..T, dampedPower p b x‖ ≤ 2 * R ^ p := by
  let weight := fun x : ℝ => x ^ p
  let dweight := fun x : ℝ => p * x ^ (p - 1)
  let P := fun x => Complex.ofReal (weight x)
  let dP := fun x => Complex.ofReal (dweight x)
  let E := fun x : ℝ => Complex.exp (-b * (x : ℂ))
  let dE := fun x : ℝ => -b * E x
  have away (x : ℝ) (hx : x ∈ Icc R T) : x ≠ 0 := (hR.trans_le hx.1).ne'
  have cW : ContinuousOn weight (Icc R T) := continuousOn_id.rpow_const (fun x hx => Or.inl (away x hx))
  have dW : ContinuousOn dweight (Icc R T) :=
    continuousOn_const.mul (continuousOn_id.rpow_const (fun x hx => Or.inl (away x hx)))
  have cE : Continuous E := by unfold E; fun_prop
  have cdE : Continuous dE := continuous_const.mul cE
  have cP : ContinuousOn P (Icc R T) := Complex.continuous_ofReal.comp_continuousOn cW
  have cdP : ContinuousOn dP (Icc R T) := Complex.continuous_ofReal.comp_continuousOn dW
  have wt (x : ℝ) (hx : x ∈ Ioo R T) : HasDerivAt weight (dweight x) x :=
    Real.hasDerivAt_rpow_const (Or.inl (hR.trans hx.1).ne')
  have expd (x : ℝ) : HasDerivAt E (dE x) x := by
    have h : HasDerivAt (fun z : ℂ => Complex.exp (-b * z)) (-b * E x) (x : ℂ) :=
      by simpa [E, mul_comm] using ((hasDerivAt_id (x : ℂ)).const_mul (-b)).cexp
    exact h.comp_ofReal
  have parts := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (by simpa only [uIcc_of_le hT] using cP) cE.continuousOn
    (fun x hx => (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x
      (wt x (by simpa only [min_eq_left hT, max_eq_right hT] using hx))))
    (fun x _ => expd x) (cdP.intervalIntegrable_of_Icc hT) (cdE.intervalIntegrable R T)
  change (∫ x in R..T, P x * dE x) =
    P T * E T - P R * E R - ∫ x in R..T, dP x * E x at parts
  have pull : (∫ x in R..T, P x * dE x) = -b * ∫ x in R..T, dampedPower p b x := by
    refine Eq.trans ?_ (intervalIntegral.integral_const_mul (-b) _)
    exact integral_congr (fun x _ => by unfold P weight dE E dampedPower; ring)
  have normE (x : ℝ) (hx : 0 ≤ x) : ‖E x‖ ≤ 1 := by
    dsimp only [E]
    rw [Complex.norm_exp, mul_comm (-b), re_ofReal_mul, neg_re, ← Real.exp_zero]
    exact Real.exp_le_exp.mpr (mul_nonpos_of_nonneg_of_nonpos hx (neg_nonpos.mpr hb))
  have endpts (x : ℝ) (hx : 0 ≤ x) : ‖P x * E x‖ ≤ weight x := by
    dsimp only [P]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hx _)]
    exact mul_le_of_le_one_right (Real.rpow_nonneg hx _) (normE x hx)
  have dcorr :
      ‖∫ x in R..T, dP x * E x‖ ≤ ∫ x in R..T, -dweight x := by
    apply intervalIntegral.norm_integral_le_of_norm_le hT _ (dW.neg.intervalIntegrable_of_Icc hT)
    exact ae_of_all _ (fun x hx => by
      have xpos : 0 < x := hR.trans hx.1
      have nonpos : dweight x ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hp.le (Real.rpow_nonneg xpos.le _)
      simp only [norm_mul, dP, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos nonpos]
      exact mul_le_of_le_one_right (neg_nonneg.mpr nonpos) (normE x xpos.le))
  have dcorr_value : (∫ x in R..T, -dweight x) = weight R - weight T := by
    rw [intervalIntegral.integral_neg, integral_eq_sub_of_hasDerivAt_of_le hT cW wt
      (dW.intervalIntegrable_of_Icc hT), neg_sub]
  rw [dcorr_value] at dcorr
  have part_bound : ‖-b * ∫ x in R..T, dampedPower p b x‖ ≤ 2 * R ^ p := by
    rw [← pull, parts]
    refine (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
      (add_le_add (endpts T (hR.le.trans hT)) (endpts R hR.le))) dcorr) |>.trans_eq ?_
    change T ^ p + R ^ p + (R ^ p - T ^ p) = 2 * R ^ p
    ring
  rw [norm_mul, norm_neg] at part_bound
  exact (le_mul_of_one_le_left (norm_nonneg _) normb).trans part_bound

private def quarticParameter (η : ℝ) : ℂ := (η : ℂ) - I

/-- The actual finite damped integral with an integrable origin singularity. -/
def quarterCutoff (η R : ℝ) : ℂ :=
  ∫ x in (0 : ℝ)..R, dampedPower (-3 / 4) (quarticParameter η) x

private theorem parameter_re (η : ℝ) : (quarticParameter η).re = η := by
  simp [quarticParameter]

private theorem parameter_norm (η : ℝ) : 1 ≤ ‖quarticParameter η‖ := by
  simpa [quarticParameter] using Complex.abs_im_le_norm (quarticParameter η)

private theorem quarter_cutoff_boundary {R : ℝ} (hR : 0 < R) :
    Tendsto (fun η => quarterCutoff η R) (𝓝[>] (0 : ℝ)) (𝓝 (quarterCutoff 0 R)) := by
  let μ := volume.restrict (Ioc (0 : ℝ) R)
  have pcont : Continuous quarticParameter := Complex.continuous_ofReal.sub continuous_const
  have integrable : Integrable (fun x : ℝ => x ^ (-3 / 4 : ℝ)) μ :=
    (intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := R) (by norm_num : -1 < (-3 / 4 : ℝ))).1
  simp only [quarterCutoff, intervalIntegral.integral_of_le hR.le]
  refine tendsto_integral_filter_of_dominated_convergence (μ := μ) (fun x => x ^ (-3 / 4 : ℝ))
    (Eventually.of_forall (fun η => (dampedPower_measurable _ _).aestronglyMeasurable)) ?_ integrable ?_
  · filter_upwards [self_mem_nhdsWithin] with η hη
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc : MeasurableSet (Ioc (0 : ℝ) R))] with x hx
    rw [dampedPower_norm _ hx.1.le, parameter_re]
    exact mul_le_of_le_one_right (Real.rpow_nonneg hx.1.le _)
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (le_of_lt hη)) hx.1.le))
  · exact ae_of_all _ (fun x => by
      have h : Continuous fun η => dampedPower (-3 / 4) (quarticParameter η) x :=
        continuous_const.mul (Complex.continuous_exp.comp (pcont.neg.mul continuous_const))
      exact h.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)

private theorem quarter_damped_cutoff_bound {η R : ℝ} (hη : 0 < η) (hR : 0 < R) :
    ‖(∫ x in Ioi (0 : ℝ), dampedPower (-3 / 4) (quarticParameter η) x) - quarterCutoff η R‖ ≤
      2 * R ^ (-3 / 4 : ℝ) := by
  let f := dampedPower (-3 / 4) (quarticParameter η)
  have positive : 0 < (quarticParameter η).re := by rwa [parameter_re]
  have full := dampedPower_integrable (p := -3 / 4) (by norm_num) positive
  have full_limit := intervalIntegral_tendsto_integral_Ioi 0 full tendsto_id
  have hRT (T : ℝ) (ht : R ≤ T) : (∫ x in (0 : ℝ)..T, f x) - quarterCutoff η R =
      ∫ x in R..T, f x := by
    have iR := (intervalIntegrable_iff_integrableOn_Ioc_of_le hR.le).2 (full.mono_set Ioc_subset_Ioi_self)
    have iRT := (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).2
      (full.mono_set (fun _ hx => hR.trans hx.1))
    unfold quarterCutoff
    rw [← intervalIntegral.integral_add_adjacent_intervals iR iRT]
    abel
  exact le_of_tendsto (full_limit.sub_const (quarterCutoff η R)).norm
    ((eventually_ge_atTop R).mono (fun T ht => by
      change ‖(∫ x in (0 : ℝ)..T, f x) - quarterCutoff η R‖ ≤ _
      rw [hRT T ht]
      exact power_weight_tail (by norm_num) positive.le (parameter_norm η) hR ht))

/-- The undamped ordinary improper integral in the scaled coordinate. -/
def quarterMain : ℂ :=
  (Real.Gamma (1 / 4) : ℂ) * Complex.exp (Complex.ofReal (Real.pi / 8) * I)

private theorem quarter_regularized_limit :
    Tendsto (fun η => ∫ x in Ioi (0 : ℝ), dampedPower (-3 / 4) (quarticParameter η) x)
      (𝓝[>] (0 : ℝ)) (𝓝 quarterMain) := by
  let formula := fun η => quarticParameter η ^ (Complex.ofReal (-1 / 4)) *
    Complex.Gamma (Complex.ofReal (1 / 4))
  have pcont : Continuous quarticParameter := Complex.continuous_ofReal.sub continuous_const
  have slit : quarticParameter 0 ∈ Complex.slitPlane := by
    right
    simp [quarticParameter]
  have cform : ContinuousAt formula 0 :=
    ((continuousAt_cpow_const slit).comp pcont.continuousAt).mul continuousAt_const
  have phi : (quarticParameter 0) ^ Complex.ofReal (-1 / 4) =
      Complex.exp (Complex.ofReal (Real.pi / 8) * I) := by
    have eq := imaginary_axis_cpow (κ := -1) (r := 1) (Or.inl rfl) zero_lt_one (-1 / 4)
    norm_num [quarticParameter] at eq ⊢
    rw [wave_eq_exp] at eq
    convert eq using 2
    push_cast
    ring
  have zero : formula 0 = quarterMain := by
    simp only [formula, phi, quarterMain, Complex.Gamma_ofReal, mul_comm]
  have same : (fun η => ∫ x in Ioi (0 : ℝ), dampedPower (-3 / 4) (quarticParameter η) x) =ᶠ[𝓝[>] (0 : ℝ)]
      formula := by
    filter_upwards [self_mem_nhdsWithin] with η hη
    have val := dampedPower_gamma (p := -3 / 4) (b := quarticParameter η)
      (by norm_num) (by rwa [parameter_re])
    rw [show (-3 / 4 : ℝ) + 1 = 1 / 4 by norm_num,
      show -(1 / 4 : ℝ) = -1 / 4 by ring] at val
    exact val
  rw [← zero]
  exact (cform.tendsto.mono_left nhdsWithin_le_nhds).congr' same.symm

/-- Math Workspace anchor: h-294588880432c9a0
The ordinary cutoff converges with the uniform fractional-power Gamma tail bound. -/
theorem quarter_gamma_cutoff {R : ℝ} (hR : 0 < R) :
    ‖quarterCutoff 0 R - quarterMain‖ ≤ 2 * R ^ (-3 / 4 : ℝ) := by
  rw [norm_sub_rev]
  have actual := (quarter_regularized_limit.sub (quarter_cutoff_boundary hR)).norm
  apply le_of_tendsto actual
  filter_upwards [self_mem_nhdsWithin] with η hη
  exact quarter_damped_cutoff_bound hη hR

/-- Math Workspace anchor: h-294588880432c9a0
The undamped fractional-power integral has its ordinary, one-sided improper Gamma value. -/
theorem quarter_gamma_improper : Tendsto (quarterCutoff 0) atTop (𝓝 quarterMain) := by
  have zero : Tendsto (fun R => quarterCutoff 0 R - quarterMain) atTop (𝓝 0) :=
    squeeze_zero_norm' ((eventually_gt_atTop 0).mono (fun _ hR => quarter_gamma_cutoff hR))
      (by simpa only [neg_div, mul_zero] using (tendsto_rpow_neg_atTop (by norm_num : 0 < (3 / 4 : ℝ))).const_mul (2 : ℝ))
  simpa only [sub_add_cancel, zero_add] using zero.add_const quarterMain

/-- Math Workspace anchor: h-b470e5fe4720f400
The source's quartic phase and its first two derivatives at the stationary point. -/
theorem quartic_phase_degenerate :
    HasDerivAt (fun x : ℝ => x ^ 4) 0 0 ∧
      (∀ x : ℝ, HasDerivAt (fun y : ℝ => y ^ 4) (4 * x ^ 3) x) ∧
      HasDerivAt (fun x : ℝ => 4 * x ^ 3) 0 0 := by
  refine ⟨?_, ?_, ?_⟩
  · simpa using (hasDerivAt_id (0 : ℝ)).pow 4
  · intro x
    simpa [mul_comm] using (hasDerivAt_id x).pow 4
  · simpa using ((hasDerivAt_id (0 : ℝ)).pow 3).const_mul (4 : ℝ)

private theorem rpow_quartic_jacobian {ω x : ℝ} (hω : 0 < ω) (hx : 0 < x) :
    (4 * ω * x ^ 3) * (ω * x ^ 4) ^ (-3 / 4 : ℝ) = 4 * ω ^ (1 / 4 : ℝ) := by
  have ht : (x ^ 4) ^ (-3 / 4 : ℝ) = (x ^ 3)⁻¹ := by
    rw [← Real.rpow_natCast x 4, ← Real.rpow_mul hx.le]
    rw [show (↑(4 : ℕ) : ℝ) * (-3 / 4) = -(3 : ℝ) by norm_num, Real.rpow_neg hx.le]
    congr 1
    exact Real.rpow_natCast x 3
  rw [Real.mul_rpow hω.le (pow_nonneg hx.le _), ht]
  calc
    _ = 4 * (ω * ω ^ (-3 / 4 : ℝ)) := by
      field_simp [pow_ne_zero 3 hx.ne']
    _ = _ := by
      nth_rw 1 [← Real.rpow_one ω]
      rw [← Real.rpow_add hω]
      norm_num

/-- Math Workspace anchor: h-b470e5fe4720f400
The actual even quartic integral under the singular scaling v = ω x⁴. -/
theorem quartic_rescale {ω : ℝ} (hω : 0 < ω) :
    (∫ x in (-1 : ℝ)..1, wave ω (x ^ 4)) =
      Complex.ofReal (ω ^ (-1 / 4 : ℝ) / 2) * quarterCutoff 0 ω := by
  let g := fun x : ℝ => wave ω (x ^ 4)
  let v := fun x : ℝ => ω * x ^ 4
  let dv := fun x : ℝ => 4 * ω * x ^ 3
  have gc : Continuous g := (wave_continuous ω).comp (continuous_id.pow 4)
  have even : Function.Even g := by
    intro x
    change wave ω ((-x) ^ 4) = _
    rw [show (-x) ^ 4 = x ^ 4 by ring]
  have split : (∫ x in (-1 : ℝ)..1, g x) = 2 * ∫ x in (0 : ℝ)..1, g x := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (gc.intervalIntegrable (-1) 0)
      (gc.intervalIntegrable 0 1)]
    have symmetric : (∫ x in (0 : ℝ)..1, g x) = ∫ x in (-1 : ℝ)..0, g x := by
      calc
        _ = ∫ x in (0 : ℝ)..1, g (-x) := integral_congr (fun x _ => (even x).symm)
        _ = _ := by
          simpa only [neg_zero] using (intervalIntegral.integral_comp_neg (f := g) (a := (0 : ℝ)) (b := 1))
    rw [← symmetric, two_mul]
  have vc : Continuous v := continuous_const.mul (continuous_id.pow 4)
  have changevar := intervalIntegral.integral_deriv_smul_comp_of_deriv_nonneg
    (a := (0 : ℝ)) (b := 1) (f := v) (f' := dv) (g := dampedPower (-3 / 4) (quarticParameter 0))
    vc.continuousOn (fun x _ => by
      simpa [v, dv, mul_comm, mul_left_comm] using ((hasDerivAt_id x).pow 4).const_mul ω) (fun x hx => by
      have xp : 0 < x := by simpa using hx.1
      exact mul_nonneg (by positivity) (pow_nonneg xp.le _))
  have right : (∫ x in (0 : ℝ)..1, dv x • dampedPower (-3 / 4) (quarticParameter 0) (v x)) =
      quarterCutoff 0 ω := by
    simpa [v, quarterCutoff] using changevar
  have wconst : Complex.ofReal (4 * ω ^ (1 / 4 : ℝ)) * (∫ x in (0 : ℝ)..1, g x) = quarterCutoff 0 ω := by
    rw [← right]
    refine (intervalIntegral.integral_const_mul _ g).symm.trans ?_
    rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro x hx
    have x0 : 0 < x := hx.1
    have ex : Complex.exp (-quarticParameter 0 * (v x : ℂ)) = g x := by
      simp only [quarticParameter, Complex.ofReal_zero, zero_sub, neg_neg, g, wave_eq_exp, v, Complex.ofReal_mul, Complex.ofReal_pow]
      congr 1
      ring
    simp only [dampedPower, ex, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul]
    rw [show dv x * (v x) ^ (-3 / 4 : ℝ) = 4 * ω ^ (1 / 4 : ℝ) from rpow_quartic_jacobian hω x0]
  change (∫ x in (-1 : ℝ)..1, g x) = _
  rw [split, ← wconst, ← mul_assoc, ← Complex.ofReal_mul]
  congr 2
  have coefficient : (2 : ℝ) = ω ^ (-1 / 4 : ℝ) / 2 * (4 * ω ^ (1 / 4 : ℝ)) := by
    rw [show (-1 / 4 : ℝ) = -(1 / 4) by ring, Real.rpow_neg hω.le]
    field_simp [(Real.rpow_pos_of_pos hω (1 / 4 : ℝ)).ne']
    norm_num
  exact_mod_cast coefficient

/-- Math Workspace anchor: h-294588880432c9a0
Exercise 16.5 with the exact Γ(1/4) coefficient and an explicit reciprocal-frequency error. -/
theorem quartic_stationary_exercise {ω : ℝ} (hω : 0 < ω) :
    ‖(∫ x in (-1 : ℝ)..1, wave ω (x ^ 4)) -
      (Real.Gamma (1 / 4) : ℂ) * Complex.exp (Complex.ofReal (Real.pi / 8) * I) *
        Complex.ofReal (ω ^ (-1 / 4 : ℝ) / 2)‖ ≤ 1 / ω := by
  rw [quartic_rescale hω, ← quarterMain,
    mul_comm quarterMain, ← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left (quarter_gamma_cutoff hω) (by positivity)).trans_eq ?_
  calc
    _ = ω ^ (-1 / 4 : ℝ) * ω ^ (-3 / 4 : ℝ) := by ring
    _ = _ := by rw [← Real.rpow_add hω]; norm_num [Real.rpow_neg_one, one_div]

/-- Math Workspace anchor: h-294588880432c9a0
Multiplication by the fourth-root frequency gives a nonzero limit of the actual integral. -/
theorem quartic_scaled_limit :
    Tendsto (fun ω : ℝ => Complex.ofReal (ω ^ (1 / 4 : ℝ)) * (∫ x in (-1 : ℝ)..1, wave ω (x ^ 4)))
      atTop (𝓝 (quarterMain / 2)) ∧ quarterMain / 2 ≠ 0 := by
  constructor
  · refine (quarter_gamma_improper.div_const (2 : ℂ)).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with ω hω
    rw [quartic_rescale hω, ← mul_assoc, ← Complex.ofReal_mul]
    have coefficient : ω ^ (1 / 4 : ℝ) * (ω ^ (-1 / 4 : ℝ) / 2) = 1 / 2 := by
      rw [show (-1 / 4 : ℝ) = -(1 / 4) by ring, Real.rpow_neg hω.le]
      field_simp [(Real.rpow_pos_of_pos hω (1 / 4 : ℝ)).ne']
    rw [coefficient, Complex.ofReal_div, Complex.ofReal_one]
    norm_num [div_eq_mul_inv, mul_comm]
  · exact div_ne_zero
      (mul_ne_zero (Complex.ofReal_ne_zero.mpr ((Real.Gamma_pos_of_pos (by norm_num)).ne'))
        (Complex.exp_ne_zero _)) (by norm_num)

end
end MathLibrary.NumericalAnalysis.Quadrature.Stationary
