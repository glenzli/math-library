import MathLibrary.NumericalAnalysis.Quadrature.TanhSinh.Boundary.PoleOrder
import MathLibrary.NumericalAnalysis.Quadrature.Periodic.AnalyticStrip.Estimate
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-! # Single-valued analytic continuation on the tanh–sinh strip -/

open Complex Filter MeasureTheory Set intervalIntegral
open MathLibrary.NumericalAnalysis.Quadrature.Periodic (analyticStrip)
open scoped Topology Interval

namespace MathLibrary.NumericalAnalysis.Quadrature.TanhSinh

noncomputable section

private def denomSlope (z : ℂ) : ℂ :=
  (halfWidth : ℂ) * Complex.cosh z * Complex.sinh (complexHeight z)

private theorem denom_derivative (z : ℂ) : HasDerivAt complexDenominator (denomSlope z) z := by
  convert (Complex.hasDerivAt_cosh (complexHeight z)).comp z (complexHeight_hasDerivAt z) using 1
  unfold denomSlope
  ring

private theorem sinh_components (z : ℂ) :
    (Complex.sinh z).re = Real.sinh z.re * Real.cos z.im ∧
      (Complex.sinh z).im = Real.cosh z.re * Real.sin z.im := by
  have split : Complex.sinh z = (Real.sinh z.re : ℂ) * (Real.cos z.im : ℂ) +
      (Real.cosh z.re : ℂ) * ((Real.sin z.im : ℂ) * I) := by
    conv_lhs => rw [← Complex.re_add_im z, Complex.sinh_add, Complex.cosh_mul_I, Complex.sinh_mul_I]
    rw [← Complex.ofReal_sinh, ← Complex.ofReal_cos, ← Complex.ofReal_cosh, ← Complex.ofReal_sin]
  rw [split]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero,
    mul_one, zero_add, add_zero, and_self]

/-- The real and imaginary parts of the inner tanh–sinh coordinate. -/
theorem complexHeight_components (z : ℂ) :
    (complexHeight z).re = halfWidth * Real.sinh z.re * Real.cos z.im ∧
      (complexHeight z).im = halfWidth * Real.cosh z.re * Real.sin z.im := by
  simp only [complexHeight, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, add_zero, (sinh_components z).1, (sinh_components z).2]
  constructor <;> ring

/-- A lower bound for the complex denominator in terms of the real part of its argument. -/
theorem norm_cosh_lower (z : ℂ) :
    (Real.exp |z.re| - Real.exp (-|z.re|)) / 2 ≤ ‖Complex.cosh z‖ := by
  have right (w : ℂ) (hw : 0 ≤ w.re) :
      (Real.exp w.re - Real.exp (-w.re)) / 2 ≤ ‖Complex.cosh w‖ := by
    have h := norm_sub_le (Complex.exp w + Complex.exp (-w)) (Complex.exp (-w))
    rw [add_sub_cancel_right, Complex.norm_exp, Complex.norm_exp, Complex.neg_re] at h
    rw [Complex.cosh, norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num]
    linarith
  rcases le_total 0 z.re with hr | hr
  · simpa only [abs_of_nonneg hr] using right z hr
  · simpa only [Complex.neg_re, Complex.cosh_neg, abs_of_nonpos hr] using right (-z) (by simpa using neg_nonneg.mpr hr)

/-- Math Workspace anchor: h-506b9613c5ffae92
There is no zero of the complex denominator on the open strip from the source. -/
theorem complexDenominator_ne_zero {z : ℂ} (hz : z ∈ analyticStrip halfWidth) :
    complexDenominator z ≠ 0 := by
  have cos_pos := Real.cos_pos_of_mem_Ioo (abs_lt.mp hz)
  have coords := complexHeight_components z
  by_cases yzero : (complexHeight z).re = 0
  · have sz : Real.sinh z.re = 0 := by
      rw [coords.1] at yzero
      exact ((mul_eq_zero.mp yzero).resolve_right cos_pos.ne' |> mul_eq_zero.mp).resolve_left halfWidth_pos.ne'
    have realzero := Real.sinh_eq_zero.mp sz
    have sin_small : |Real.sin z.im| < 1 := by
      have h := Real.abs_sin_le_one z.im
      by_contra! other
      have same : |Real.sin z.im| = 1 := le_antisymm h other
      have square : |Real.sin z.im| ^ 2 = (1 : ℝ) ^ 2 := congrArg (fun a : ℝ => a ^ 2) same
      rw [sq_abs] at square
      nlinarith [Real.sin_sq_add_cos_sq z.im, sq_pos_of_pos cos_pos]
    have height_small : |(complexHeight z).im| < halfWidth := by
      rw [coords.2, realzero, Real.cosh_zero, mul_one, abs_mul, abs_of_pos halfWidth_pos]
      simpa only [mul_one] using mul_lt_mul_of_pos_left sin_small halfWidth_pos
    have pure : complexHeight z = ((complexHeight z).im : ℂ) * I := by
      simpa only [yzero, Complex.ofReal_zero, zero_add] using (Complex.re_add_im (complexHeight z)).symm
    rw [complexDenominator, pure, Complex.cosh_mul_I, ← Complex.ofReal_cos]
    exact Complex.ofReal_ne_zero.mpr (Real.cos_pos_of_mem_Ioo (abs_lt.mp height_small)).ne'
  · have s_pos : 0 < |(complexHeight z).re| := abs_pos.mpr yzero
    have lhs : 0 < (Real.exp |(complexHeight z).re| - Real.exp (-|(complexHeight z).re|)) / 2 :=
      div_pos (sub_pos.mpr (Real.exp_lt_exp.mpr (by linarith))) (by norm_num)
    exact norm_pos_iff.mp (lhs.trans_le (norm_cosh_lower _))

private theorem strip_isOpen (a : ℝ) : IsOpen (analyticStrip a) :=
  isOpen_lt Complex.continuous_im.abs continuous_const

private theorem strip_isConvex (a : ℝ) : Convex ℝ (analyticStrip a) := by
  have eq : analyticStrip a = Complex.imLm ⁻¹' Ioo (-a) a := by
    ext z
    change |z.im| < a ↔ -a < z.im ∧ z.im < a
    exact abs_lt
  rw [eq]
  exact (convex_Ioo (𝕜 := ℝ) _ _).linear_preimage _

private theorem segment_im_inStrip {a l r t : ℝ} (hl : |l| < a) (hr : |r| < a)
    (ht : t ∈ uIcc l r) : |t| < a := by
  rcases le_total l r with o | o
  · rw [uIcc_of_le o] at ht
    exact abs_lt.mpr ⟨(abs_lt.mp hl).1.trans_le ht.1, ht.2.trans_lt (abs_lt.mp hr).2⟩
  · rw [uIcc_of_ge o] at ht
    exact abs_lt.mpr ⟨(abs_lt.mp hr).1.trans_le ht.1, ht.2.trans_lt (abs_lt.mp hl).2⟩

private theorem wedge_detour {F : ℂ → ℂ} {a : ℝ} (ha : 0 < a)
    (hF : DifferentiableOn ℂ F (analyticStrip a)) {z w : ℂ}
    (hz : z ∈ analyticStrip a) (hw : w ∈ analyticStrip a) :
    wedgeIntegral 0 w F = wedgeIntegral 0 z F + wedgeIntegral z w F := by
  have horiz (l r v : ℝ) (hv : |v| < a) :
      IntervalIntegrable (fun t : ℝ => F ((t : ℂ) + (v : ℂ) * I)) volume l r := by
    apply ContinuousOn.intervalIntegrable
    apply hF.continuousOn.comp (by fun_prop)
    intro t _
    simpa [analyticStrip] using hv
  have vert (x l r : ℝ) (hl : |l| < a) (hr : |r| < a) :
      IntervalIntegrable (fun t : ℝ => F ((x : ℂ) + (t : ℂ) * I)) volume l r := by
    apply ContinuousOn.intervalIntegrable
    apply hF.continuousOn.comp (by fun_prop)
    intro t ht
    simpa [analyticStrip] using segment_im_inStrip hl hr ht
  have rectangle : Rectangle (z.re : ℂ) ((w.re : ℂ) + (z.im : ℂ) * I) ⊆ analyticStrip a := by
    intro u hu
    rw [Rectangle, mem_reProdIm] at hu
    have hui : u.im ∈ uIcc (0 : ℝ) z.im := by simpa using hu.2
    exact segment_im_inStrip (by simpa using ha) hz hui
  have cauchy := Complex.integral_boundary_rect_eq_zero_of_differentiableOn F _ _ (hF.mono rectangle)
  simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, Complex.add_im, Complex.mul_I_re,
    Complex.mul_I_im, neg_zero, add_zero, zero_add, Complex.ofReal_zero, zero_mul, smul_eq_mul] at cauchy
  have H := intervalIntegral.integral_add_adjacent_intervals
    (horiz 0 z.re 0 (by simpa using ha)) (horiz z.re w.re 0 (by simpa using ha))
  have V := intervalIntegral.integral_add_adjacent_intervals
    (vert w.re 0 z.im (by simpa using ha) hz) (vert w.re z.im w.im hz hw)
  simp only [Complex.ofReal_zero, zero_mul, add_zero] at H
  simp only [wedgeIntegral, Complex.zero_re, Complex.zero_im, Complex.ofReal_zero, zero_mul, add_zero, smul_eq_mul]
  rw [← H, ← V]
  linear_combination cauchy

private theorem wedge_derivative {F : ℂ → ℂ} {a : ℝ} (ha : 0 < a)
    (hF : DifferentiableOn ℂ F (analyticStrip a)) {z : ℂ} (hz : z ∈ analyticStrip a) :
    HasDerivAt (fun w => wedgeIntegral 0 w F) (F z) z := by
  obtain ⟨r, rp, ball_inside⟩ := Metric.isOpen_iff.mp (strip_isOpen a) z hz
  have local_derivative := ((hF.mono ball_inside).isConservativeOn).hasDerivAt_wedgeIntegral
    ((hF.mono ball_inside).continuousOn) (Metric.mem_ball_self rp)
  apply (local_derivative.const_add (wedgeIntegral 0 z F)).congr_of_eventuallyEq
  filter_upwards [(strip_isOpen a).mem_nhds hz] with w hw
  exact wedge_detour ha hF hz hw

private def logarithmicDerivative (z : ℂ) : ℂ := denomSlope z / complexDenominator z

/-- The logarithm selected to take value zero at the center. -/
def stripLog (z : ℂ) : ℂ := wedgeIntegral 0 z logarithmicDerivative

private theorem log_derivative {z : ℂ} (hz : z ∈ analyticStrip halfWidth) :
    HasDerivAt stripLog (logarithmicDerivative z) z := by
  have hF : DifferentiableOn ℂ logarithmicDerivative (analyticStrip halfWidth) :=
    (show DifferentiableOn ℂ denomSlope _ by unfold denomSlope complexHeight; fun_prop).div
      (fun _ _ => (denom_derivative _).differentiableAt.differentiableWithinAt)
      (fun _ h => complexDenominator_ne_zero h)
  exact wedge_derivative halfWidth_pos hF hz

private theorem stripLog_zero : stripLog 0 = 0 := by simp [stripLog, wedgeIntegral]

/-- Math Workspace anchor: h-506b9613c5ffae92
The holomorphic logarithm exponentiates to the actual denominator throughout the open strip. -/
theorem exp_stripLog {z : ℂ} (hz : z ∈ analyticStrip halfWidth) :
    Complex.exp (stripLog z) = complexDenominator z := by
  let ratio := fun u => Complex.exp (stripLog u) / complexDenominator u
  have ratio_derivative (u : ℂ) (hu : u ∈ analyticStrip halfWidth) : HasDerivAt ratio 0 u := by
    have differential := (Complex.hasDerivAt_exp (stripLog u)).comp u (log_derivative hu)
    have quotient := differential.div (denom_derivative u) (complexDenominator_ne_zero hu)
    convert quotient using 1
    simp only [Function.comp_apply, logarithmicDerivative]
    field_simp [complexDenominator_ne_zero hu]
    ring
  have initial : ratio 0 = 1 := by simp [ratio, stripLog_zero, complexDenominator, complexHeight]
  have eq := (strip_isOpen halfWidth).eqOn_of_deriv_eq (g := fun _ => (1 : ℂ))
    (x := 0) (strip_isConvex halfWidth).isPreconnected
    (fun x hx => (ratio_derivative x hx).differentiableAt.differentiableWithinAt)
    (differentiableOn_const (1 : ℂ)) (fun x hx => by rw [(ratio_derivative x hx).deriv, deriv_const])
    (by simpa [analyticStrip] using halfWidth_pos) initial hz
  exact (div_eq_one_iff_eq (complexDenominator_ne_zero hz)).mp eq

private theorem stripLog_re {z : ℂ} (hz : z ∈ analyticStrip halfWidth) :
    (stripLog z).re = Real.log ‖complexDenominator z‖ := by
  rw [← exp_stripLog hz, Complex.norm_exp, Real.log_exp]

private theorem stripLog_real (x : ℝ) : stripLog (x : ℂ) = (Real.log (Real.cosh (height x)) : ℂ) := by
  have inside : (x : ℂ) ∈ analyticStrip halfWidth := by simpa [analyticStrip] using halfWidth_pos
  apply Complex.ext
  · rw [stripLog_re inside, Complex.ofReal_re, complexDenominator, complexHeight_real, ← Complex.ofReal_cosh,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.cosh_pos _)]
  · have slope_eq (t : ℝ) : logarithmicDerivative (t : ℂ) =
        ((halfWidth * Real.cosh t * Real.sinh (height t) / Real.cosh (height t) : ℝ) : ℂ) := by
      simp [logarithmicDerivative, denomSlope, complexDenominator, complexHeight_real, ← Complex.ofReal_cosh,
        ← Complex.ofReal_sinh, Complex.ofReal_div, Complex.ofReal_mul]
    unfold stripLog wedgeIntegral
    simp only [Complex.zero_re, Complex.ofReal_re, Complex.zero_im, Complex.ofReal_im, Complex.ofReal_zero,
      zero_mul, add_zero, intervalIntegral.integral_same, smul_zero]
    simp_rw [slope_eq]
    have continuous_height : Continuous height := by unfold height; fun_prop
    have continuous_slope : Continuous (fun t : ℝ => halfWidth * Real.cosh t * Real.sinh (height t) /
        Real.cosh (height t)) := by
      apply Continuous.div (by fun_prop) (Real.continuous_cosh.comp continuous_height)
      exact fun t => (Real.cosh_pos (height t)).ne'
    have integral_cast := Complex.ofRealCLM.intervalIntegral_comp_comm (μ := volume) (a := (0 : ℝ)) (b := x)
      (f := fun t : ℝ => halfWidth * Real.cosh t * Real.sinh (height t) / Real.cosh (height t))
      (continuous_slope.intervalIntegrable 0 x)
    simp only [Complex.ofRealCLM_apply] at integral_cast
    rw [integral_cast, Complex.ofReal_im]

/-- The explicit holomorphic profile with the branch normalized on the real axis. -/
def complexProfile (α β : ℝ) (w : ℂ → ℂ) (z : ℂ) : ℂ :=
  (halfWidth : ℂ) * Complex.cosh z * Complex.exp ((β - α : ℝ) * complexHeight z) *
    Complex.exp ((-(α + β + 2) : ℝ) * stripLog z) * w (Complex.tanh (complexHeight z))

/-- Math Workspace anchor: h-506b9613c5ffae92
The profile extends analytically to the entire open strip for any entire factor. -/
theorem complexProfile_analytic (α β : ℝ) {w : ℂ → ℂ} (entire : Differentiable ℂ w) :
    AnalyticOnNhd ℂ (complexProfile α β w) (analyticStrip halfWidth) := by
  apply DifferentiableOn.analyticOnNhd _ (strip_isOpen _)
  have L : DifferentiableOn ℂ stripLog (analyticStrip halfWidth) := fun _ hz =>
    (log_derivative hz).differentiableAt.differentiableWithinAt
  have t : DifferentiableOn ℂ (fun z => Complex.tanh (complexHeight z)) (analyticStrip halfWidth) := by
    simp only [Complex.tanh_eq_sinh_div_cosh]
    exact (show DifferentiableOn ℂ (fun z => Complex.sinh (complexHeight z)) _ by unfold complexHeight; fun_prop).div
      (fun z _ => (denom_derivative z).differentiableAt.differentiableWithinAt)
      (fun _ hz => complexDenominator_ne_zero hz)
  have rest : DifferentiableOn ℂ (fun z : ℂ => (halfWidth : ℂ) * Complex.cosh z *
      Complex.exp ((β - α : ℝ) * complexHeight z)) (analyticStrip halfWidth) := by unfold complexHeight; fun_prop
  have pow_part : DifferentiableOn ℂ (fun z => Complex.exp ((-(α + β + 2) : ℝ) * stripLog z))
      (analyticStrip halfWidth) :=
    Complex.differentiable_exp.comp_differentiableOn
      ((differentiableOn_const (((-(α + β + 2) : ℝ) : ℂ))).mul L)
  exact (rest.mul pow_part).mul (entire.comp_differentiableOn t)

/-- Math Workspace anchor: h-506b9613c5ffae92
The chosen branch on the real axis is the actual compensated integrand in (14.1). -/
theorem complexProfile_trace (α β : ℝ) (w : ℂ → ℂ) (x : ℝ) :
    complexProfile α β w (x : ℂ) = transformedIntegrand α β (fun t : ℝ => w (t : ℂ)) x := by
  rw [complexProfile, transformedIntegrand, complexHeight_real, stripLog_real]
  simp only [← Complex.ofReal_cosh, ← Complex.ofReal_tanh, ← Complex.ofReal_mul, ← Complex.ofReal_exp,
    Complex.real_smul]
  rw [Real.rpow_def_of_pos (Real.cosh_pos _), mul_comm (Real.log _)]
  rfl

private theorem norm_cosh_upper (z : ℂ) : ‖Complex.cosh z‖ ≤ Real.exp |z.re| := by
  have h := norm_add_le (Complex.exp z) (Complex.exp (-z))
  rw [Complex.norm_exp, Complex.norm_exp, Complex.neg_re] at h
  have h₁ := Real.exp_le_exp.mpr (le_abs_self z.re)
  have h₂ := Real.exp_le_exp.mpr (neg_le_abs z.re)
  rw [Complex.cosh, norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num]
  linarith

private theorem norm_sinh_upper (z : ℂ) : ‖Complex.sinh z‖ ≤ Real.exp |z.re| := by
  have h := norm_sub_le (Complex.exp z) (Complex.exp (-z))
  rw [Complex.norm_exp, Complex.norm_exp, Complex.neg_re] at h
  have h₁ := Real.exp_le_exp.mpr (le_abs_self z.re)
  have h₂ := Real.exp_le_exp.mpr (neg_le_abs z.re)
  rw [Complex.sinh, norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num]
  linarith

private theorem exp_neg_le_half {s : ℝ} (hs : 1 ≤ s) : Real.exp (-s) ≤ Real.exp s / 2 := by
  have twice : (2 : ℝ) ≤ Real.exp (s + s) := (by linarith : (2 : ℝ) ≤ s + s + 1).trans
    (Real.add_one_le_exp _)
  rw [Real.exp_add] at twice
  rw [Real.exp_neg]
  apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
  rw [mul_comm, ← div_eq_mul_inv]
  exact (div_le_iff₀ (Real.exp_pos _)).mpr twice

private theorem abs_sinh_lower {s : ℝ} (hs : 1 ≤ |s|) : Real.exp |s| / 4 ≤ |Real.sinh s| := by
  have abs_sinh : |Real.sinh s| = Real.sinh |s| := by
    rcases le_total 0 s with h | h
    · simp [abs_of_nonneg h, Real.sinh_nonneg_iff.mpr h]
    · rw [abs_of_nonpos h, Real.sinh_neg, abs_of_nonpos (Real.sinh_nonpos_iff.mpr h)]
  rw [abs_sinh, Real.sinh_eq]
  linarith [exp_neg_le_half hs]

private theorem height_lower {d : ℝ} {z : ℂ} (hd : d < halfWidth) (hz : |z.im| ≤ d)
    (far : 1 ≤ |z.re|) : (halfWidth * Real.cos d / 4) * Real.exp |z.re| ≤ |(complexHeight z).re| := by
  have cos_order : Real.cos d ≤ Real.cos z.im := by
    rw [← Real.cos_abs z.im]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by dsimp [halfWidth] at hd; linarith [Real.pi_pos]) hz
  have cos_pos : 0 < Real.cos d :=
    Real.cos_pos_of_mem_Ioo ⟨by dsimp [halfWidth] at hd; linarith [abs_nonneg z.im], hd⟩
  rw [(complexHeight_components z).1, abs_mul, abs_mul, abs_of_pos halfWidth_pos,
    abs_of_pos (cos_pos.trans_le cos_order)]
  calc
    _ = halfWidth * (Real.exp |z.re| / 4) * Real.cos d := by ring
    _ ≤ halfWidth * |Real.sinh z.re| * Real.cos z.im :=
      mul_le_mul (mul_le_mul_of_nonneg_left (abs_sinh_lower far) halfWidth_pos.le) cos_order
        cos_pos.le (by positivity [halfWidth_pos])

private theorem power_factor_norm {z : ℂ} (hz : z ∈ analyticStrip halfWidth) (r : ℝ) :
    ‖Complex.exp ((-r : ℝ) * stripLog z)‖ = Real.exp (-r * Real.log ‖complexDenominator z‖) := by
  rw [Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    stripLog_re hz]

private theorem absorb_exp (s : ℝ) {B : ℝ} (positive : 0 < B) :
    Real.exp s * Real.exp (-B * Real.exp s) ≤ B⁻¹ := by
  have elower : B * Real.exp s ≤ Real.exp (B * Real.exp s) := by
    linarith [Real.add_one_le_exp (B * Real.exp s)]
  rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _), inv_mul_eq_div]
  exact (le_div_iff₀ positive).mpr (by simpa only [mul_comm] using elower)

private theorem compact_profile_bound (α β : ℝ) {w : ℂ → ℂ} (entire : Differentiable ℂ w)
    {d R : ℝ} (hd₀ : 0 ≤ d) (hd : d < halfWidth) (hR : 0 ≤ R) :
    ∃ K > 0, ∀ z : ℂ, |z.re| ≤ R → |z.im| ≤ d → ‖complexProfile α β w z‖ ≤ K := by
  let box := Icc (-R) R ×ℂ Icc (-d) d
  have compact : IsCompact box := isCompact_Icc.reProdIm isCompact_Icc
  have contains_zero : (0 : ℂ) ∈ box := by
    simpa [box, mem_reProdIm] using And.intro hR hd₀
  have contained : box ⊆ analyticStrip halfWidth := by
    intro z hz
    exact (abs_le.mpr (mem_reProdIm.mp hz).2).trans_lt hd
  have continuity := ((complexProfile_analytic α β entire).continuousOn.mono contained).norm
  obtain ⟨p, hp, max_at⟩ := compact.exists_isMaxOn ⟨0, contains_zero⟩ continuity
  refine ⟨‖complexProfile α β w p‖ + 1, by positivity, fun z hr hi => ?_⟩
  exact (max_at (mem_reProdIm.mpr ⟨abs_le.mp hr, abs_le.mp hi⟩)).trans (by linarith)

/-- Math Workspace anchor: h-506b9613c5ffae92
The same analytic continuation has a uniform double-exponential bound on every strictly inner closed strip. -/
theorem complexProfile_double_exponential {α β : ℝ} (hα : -1 < α) (hβ : -1 < β)
    {w : ℂ → ℂ} (entire : Differentiable ℂ w) {d : ℝ} (hd₀ : 0 < d) (hd : d < halfWidth) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧
      ∀ z : ℂ, |z.im| ≤ d → ‖complexProfile α β w z‖ ≤ A * Real.exp (-B * Real.exp |z.re|) := by
  let r := α + β + 2
  let p := r - |β - α|
  let C := halfWidth * Real.cos d / 4
  let B := p * C / 2
  let R := max 1 C⁻¹
  have rp : 0 < r := by dsimp [r]; linarith
  have pp : 0 < p := sub_pos.mpr (abs_lt.mpr ⟨by dsimp [r]; linarith, by dsimp [r]; linarith⟩)
  have cp : 0 < C := by
    dsimp [C]
    have cos_pos := Real.cos_pos_of_mem_Ioo (show d ∈ Ioo (-halfWidth) halfWidth from
      ⟨by linarith [halfWidth_pos], hd⟩)
    positivity [halfWidth_pos]
  have bp : 0 < B := by dsimp [B]; positivity
  have Rp : (1 : ℝ) ≤ R := le_max_left _ _
  obtain ⟨K, kp, central⟩ := compact_profile_bound α β entire hd₀.le hd (by linarith : 0 ≤ R)
  let ball : Set ℂ := Metric.closedBall 0 4
  have ball_zero : (0 : ℂ) ∈ ball := Metric.mem_closedBall_self (by norm_num)
  obtain ⟨p₀, _, w_max⟩ := (isCompact_closedBall (0 : ℂ) 4).exists_isMaxOn
    ⟨0, ball_zero⟩ entire.continuous.norm.continuousOn
  let W := ‖w p₀‖ + 1
  let L := halfWidth * (4 : ℝ) ^ r * W
  let A := L * B⁻¹ + K * Real.exp (B * Real.exp R)
  have Lp : 0 < L := by dsimp [L, W]; positivity [halfWidth_pos]
  have Ap : 0 < A := by dsimp [A]; positivity
  refine ⟨A, B, Ap, bp, fun z hz => ?_⟩
  have inside : z ∈ analyticStrip halfWidth := hz.trans_lt hd
  by_cases far : R ≤ |z.re|
  · let a := |(complexHeight z).re|
    have a_lower : C * Real.exp |z.re| ≤ a := height_lower hd hz (Rp.trans far)
    have a_big : 1 ≤ a := by
      have h := (le_max_right (1 : ℝ) C⁻¹).trans far
      have e : |z.re| ≤ Real.exp |z.re| := by linarith [Real.add_one_le_exp |z.re|]
      have g := mul_le_mul_of_nonneg_left (h.trans e) cp.le
      rw [mul_inv_cancel₀ cp.ne'] at g
      exact g.trans a_lower
    have D_lower : Real.exp a / 4 ≤ ‖complexDenominator z‖ := by
      have reverse : (Real.exp a - Real.exp (-a)) / 2 ≤ ‖complexDenominator z‖ := norm_cosh_lower _
      linarith [exp_neg_le_half a_big]
    have norm_D_pos : 0 < ‖complexDenominator z‖ := norm_pos_iff.mpr (complexDenominator_ne_zero inside)
    have log_lower : a - Real.log 4 ≤ Real.log ‖complexDenominator z‖ := by
      have log_bound := Real.log_le_log (by positivity : 0 < Real.exp a / 4) D_lower
      rwa [Real.log_div (Real.exp_pos a).ne' (by norm_num), Real.log_exp] at log_bound
    have power_norm : ‖Complex.exp ((-r : ℝ) * stripLog z)‖ ≤ (4 : ℝ) ^ r * Real.exp (-r * a) := by
      rw [power_factor_norm inside, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 4), ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left log_lower rp.le])
    have exp_norm : ‖Complex.exp ((β - α : ℝ) * complexHeight z)‖ ≤ Real.exp (|β - α| * a) := by
      rw [Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      exact Real.exp_le_exp.mpr ((le_abs_self _).trans_eq (abs_mul _ _))
    have tanh_norm : ‖Complex.tanh (complexHeight z)‖ ≤ 4 := by
      rw [Complex.tanh_eq_sinh_div_cosh, norm_div]
      change ‖Complex.sinh (complexHeight z)‖ / ‖complexDenominator z‖ ≤ 4
      apply (div_le_iff₀ norm_D_pos).mpr
      exact (norm_sinh_upper _).trans (by linarith)
    have w_norm : ‖w (Complex.tanh (complexHeight z))‖ ≤ W := by
      have mem : Complex.tanh (complexHeight z) ∈ ball := by
        change Complex.tanh (complexHeight z) ∈ Metric.closedBall 0 4
        rwa [Metric.mem_closedBall, dist_zero_right]
      exact (w_max mem).trans (by dsimp [W]; linarith)
    have rate : (|β - α| * a) + (-r * a) = -p * a := by dsimp [p]; ring
    have combine :
        halfWidth * Real.exp |z.re| * Real.exp (|β - α| * a) *
          ((4 : ℝ) ^ r * Real.exp (-r * a)) * W =
          L * Real.exp |z.re| * Real.exp (-p * a) := by
      rw [← rate, Real.exp_add]
      dsimp [L]
      ring
    have bound : ‖complexProfile α β w z‖ ≤ L * Real.exp |z.re| * Real.exp (-p * a) := by
      rw [← combine, complexProfile, norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos halfWidth_pos]
      have m₁ := mul_le_mul_of_nonneg_left (norm_cosh_upper z) halfWidth_pos.le
      have m₂ := mul_le_mul m₁ exp_norm (norm_nonneg _) (by positivity)
      have m₃ := mul_le_mul m₂ power_norm (norm_nonneg _) (by positivity)
      exact mul_le_mul m₃ w_norm (norm_nonneg _) (by positivity)
    have decay := Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left a_lower (neg_nonpos.mpr pp.le))
    have split : -p * (C * Real.exp |z.re|) = -B * Real.exp |z.re| + -B * Real.exp |z.re| := by
      dsimp [B]
      ring
    calc
      _ ≤ L * Real.exp |z.re| * Real.exp (-p * (C * Real.exp |z.re|)) :=
        bound.trans (mul_le_mul_of_nonneg_left decay (by positivity))
      _ = L * (Real.exp |z.re| * Real.exp (-B * Real.exp |z.re|)) * Real.exp (-B * Real.exp |z.re|) := by
        rw [split, Real.exp_add]
        ring
      _ ≤ L * B⁻¹ * Real.exp (-B * Real.exp |z.re|) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (absorb_exp _ bp) Lp.le) (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (by positivity)
  · have hr := (lt_of_not_ge far).le
    have exp_le := Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (Real.exp_le_exp.mpr hr) (neg_nonpos.mpr bp.le))
    calc
      _ ≤ K := central z hr hz
      _ = (K * Real.exp (B * Real.exp R)) * Real.exp (-B * Real.exp R) := by
        rw [neg_mul, Real.exp_neg, mul_assoc, mul_inv_cancel₀ (Real.exp_pos _).ne', mul_one]
      _ ≤ (K * Real.exp (B * Real.exp R)) * Real.exp (-B * Real.exp |z.re|) :=
        mul_le_mul_of_nonneg_left exp_le (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (by positivity)

/-- Math Workspace anchor: h-506b9613c5ffae92
The normalized branch, its real trace in (14.1), and the uniform estimate (14.2). -/
theorem complex_strip_bound {α β : ℝ} (hα : -1 < α) (hβ : -1 < β)
    {w : ℂ → ℂ} (entire : Differentiable ℂ w) {d : ℝ} (hd₀ : 0 < d) (hd : d < halfWidth) :
    ∃ G : ℂ → ℂ, AnalyticOnNhd ℂ G (analyticStrip halfWidth) ∧
      (∀ x : ℝ, G (x : ℂ) = transformedIntegrand α β (fun t : ℝ => w (t : ℂ)) x) ∧
      ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ z : ℂ, |z.im| ≤ d →
        ‖G z‖ ≤ A * Real.exp (-B * Real.exp |z.re|) :=
  ⟨complexProfile α β w, complexProfile_analytic α β entire, complexProfile_trace α β w,
    complexProfile_double_exponential hα hβ entire hd₀ hd⟩

/-- The normalized continuation at the arcsine parameters is the quotient with the simple boundary poles. -/
theorem complexProfile_arcsine {z : ℂ} (hz : z ∈ analyticStrip halfWidth) :
    complexProfile (-1 / 2) (-1 / 2) (fun _ => 1) z = arcsineComplexProfile z := by
  unfold complexProfile arcsineComplexProfile
  have delta : (-1 / 2 : ℝ) - (-1 / 2) = 0 := by norm_num
  have power : -((-1 / 2 : ℝ) + (-1 / 2) + 2) = -1 := by norm_num
  rw [delta, power]
  simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one, Complex.ofReal_neg,
    Complex.ofReal_one, neg_one_mul, Complex.exp_neg, exp_stripLog hz, div_eq_mul_inv]

end
end MathLibrary.NumericalAnalysis.Quadrature.TanhSinh
