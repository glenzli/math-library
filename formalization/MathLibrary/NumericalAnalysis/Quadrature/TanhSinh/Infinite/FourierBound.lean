import MathLibrary.NumericalAnalysis.Quadrature.Periodic.AnalyticStrip.Estimate
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! # Fourier decay from the closed strip for the infinite trapezoidal rule -/

open Complex Filter MeasureTheory Set intervalIntegral
open MathLibrary.NumericalAnalysis.Quadrature.Periodic (analyticStrip)
open scoped Topology Interval

namespace MathLibrary.NumericalAnalysis.Quadrature.TanhSinh

noncomputable section

/-- The mass on the heavier horizontal boundary line, in the source convention. -/
def boundaryMass (f : ℂ → ℂ) (d : ℝ) : ℝ :=
  max (∫ x : ℝ, ‖f ((x : ℂ) + (d : ℂ) * I)‖) (∫ x : ℝ, ‖f ((x : ℂ) + ((-d : ℝ) : ℂ) * I)‖)

theorem boundaryMass_nonneg (f : ℂ → ℂ) (d : ℝ) : 0 ≤ boundaryMass f d :=
  (integral_nonneg (fun _ => norm_nonneg _)).trans (le_max_left _ _)

/-- The Fourier convention in the source uses angular frequency and no prefactor. -/
def angularFourier (g : ℝ → ℂ) (ω : ℝ) : ℂ :=
  ∫ x : ℝ, g x * Complex.exp ((-(ω * x) : ℝ) * I)

@[simp] theorem angularFourier_zero (g : ℝ → ℂ) : angularFourier g 0 = ∫ x, g x := by
  simp [angularFourier]

/-- The integrable upper envelope used for real-axis and shifted-line integrals. -/
theorem integrable_abs_exp {B : ℝ} (bp : 0 < B) :
    Integrable (fun x : ℝ => Real.exp (-B * |x|)) := by
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ)), integrableOn_union]
  constructor
  · refine (integrableOn_exp_mul_Iic bp 0).congr_fun (fun x hx => ?_) measurableSet_Iic
    rw [abs_of_nonpos (mem_Iic.mp hx), mul_neg, neg_mul, neg_neg]
  · refine (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr bp) 0).congr_fun (fun x hx => ?_) measurableSet_Ioi
    rw [abs_of_pos (mem_Ioi.mp hx)]

theorem envelope_le_exp (x : ℝ) {B : ℝ} (bp : 0 ≤ B) :
    Real.exp (-B * Real.exp |x|) ≤ Real.exp (-B * |x|) :=
  Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (by linarith [Real.add_one_le_exp |x|]) (neg_nonpos.mpr bp))

/-- The holomorphic integrand used in the contour shift at angular frequency ω. -/
def fourierPhase (f : ℂ → ℂ) (ω : ℝ) (z : ℂ) := f z * Complex.exp (-(ω : ℂ) * z * I)

private theorem phase_norm (f : ℂ → ℂ) (ω : ℝ) (z : ℂ) :
    ‖fourierPhase f ω z‖ = ‖f z‖ * Real.exp (ω * z.im) := by
  rw [fourierPhase, norm_mul, Complex.norm_exp, Complex.mul_I_re, Complex.mul_im]
  simp only [Complex.neg_re, Complex.ofReal_re, Complex.neg_im, Complex.ofReal_im, neg_zero, zero_mul, add_zero,
    neg_mul, neg_neg]

private theorem line_inside {width d y : ℝ} (hd : d < width) (hy : |y| ≤ d) (x : ℝ) :
    ((x : ℂ) + (y : ℂ) * I) ∈ analyticStrip width := by
  simpa [analyticStrip] using hy.trans_lt hd

private theorem phase_on (f : ℂ → ℂ) (ω w : ℝ) (hf : DifferentiableOn ℂ f (analyticStrip w)) :
    DifferentiableOn ℂ (fourierPhase f ω) (analyticStrip w) := by
  unfold fourierPhase
  exact hf.mul (by fun_prop)

/-- The double-exponential bound makes the actual horizontal-line values integrable. -/
theorem integrable_strip_line {f : ℂ → ℂ} {width d A B : ℝ}
    (hf : DifferentiableOn ℂ f (analyticStrip width)) (hd : d < width)
    (ha : 0 ≤ A) (hb : 0 < B)
    (bound : ∀ z : ℂ, |z.im| ≤ d → ‖f z‖ ≤ A * Real.exp (-B * Real.exp |z.re|))
    {y : ℝ} (hy : |y| ≤ d) : Integrable (fun x : ℝ => f ((x : ℂ) + (y : ℂ) * I)) := by
  have cont : Continuous (fun x : ℝ => f ((x : ℂ) + (y : ℂ) * I)) :=
    continuousOn_univ.mp (hf.continuousOn.comp (by fun_prop) (fun x _ => line_inside hd hy x))
  apply ((integrable_abs_exp hb).const_mul A).mono' cont.aestronglyMeasurable
  exact Eventually.of_forall fun x => by
    have first := bound ((x : ℂ) + (y : ℂ) * I) (by simpa using hy)
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_I_re, Complex.ofReal_im, neg_zero, add_zero] at first
    exact first.trans (mul_le_mul_of_nonneg_left (envelope_le_exp x hb.le) ha)

private theorem integrable_phase_line {f : ℂ → ℂ} {width d A B : ℝ}
    (hf : DifferentiableOn ℂ f (analyticStrip width)) (hd : d < width)
    (ha : 0 ≤ A) (hb : 0 < B)
    (bound : ∀ z : ℂ, |z.im| ≤ d → ‖f z‖ ≤ A * Real.exp (-B * Real.exp |z.re|))
    {y : ℝ} (hy : |y| ≤ d) (ω : ℝ) : Integrable (fun x : ℝ => fourierPhase f ω ((x : ℂ) + (y : ℂ) * I)) := by
  have cont : Continuous (fun x : ℝ => fourierPhase f ω ((x : ℂ) + (y : ℂ) * I)) :=
    continuousOn_univ.mp ((phase_on f ω width hf).continuousOn.comp (by fun_prop) (fun x _ => line_inside hd hy x))
  apply ((integrable_strip_line hf hd ha hb bound hy).norm.mul_const (Real.exp (ω * y))).mono'
    cont.aestronglyMeasurable
  exact Eventually.of_forall fun x => by simp [phase_norm]

private theorem abs_height_le {d y t : ℝ} (hd : 0 ≤ d) (hy : |y| ≤ d) (ht : t ∈ uIcc 0 y) : |t| ≤ d := by
  rcases le_total 0 y with h | h
  · rw [uIcc_of_le h] at ht
    exact abs_le.mpr ⟨(neg_nonpos.mpr hd).trans ht.1, ht.2.trans (le_abs_self y |>.trans hy)⟩
  · rw [uIcc_of_ge h] at ht
    exact abs_le.mpr ⟨(abs_le.mp hy).1.trans ht.1, ht.2.trans hd⟩

private theorem vanishing_side {f : ℂ → ℂ} {d A B y : ℝ} (hd : 0 ≤ d) (ha : 0 ≤ A)
    (hb : 0 < B)
    (bound : ∀ z : ℂ, |z.im| ≤ d → ‖f z‖ ≤ A * Real.exp (-B * Real.exp |z.re|))
    (hy : |y| ≤ d) (ω : ℝ) {u : ℝ → ℝ} (abscissa : ∀ R ≥ 0, |u R| = R) :
    Tendsto (fun R : ℝ => ∫ t in (0 : ℝ)..y, fourierPhase f ω ((u R : ℂ) + (t : ℂ) * I)) atTop (𝓝 0) := by
  have fast : Tendsto (fun R : ℝ => Real.exp (-B * Real.exp R)) atTop (𝓝 0) := by
    rw [show (fun R : ℝ => Real.exp (-B * Real.exp R)) = (fun R : ℝ => Real.exp (-R)) ∘
        (fun R : ℝ => B * Real.exp R) by funext R; simp [neg_mul] ]
    exact Real.tendsto_exp_neg_atTop_nhds_zero.comp (Real.tendsto_exp_atTop.const_mul_atTop hb)
  have bound_zero : Tendsto (fun R : ℝ => ((A * Real.exp (|ω| * d)) * |y|) *
      Real.exp (-B * Real.exp R)) atTop (𝓝 0) := by simpa using fast.const_mul ((A * Real.exp (|ω| * d)) * |y|)
  refine squeeze_zero_norm' ?_ bound_zero
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hr
    have pointwise (t : ℝ) (ht : t ∈ uIcc 0 y) :
        ‖fourierPhase f ω ((u R : ℂ) + (t : ℂ) * I)‖ ≤ A * Real.exp (-B * Real.exp R) * Real.exp (|ω| * d) := by
      have htd := abs_height_le hd hy ht
      have first := bound ((u R : ℂ) + (t : ℂ) * I) (by simpa using htd)
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_I_re, Complex.ofReal_im,
        neg_zero, add_zero, abscissa R hr] at first
      have exp_bound : Real.exp (ω * t) ≤ Real.exp (|ω| * d) :=
        Real.exp_le_exp.mpr (calc
          ω * t ≤ |ω| * |t| := (le_abs_self (ω * t)).trans_eq (abs_mul _ _)
          _ ≤ _ := mul_le_mul_of_nonneg_left htd (abs_nonneg _))
      rw [phase_norm]
      simpa only [Complex.add_im, Complex.ofReal_im, Complex.mul_I_im, Complex.ofReal_re, zero_add] using
        mul_le_mul first exp_bound (Real.exp_pos _).le (by positivity)
    have segment := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (0 : ℝ)) (b := y) (fun t ht => pointwise t (uIoc_subset_uIcc ht))
    simpa only [sub_zero, mul_assoc, mul_left_comm, mul_comm] using segment

/-- Math Workspace anchor: h-7a0b921eca2a6487
The angular Fourier integral can be shifted to any line inside the proved closed strip. -/
theorem angular_fourier_shift {f : ℂ → ℂ} {width d A B : ℝ}
    (hf : DifferentiableOn ℂ f (analyticStrip width)) (hd : d < width) (hd₀ : 0 ≤ d)
    (ha : 0 ≤ A) (hb : 0 < B)
    (bound : ∀ z : ℂ, |z.im| ≤ d → ‖f z‖ ≤ A * Real.exp (-B * Real.exp |z.re|))
    (ω : ℝ) {y : ℝ} (hy : |y| ≤ d) :
    angularFourier (fun x : ℝ => f (x : ℂ)) ω =
      ∫ x : ℝ, fourierPhase f ω ((x : ℂ) + (y : ℂ) * I) := by
  have bottom := integrable_phase_line hf hd ha hb bound (y := 0) (by simpa using hd₀) ω
  have top := integrable_phase_line hf hd ha hb bound hy ω
  have lower_limit := intervalIntegral_tendsto_integral bottom tendsto_neg_atTop_atBot tendsto_id
  have upper_limit := intervalIntegral_tendsto_integral top tendsto_neg_atTop_atBot tendsto_id
  have right_limit := vanishing_side hd₀ ha hb bound hy ω (u := id) (fun R hR => abs_of_nonneg hR)
  have left_limit := vanishing_side hd₀ ha hb bound hy ω (u := fun R => -R)
    (fun R hR => by rw [abs_neg, abs_of_nonneg hR])
  have identity (R : ℝ) :
      (∫ x in (-R)..R, fourierPhase f ω (x : ℂ)) =
        (∫ x in (-R)..R, fourierPhase f ω ((x : ℂ) + (y : ℂ) * I)) +
        I * (∫ t in (0 : ℝ)..y, fourierPhase f ω (((-R : ℝ) : ℂ) + (t : ℂ) * I)) -
        I * (∫ t in (0 : ℝ)..y, fourierPhase f ω ((R : ℂ) + (t : ℂ) * I)) := by
    have rectangle : Rectangle (((-R : ℝ) : ℂ)) ((R : ℂ) + (y : ℂ) * I) ⊆ analyticStrip width := by
      intro z hz
      rw [Rectangle, mem_reProdIm] at hz
      have h : z.im ∈ uIcc (0 : ℝ) y := by simpa using hz.2
      exact (abs_height_le hd₀ hy h).trans_lt hd
    have c := Complex.integral_boundary_rect_eq_zero_of_differentiableOn (fourierPhase f ω) _ _
      ((phase_on f ω width hf).mono rectangle)
    simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, Complex.add_im, Complex.mul_I_re,
      Complex.mul_I_im, neg_zero, add_zero, zero_add, Complex.ofReal_zero, zero_mul, smul_eq_mul] at c
    linear_combination c
  have upper_with_sides := (upper_limit.add (left_limit.const_mul I)).sub (right_limit.const_mul I)
  have lower_limit' : Tendsto (fun R : ℝ => ∫ x in (-R)..R, fourierPhase f ω (x : ℂ)) atTop
      (𝓝 (angularFourier (fun x : ℝ => f (x : ℂ)) ω)) := by
    simpa only [angularFourier, fourierPhase, Complex.ofReal_zero, zero_mul, add_zero, Complex.ofReal_neg,
      Complex.ofReal_mul, neg_mul] using lower_limit
  exact tendsto_nhds_unique lower_limit' (by
    simpa only [← identity, id_eq, mul_zero, add_zero, sub_zero] using upper_with_sides)

/-- Math Workspace anchor: h-7a0b921eca2a6487
The shifted integral gives the exact factor in the source, with its actual boundary mass. -/
theorem angular_fourier_strip_bound {f : ℂ → ℂ} {width d A B : ℝ}
    (hf : DifferentiableOn ℂ f (analyticStrip width)) (hd : d < width) (hd₀ : 0 ≤ d)
    (ha : 0 ≤ A) (hb : 0 < B)
    (bound : ∀ z : ℂ, |z.im| ≤ d → ‖f z‖ ≤ A * Real.exp (-B * Real.exp |z.re|)) (ω : ℝ) :
    ‖angularFourier (fun x : ℝ => f (x : ℂ)) ω‖ ≤ boundaryMass f d * Real.exp (-d * |ω|) := by
  have side {y : ℝ} (hy : |y| ≤ d) :
      ‖angularFourier (fun x : ℝ => f (x : ℂ)) ω‖ ≤
        (∫ x : ℝ, ‖f ((x : ℂ) + (y : ℂ) * I)‖) * Real.exp (ω * y) := by
    rw [angular_fourier_shift hf hd hd₀ ha hb bound ω hy]
    calc
      _ ≤ ∫ x : ℝ, ‖fourierPhase f ω ((x : ℂ) + (y : ℂ) * I)‖ := norm_integral_le_integral_norm _
      _ = _ := by simp_rw [phase_norm, Complex.add_im, Complex.ofReal_im, Complex.mul_I_im,
                           Complex.ofReal_re, zero_add, MeasureTheory.integral_mul_const]
  rcases le_total 0 ω with h | h
  · have estimate := side (y := -d) (by rw [abs_neg, abs_of_nonneg hd₀])
    rw [abs_of_nonneg h]
    rw [show ω * (-d) = -d * ω by ring] at estimate
    exact estimate.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)
  · have estimate := side (y := d) (by rw [abs_of_nonneg hd₀])
    rw [abs_of_nonpos h, show -d * -ω = ω * d by ring]
    exact estimate.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)

end
end MathLibrary.NumericalAnalysis.Quadrature.TanhSinh
