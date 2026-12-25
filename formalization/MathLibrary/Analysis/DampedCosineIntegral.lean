import MathLibrary.Analysis.DarbouxParameterDerivative
import MathLibrary.Analysis.ExponentialIntegralMoments
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# The logarithmic integral of a cosine difference

The extension at zero is implemented by a finite directed sine integral in
the frequency parameter. All improper values below are limits of actual
Darboux cutoffs.
-/

open Filter MeasureTheory Set
open scoped Interval Topology

namespace MathLibrary.Analysis

open Darboux (orientedIntegral orientedIntegral_eq_intervalIntegral_of_continuousOn)

/-- The continuous extension of the cosine difference divided by its argument. -/
noncomputable def cosineDifferenceKernel (a b x : ℝ) : ℝ :=
  ∫ s in a..b, Real.sin (s * x)

/-- Damping the continuous extension with rate `t`. -/
noncomputable def dampedCosineDifferenceKernel (a t b x : ℝ) : ℝ :=
  Real.exp (-(t * x)) * cosineDifferenceKernel a b x

private theorem cosineDifferenceKernel_joint (a : ℝ) :
    Continuous (Function.uncurry (cosineDifferenceKernel a)) := by
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (f := fun (p : ℝ × ℝ) s => Real.sin (s * p.2)) (by fun_prop) continuous_fst

private theorem cosineDifferenceKernel_continuous (a b : ℝ) :
    Continuous (cosineDifferenceKernel a b) :=
  (cosineDifferenceKernel_joint a).comp (continuous_const.prodMk continuous_id)

private theorem dampedCosineDifferenceKernel_joint_frequency (a t : ℝ) :
    Continuous (Function.uncurry (dampedCosineDifferenceKernel a t)) :=
  (show Continuous (fun p : ℝ × ℝ => Real.exp (-(t * p.2))) by fun_prop).mul (cosineDifferenceKernel_joint a)

private theorem dampedCosineDifferenceKernel_joint_damping (a b : ℝ) :
    Continuous (Function.uncurry (fun t x => dampedCosineDifferenceKernel a t b x)) :=
  (show Continuous (fun p : ℝ × ℝ => Real.exp (-(p.1 * p.2))) by fun_prop).mul
    ((cosineDifferenceKernel_continuous a b).comp continuous_snd)

private theorem dampedCosineDifferenceKernel_continuous (a t b : ℝ) :
    Continuous (dampedCosineDifferenceKernel a t b) :=
  (dampedCosineDifferenceKernel_joint_frequency a t).comp (continuous_const.prodMk continuous_id)

private theorem cosineDifferenceKernel_eq_div (a b x : ℝ) :
    cosineDifferenceKernel a b x = (Real.cos (a * x) - Real.cos (b * x)) / x := by
  by_cases hx : x = 0
  · simp [hx, cosineDifferenceKernel]
  · rw [cosineDifferenceKernel, intervalIntegral.integral_comp_mul_right Real.sin hx, integral_sin,
      smul_eq_mul, div_eq_mul_inv, mul_comm]

/-- The extended damped kernel is continuous and vanishes at zero. The
undamped numerator vanishes quadratically there. -/
theorem damped_cosine_difference_extension (a t b : ℝ) :
    Continuous (dampedCosineDifferenceKernel a t b) ∧ dampedCosineDifferenceKernel a t b 0 = 0 ∧
      (∀ x : ℝ, dampedCosineDifferenceKernel a t b x =
        Real.exp (-(t * x)) * (Real.cos (a * x) - Real.cos (b * x)) / x) ∧
      ∀ x : ℝ, |Real.cos (a * x) - Real.cos (b * x)| ≤
        (max |a| |b| * |b - a|) * x ^ 2 := by
  refine ⟨dampedCosineDifferenceKernel_continuous a t b, by simp [dampedCosineDifferenceKernel, cosineDifferenceKernel],
    by intro x; rw [dampedCosineDifferenceKernel, cosineDifferenceKernel_eq_div, mul_div_assoc], ?_⟩
  intro x
  let C := max |a| |b|
  have hbound (s : ℝ) (hs : s ∈ uIoc a b) : ‖Real.sin (s * x)‖ ≤ C * |x| := by
    have hs' := uIoc_subset_uIcc hs
    have habs : |s| ≤ C := by
      apply abs_le.mpr
      refine ⟨?_, ?_⟩
      · refine (le_min ?_ ?_).trans hs'.1
        · linarith [le_max_left |a| |b|, le_abs_self (-a), abs_neg a]
        · linarith [le_max_right |a| |b|, le_abs_self (-b), abs_neg b]
      · exact hs'.2.trans (max_le ((le_abs_self a).trans (le_max_left _ _))
          ((le_abs_self b).trans (le_max_right _ _)))
    calc
      ‖Real.sin (s * x)‖ ≤ |s * x| := by simpa only [Real.norm_eq_abs] using Real.abs_sin_le_abs
      _ ≤ _ := by rw [abs_mul]; exact mul_le_mul_of_nonneg_right habs (abs_nonneg _)
  have hCut : |cosineDifferenceKernel a b x| ≤ C * |x| * |b - a| := by
    simpa only [cosineDifferenceKernel, Real.norm_eq_abs] using intervalIntegral.norm_integral_le_of_norm_le_const hbound
  have he : Real.cos (a * x) - Real.cos (b * x) = x * cosineDifferenceKernel a b x := by
    by_cases hx : x = 0
    · simp [hx]
    · rw [cosineDifferenceKernel_eq_div, mul_comm x, div_mul_cancel₀ _ hx]
  calc
    _ = |x| * |cosineDifferenceKernel a b x| := by rw [he, abs_mul]
    _ ≤ |x| * (C * |x| * |b - a|) := mul_le_mul_of_nonneg_left hCut (abs_nonneg _)
    _ = _ := by rw [← sq_abs x]; change _ = (C * |b - a|) * |x| ^ 2; ring

private noncomputable def dampedSine (t b x : ℝ) : ℝ :=
  Real.exp (-(t * x)) * Real.sin (b * x)

private theorem dampedSine_continuous (t b : ℝ) : Continuous (dampedSine t b) := by
  unfold dampedSine
  fun_prop

private theorem dampedSine_bound (t b x : ℝ) : |dampedSine t b x| ≤ Real.exp (-(t * x)) := by
  rw [dampedSine, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_of_le_one_right (Real.exp_nonneg _) (Real.abs_sin_le_one _)

private theorem dampedCosineDifferenceKernel_deriv_frequency (a t b x : ℝ) :
    HasDerivAt (fun s => dampedCosineDifferenceKernel a t s x) (dampedSine t b x) b := by
  have h : Continuous (fun s : ℝ => Real.sin (s * x)) := by fun_prop
  exact (intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable a b)
    h.aestronglyMeasurable.stronglyMeasurableAtFilter h.continuousAt).const_mul _

/-- The damped sine Laplace integral as an actual Darboux cutoff limit. -/
theorem damped_sine_darboux_integral {t : ℝ} (ht : 0 < t) (b : ℝ) :
    HasTailImproperIntegral (fun x : ℝ => Real.exp (-(t * x)) * Real.sin (b * x))
      0 (b / (t ^ 2 + b ^ 2)) := by
  let c : ℂ := ((-t : ℝ) : ℂ) + (b : ℂ) * Complex.I
  let f (x : ℝ) := Complex.exp (c * x)
  have hcR : c.re = -t := by simp [c, Complex.mul_re]
  have hcI : c.im = b := by simp [c, Complex.mul_im]
  have hfi : IntegrableOn f (Ioi 0) := integrableOn_exp_mul_complex_Ioi
    (by rw [hcR]; exact neg_lt_zero.mpr ht) 0
  have he (x : ℝ) : (f x).im = dampedSine t b x := by
    dsimp only [f]
    rw [Complex.exp_im, Complex.mul_re, Complex.mul_im, hcR, hcI]
    simp [dampedSine, neg_mul]
  have him : IntegrableOn (fun x => (f x).im) (Ioi 0) := hfi.im
  have hdi : IntegrableOn (dampedSine t b) (Ioi 0) :=
    him.congr_fun (fun x _ => he x) measurableSet_Ioi
  have hInt : (∫ x : ℝ in Ioi 0, f x) = (-1 : ℂ) / c := by
    simpa only [f, Complex.ofReal_zero, mul_zero, Complex.exp_zero] using
      integral_exp_mul_complex_Ioi (show c.re < 0 by rw [hcR]; exact neg_lt_zero.mpr ht) 0
  have hIm : (∫ x : ℝ in Ioi 0, dampedSine t b x) = b / (t ^ 2 + b ^ 2) := by
    calc
      _ = (∫ x : ℝ in Ioi 0, (f x).im) := setIntegral_congr_fun measurableSet_Ioi (fun x _ => (he x).symm)
      _ = (∫ x : ℝ in Ioi 0, f x).im := integral_im hfi
      _ = _ := by
        rw [hInt, Complex.div_im, Complex.normSq_apply, hcR, hcI]
        simp [pow_two, neg_div]
  change HasTailImproperIntegral (dampedSine t b) 0 _
  rw [← hIm]
  exact hasTailImproperIntegral_of_continuous_of_integrableOn (dampedSine_continuous t b) hdi

/-- Positive damping makes the absolute value of the extended kernel
improperly integrable from zero. -/
theorem damped_cosine_difference_absolute_integral (a b : ℝ) {t : ℝ} (ht : 0 < t) :
    ∃ L, HasTailImproperIntegral (fun x => |dampedCosineDifferenceKernel a t b x|) 0 L := by
  let f (x : ℝ) := |dampedCosineDifferenceKernel a t b x|
  have hf : Continuous f := (dampedCosineDifferenceKernel_continuous a t b).abs
  have hExp : IntegrableOn (fun x : ℝ => 2 * Real.exp (-(t * x))) (Ioi 1) := by
    simpa only [neg_mul] using (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ht) 1).const_mul 2
  have he (x : ℝ) (hx : 1 ≤ x) : ‖f x‖ ≤ 2 * Real.exp (-(t * x)) := by
    have hx' := zero_lt_one.trans_le hx
    have hb : |Real.cos (a * x) - Real.cos (b * x)| ≤ 2 := by
      have h := (abs_sub (Real.cos (a * x)) (Real.cos (b * x))).trans
        (add_le_add (Real.abs_cos_le_one _) (Real.abs_cos_le_one _))
      simpa only [one_add_one_eq_two] using h
    dsimp only [f]
    rw [Real.norm_eq_abs, abs_abs, dampedCosineDifferenceKernel, cosineDifferenceKernel_eq_div,
      abs_mul, abs_of_pos (Real.exp_pos _), abs_div, abs_of_pos hx']
    calc
      _ ≤ Real.exp (-(t * x)) * |Real.cos (a * x) - Real.cos (b * x)| := by
        gcongr
        exact div_le_self (abs_nonneg _) hx
      _ ≤ _ := by rw [mul_comm (2 : ℝ)]; gcongr
  have hxAE : ∀ᵐ x ∂(volume.restrict (Ioi (1 : ℝ))), 1 < x := self_mem_ae_restrict measurableSet_Ioi
  have hf₁ : IntegrableOn f (Ioi 1) := hExp.mono' hf.aestronglyMeasurable
    (hxAE.mono fun x hx => he x hx.le)
  have hfI : IntegrableOn f (Ioi 0) := by
    rw [← Ioc_union_Ioi_eq_Ioi zero_le_one, integrableOn_union]
    exact ⟨(hf.intervalIntegrable 0 1).1, hf₁⟩
  exact ⟨_, hasTailImproperIntegral_of_continuous_of_integrableOn hf hfI⟩


private theorem damped_sine_finite_tail_bound {t : ℝ} (ht : 0 < t) (b : ℝ) {A B : ℝ} (hAB : A ≤ B) :
    |orientedIntegral (dampedSine t b) A B| ≤ Real.exp (-(t * A)) / t := by
  let e (x : ℝ) := Real.exp (-(t * x))
  have he : Continuous e := by dsimp [e]; fun_prop
  have hExp : (∫ x in A..B, e x) = (e A - e B) / t := by
    have hScale := intervalIntegral.integral_comp_mul_left (a := A) (b := B) (c := -t)
      Real.exp (neg_ne_zero.mpr ht.ne')
    simp only [neg_mul, smul_eq_mul, integral_exp] at hScale
    dsimp only [e]
    rw [hScale]
    field_simp [ht.ne']
    ring
  rw [orientedIntegral_eq_intervalIntegral_of_continuousOn (dampedSine_continuous t b).continuousOn]
  calc
    _ ≤ ∫ x in A..B, |dampedSine t b x| := intervalIntegral.abs_integral_le_integral_abs hAB
    _ ≤ ∫ x in A..B, e x :=
      intervalIntegral.integral_mono_on hAB ((dampedSine_continuous t b).abs.intervalIntegrable A B)
        (he.intervalIntegrable A B) (fun x _ => dampedSine_bound t b x)
    _ = (e A - e B) / t := hExp
    _ ≤ _ := div_le_div_of_nonneg_right (sub_le_self _ (Real.exp_nonneg _)) ht.le

private theorem damped_sine_uniform_tails {t : ℝ} (ht : 0 < t) {p q : ℝ} :
    ∀ ε > (0 : ℝ), ∃ A₀ ≥ (0 : ℝ), ∀ b ∈ Icc p q, ∀ A ≥ A₀, ∀ B ≥ A,
      |orientedIntegral (dampedSine t b) A B| < ε := by
  intro ε hε
  have hmul : Tendsto (fun x : ℝ => t * x) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos ht).mpr tendsto_id
  have hExp : Tendsto (fun x : ℝ => Real.exp (-(t * x)) / t) atTop (𝓝 0) := by
    simpa only [zero_div] using (Real.tendsto_exp_neg_atTop_nhds_zero.comp hmul).div_const t
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hExp.eventually (Iio_mem_nhds hε))
  refine ⟨max N 0, le_max_right _ _, fun b _ A hA B hAB => ?_⟩
  exact (damped_sine_finite_tail_bound ht b hAB).trans_lt (hN A ((le_max_left N 0).trans hA))

/-- The closed formula for positive damping. Its definition also has the
correct value at zero damping when both frequencies are positive. -/
noncomputable def dampedCosineDifferenceValue (a t b : ℝ) : ℝ :=
  (1 / 2) * Real.log ((t ^ 2 + b ^ 2) / (t ^ 2 + a ^ 2))

/-- The damped integral has the stated logarithmic value and its actual
parameter derivative is the damped sine integral. Both orders of `a,b`
are included by using the oriented integral of the derivative. -/
theorem damped_cosine_difference_parameter (a b : ℝ) {t : ℝ} (ht : 0 < t) :
    HasTailImproperIntegral (dampedCosineDifferenceKernel a t b) 0 (dampedCosineDifferenceValue a t b) ∧
      HasDerivAt (dampedCosineDifferenceValue a t) (b / (t ^ 2 + b ^ 2)) b ∧
      dampedCosineDifferenceValue a t a = 0 := by
  let u := dampedCosineDifferenceKernel a t
  let d := dampedSine t
  let p := min a b - 1
  let q := max a b + 1
  have ha : a ∈ Ioo p q := by
    exact ⟨by dsimp [p]; linarith [min_le_left a b], by dsimp [q]; linarith [le_max_left a b]⟩
  have hb : b ∈ Ioo p q := by
    exact ⟨by dsimp [p]; linarith [min_le_right a b], by dsimp [q]; linarith [le_max_right a b]⟩
  have hAc : a ∈ Icc p q := Ioo_subset_Icc_self ha
  have hBc : b ∈ Icc p q := Ioo_subset_Icc_self hb
  have hD : Continuous (Function.uncurry d) := by
    change Continuous (fun z : ℝ × ℝ => Real.exp (-(t * z.2)) * Real.sin (z.1 * z.2))
    fun_prop
  have hAnchor : HasTailImproperIntegral (u a) 0 0 := by
    have he : u a = fun _ => 0 := by
      funext x
      simp [u, dampedCosineDifferenceKernel, cosineDifferenceKernel]
    rw [he]
    refine ⟨fun R hR => Darboux.integrableOn_of_continuousOn hR.le continuousOn_const, ?_⟩
    simpa only [Darboux.orientedIntegral_const, zero_mul] using
      (tendsto_const_nhds (x := (0 : ℝ)) (f := (atTop : Filter ℝ)))
  obtain ⟨F, G, hExists, _, _, _, hGc, hFa, hRep, hFD⟩ :=
    darboux_improper_parameter_derivative hAc (dampedCosineDifferenceKernel_joint_frequency a t).continuousOn
      hD.continuousOn (fun x _ s _ => (dampedCosineDifferenceKernel_deriv_frequency a t s x).hasDerivWithinAt)
      hAnchor (damped_sine_uniform_tails ht)
  let v (s : ℝ) := s / (t ^ 2 + s ^ 2)
  have hG (s : ℝ) (hs : s ∈ Icc p q) : G s = v s :=
    tendsto_nhds_unique (hExists s hs).2.2 (damped_sine_darboux_integral ht s).2
  have hpD (s : ℝ) : 0 < t ^ 2 + s ^ 2 := add_pos_of_pos_of_nonneg (pow_pos ht _) (sq_nonneg s)
  let P (s : ℝ) := (1 / 2) * Real.log (t ^ 2 + s ^ 2)
  have hP (s : ℝ) : HasDerivAt P (v s) s := by
    have hd := ((hasDerivAt_pow 2 s).const_add (t ^ 2)).log (hpD s).ne'
    convert hd.const_mul (1 / 2 : ℝ) using 1
    dsimp [v]
    ring
  have hPC : Continuous P := continuous_iff_continuousAt.mpr fun s => (hP s).continuousAt
  have hvC : Continuous v := continuous_id.div (by fun_prop) fun s => (hpD s).ne'
  have hF (s : ℝ) (hs : s ∈ Icc p q) : F s = dampedCosineDifferenceValue a t s := by
    have hs' := uIcc_subset_Icc hAc hs
    have hI : orientedIntegral G a s = orientedIntegral v a s := by
      rw [orientedIntegral_eq_intervalIntegral_of_continuousOn (hGc.mono hs'),
        orientedIntegral_eq_intervalIntegral_of_continuousOn hvC.continuousOn]
      exact intervalIntegral.integral_congr (fun w hw => hG w (hs' hw))
    have hFTC := (Darboux.orientedIntegral_eq_sub_of_continuousOn hvC.continuousOn hPC.continuousOn
      (fun w _ => hP w) (a := a) (b := s)).2
    rw [hRep s hs, hFa, zero_add, hI, hFTC, dampedCosineDifferenceValue,
      Real.log_div (hpD s).ne' (hpD a).ne']
    dsimp [P]
    ring
  have hEq : dampedCosineDifferenceValue a t =ᶠ[𝓝 b] F := by
    filter_upwards [Icc_mem_nhds hb.1 hb.2] with s hs
    exact (hF s hs).symm
  refine ⟨hF b hBc ▸ (hExists b hBc).1, ?_, (hF a hAc).symm ▸ hFa⟩
  have hDer := (hFD b hb).congr_of_eventuallyEq hEq
  rw [hG b hBc] at hDer
  exact hDer


/-- The finite-tail estimate is uniform down to zero damping. -/
theorem damped_cosine_difference_uniform_tail_bound {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {t A B : ℝ} (ht : 0 ≤ t) (hA : 0 < A) (hAB : A ≤ B) :
    |orientedIntegral (dampedCosineDifferenceKernel a t b) A B| ≤
      2 * (1 / a + 1 / b) / A := by
  let h (x : ℝ) := Real.cos (a * x) - Real.cos (b * x)
  let H (x : ℝ) := Real.sin (a * x) / a - Real.sin (b * x) / b
  let g (x : ℝ) := Real.exp (-(t * x)) / x
  let M := 1 / a + 1 / b
  have hSin (c : ℝ) (hc : 0 < c) (x : ℝ) :
      HasDerivAt (fun y => Real.sin (c * y) / c) (Real.cos (c * x)) x := by
    have hd := (Real.hasDerivAt_sin (c * x)).comp x ((hasDerivAt_id' x).const_mul c)
    convert hd.div_const c using 1
    simp [hc.ne']
  have hH (x : ℝ) : HasDerivAt H (h x) x := (hSin a ha x).sub (hSin b hb x)
  have hBnd (x : ℝ) : |H x| ≤ M := by
    dsimp only [H, M]
    calc
      _ ≤ |Real.sin (a * x) / a| + |Real.sin (b * x) / b| := abs_sub _ _
      _ ≤ _ := by
        simp only [abs_div, abs_of_pos ha, abs_of_pos hb]
        exact add_le_add (div_le_div_of_nonneg_right (Real.abs_sin_le_one _) ha.le)
          (div_le_div_of_nonneg_right (Real.abs_sin_le_one _) hb.le)
  have hG : ContDiffOn ℝ 1 g (Ici A) := by
    have hE : ContDiff ℝ 1 (fun x : ℝ => Real.exp (-(t * x))) := by fun_prop
    exact hE.contDiffOn.div contDiff_id.contDiffOn fun x hx => (hA.trans_le hx).ne'
  have hMono : AntitoneOn g (Ici A) := by
    intro x hx y hy hxy
    dsimp only [g]
    rw [div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hxy ht)))
      (inv_anti₀ (hA.trans_le hx) hxy) (inv_nonneg.mpr (hA.le.trans hy)) (Real.exp_nonneg _)
  have hN (x : ℝ) (hx : A ≤ x) : 0 ≤ g x := div_nonneg (Real.exp_nonneg _) (hA.le.trans hx)
  have hUpper (x : ℝ) (hx : A ≤ x) : g x ≤ 1 / x :=
    div_le_div_of_nonneg_right (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg ht (hA.le.trans hx))))
      (hA.le.trans hx)
  have hGlim : Tendsto g atTop (𝓝 0) :=
    squeeze_zero' ((eventually_ge_atTop A).mono hN)
      ((eventually_ge_atTop A).mono (fun x hx => by simpa only [one_div] using hUpper x hx))
      tendsto_inv_atTop_zero
  have hh : Continuous h := by dsimp [h]; fun_prop
  have ht' := (darboux_oscillatory_improper_tail hh.continuousOn
    (fun x _ => (hH x).hasDerivWithinAt) (fun x _ => hBnd x) hG hMono hN hGlim).1 A le_rfl B hAB
  have he : (fun x => g x * h x) = dampedCosineDifferenceKernel a t b := by
    funext x
    rw [dampedCosineDifferenceKernel, cosineDifferenceKernel_eq_div]
    dsimp only [g, h]
    rw [div_eq_mul_inv, div_eq_mul_inv]
    ring
  rw [he] at ht'
  have hM : 0 ≤ 2 * M := by dsimp [M]; positivity
  calc
    _ ≤ 2 * M * g A := ht'
    _ ≤ 2 * M * (1 / A) := mul_le_mul_of_nonneg_left (hUpper A le_rfl) hM
    _ = _ := by dsimp only [M]; ring

/-- Removing the damping is justified by one Darboux tail estimate for
every nonnegative damping rate. The undamped value is `log (b/a)`. -/
theorem darboux_cosine_difference_undamped {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∃ J : ℝ → ℝ,
      (∀ t ≥ (0 : ℝ), HasTailImproperIntegral
        (fun x => Real.exp (-(t * x)) * (Real.cos (a * x) - Real.cos (b * x)) / x) 0 (J t)) ∧
      TendstoUniformlyOn
        (fun R t => orientedIntegral (fun x => Real.exp (-(t * x)) *
          (Real.cos (a * x) - Real.cos (b * x)) / x) 0 R) J atTop (Ici 0) ∧
      ContinuousOn J (Ici 0) ∧
      (∀ t > (0 : ℝ), J t = (1 / 2) * Real.log ((t ^ 2 + b ^ 2) / (t ^ 2 + a ^ 2))) ∧
      (∀ t ≥ (0 : ℝ), ∀ A > (0 : ℝ),
        |J t - orientedIntegral (fun x => Real.exp (-(t * x)) *
          (Real.cos (a * x) - Real.cos (b * x)) / x) 0 A| ≤ 2 * (1 / a + 1 / b) / A) ∧
      Tendsto J (𝓝[>] 0) (𝓝 (Real.log (b / a))) ∧
      J 0 = Real.log (b / a) ∧
      HasTailImproperIntegral (fun x => (Real.cos (a * x) - Real.cos (b * x)) / x)
        0 (Real.log (b / a)) := by
  let u (t x : ℝ) := dampedCosineDifferenceKernel a t b x
  let K := 2 * (1 / a + 1 / b)
  have htail : ∀ ε > (0 : ℝ), ∃ A₀ ≥ (0 : ℝ), ∀ t ∈ Ici 0, ∀ A ≥ A₀, ∀ B ≥ A,
      |orientedIntegral (u t) A B| < ε := by
    intro ε hε
    have hLim : Tendsto (fun A : ℝ => K / A) atTop (𝓝 0) := by
      simpa only [div_eq_mul_inv, mul_zero] using (tendsto_inv_atTop_zero.const_mul K)
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hLim.eventually (Iio_mem_nhds hε))
    refine ⟨max 1 N, zero_le_one.trans (le_max_left _ _), fun t ht A hA B hB => ?_⟩
    have hA' : 0 < A := zero_lt_one.trans_le ((le_max_left 1 N).trans hA)
    exact (damped_cosine_difference_uniform_tail_bound ha hb ht hA' hB).trans_lt
      (hN A ((le_max_right 1 N).trans hA))
  obtain ⟨J, hJ, hUlim, hJc⟩ := uniform_darboux_tail_continuity
    (dampedCosineDifferenceKernel_joint_damping a b).continuousOn htail
  have hRaw (t : ℝ) : u t = fun x => Real.exp (-(t * x)) *
      (Real.cos (a * x) - Real.cos (b * x)) / x :=
    funext (damped_cosine_difference_extension a t b).2.2.1
  have hPos (t : ℝ) (ht : 0 < t) : J t = dampedCosineDifferenceValue a t b :=
    tendsto_nhds_unique (hJ t ht.le).2 (damped_cosine_difference_parameter a b ht).1.2
  have hV0 : dampedCosineDifferenceValue a 0 b = Real.log (b / a) := by
    rw [dampedCosineDifferenceValue]
    simp only [zero_pow (by decide : (2 : ℕ) ≠ 0), zero_add]
    rw [Real.log_div (pow_ne_zero 2 hb.ne') (pow_ne_zero 2 ha.ne'),
      Real.log_pow, Real.log_pow, Real.log_div hb.ne' ha.ne']
    push_cast
    ring
  have hDen : ContinuousAt (fun t : ℝ => t ^ 2 + a ^ 2) 0 := by fun_prop
  have hNum : ContinuousAt (fun t : ℝ => t ^ 2 + b ^ 2) 0 := by fun_prop
  have hDen0 : (0 : ℝ) ^ 2 + a ^ 2 ≠ 0 := by positivity
  have hNum0 : (0 : ℝ) ^ 2 + b ^ 2 ≠ 0 := by positivity
  have hValueC : ContinuousAt (fun t => dampedCosineDifferenceValue a t b) 0 :=
    ((hNum.div hDen hDen0).log (div_ne_zero hNum0 hDen0)).const_mul (1 / 2)
  have hEvent : (fun t => dampedCosineDifferenceValue a t b) =ᶠ[𝓝[>] 0] J := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (hPos t ht).symm
  have hLim : Tendsto J (𝓝[>] 0) (𝓝 (Real.log (b / a))) := by
    rw [← hV0]
    exact (hValueC.tendsto.mono_left nhdsWithin_le_nhds).congr' hEvent
  have hJLim : Tendsto J (𝓝[>] 0) (𝓝 (J 0)) :=
    (hJc 0 self_mem_Ici).mono Ioi_subset_Ici_self
  have hJ0 := tendsto_nhds_unique hJLim hLim
  have hBound (t : ℝ) (ht : 0 ≤ t) (A : ℝ) (hA : 0 < A) :
      |J t - orientedIntegral (u t) 0 A| ≤ K / A := by
    apply le_of_tendsto ((hJ t ht).2.sub_const (orientedIntegral (u t) 0 A)).abs
    filter_upwards [eventually_ge_atTop A] with B hAB
    have hB := hA.trans_le hAB
    have hAdd := Darboux.orientedIntegral_add ((hJ t ht).1 B hB)
      ⟨le_rfl, hB.le⟩ ⟨hA.le, hAB⟩ ⟨hB.le, le_rfl⟩
    have hEq : orientedIntegral (u t) 0 B - orientedIntegral (u t) 0 A =
        orientedIntegral (u t) A B := by linarith
    simpa only [hEq, u, K] using damped_cosine_difference_uniform_tail_bound ha hb ht hA hAB
  refine ⟨J, ?_, ?_, hJc, hPos, ?_, hLim, hJ0, ?_⟩
  · intro t ht
    exact hRaw t ▸ hJ t ht
  · have hUlim' : TendstoUniformlyOn (fun R t => orientedIntegral (u t) 0 R) J atTop (Ici 0) := hUlim
    simpa only [hRaw] using hUlim'
  · intro t ht A hA
    simpa only [hRaw, K] using hBound t ht A hA
  · have h0 : HasTailImproperIntegral (u 0) 0 (J 0) := hJ 0 self_mem_Ici
    rw [hRaw 0] at h0
    simpa only [hJ0, zero_mul, neg_zero, Real.exp_zero, one_mul] using h0


/-- At zero damping the sine in the parameter derivative has no finite
Darboux improper integral. -/
theorem undamped_sine_no_darboux_tail {b : ℝ} (hb : 0 < b) :
    ¬ ∃ L, HasTailImproperIntegral (fun x : ℝ => Real.sin (b * x)) 0 L := by
  intro hL
  have hs : Continuous (fun x : ℝ => Real.sin (b * x)) := by fun_prop
  have hI (R : ℝ) (hR : 0 < R) :
      Darboux.IntegrableOn (fun x : ℝ => Real.sin (b * x)) 0 R :=
    Darboux.integrableOn_of_continuousOn hR.le hs.continuousOn
  obtain ⟨A₀, hA₀, htail⟩ := (darboux_improper_tail_cauchy hI).mp hL (1 / b) (one_div_pos.mpr hb)
  have hπ : (0 : ℝ) < 2 * Real.pi := by positivity
  obtain ⟨n, hn⟩ := exists_nat_gt (b * A₀ / (2 * Real.pi))
  let A := (n : ℝ) * (2 * Real.pi) / b
  let B := (Real.pi + (n : ℝ) * (2 * Real.pi)) / b
  have hA : A₀ ≤ A := by
    have hn' := (div_lt_iff₀ hπ).mp hn
    exact ((lt_div_iff₀ hb).mpr (by simpa only [mul_comm A₀ b] using hn')).le
  have hAB : A ≤ B := div_le_div_of_nonneg_right (le_add_of_nonneg_left Real.pi_pos.le) hb.le
  have hAc : b * A = (n : ℝ) * (2 * Real.pi) := by
    dsimp only [A]
    rw [mul_comm, div_mul_cancel₀ _ hb.ne']
  have hBc : b * B = Real.pi + (n : ℝ) * (2 * Real.pi) := by
    dsimp only [B]
    rw [mul_comm, div_mul_cancel₀ _ hb.ne']
  have hCut : orientedIntegral (fun x : ℝ => Real.sin (b * x)) A B = 2 / b := by
    rw [orientedIntegral_eq_intervalIntegral_of_continuousOn hs.continuousOn,
      intervalIntegral.integral_comp_mul_left Real.sin hb.ne', integral_sin, hAc, hBc,
      Real.cos_nat_mul_two_pi, Real.cos_add_nat_mul_two_pi, Real.cos_pi, smul_eq_mul]
    ring
  have hbad := htail A hA B hAB
  rw [hCut, abs_of_nonneg (div_nonneg zero_le_two hb.le)] at hbad
  exact (not_lt_of_ge (div_le_div_of_nonneg_right (by norm_num) hb.le)) hbad

end MathLibrary.Analysis
