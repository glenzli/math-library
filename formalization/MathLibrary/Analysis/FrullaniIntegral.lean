import MathLibrary.Analysis.DarbouxParameterDerivative
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! # The exponential Frullani integral with both improper endpoints -/

open Filter MeasureTheory Set
open scoped Interval Topology

namespace MathLibrary.Analysis

open Darboux (IntegrableOn orientedIntegral orientedIntegral_eq_intervalIntegral_of_continuousOn)

/-- The continuous extension at zero of the difference of two exponentials
divided by the integration variable. -/
noncomputable def exponentialDifferenceKernel (a b x : ℝ) : ℝ :=
  ∫ s in a..b, Real.exp (-(s * x))

private theorem exponentialDifferenceKernel_joint (a : ℝ) :
    Continuous (Function.uncurry (exponentialDifferenceKernel a)) := by
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (f := fun (p : ℝ × ℝ) s ↦ Real.exp (-(s * p.2))) (by fun_prop) continuous_fst

private theorem exponentialDifferenceKernel_continuous (a b : ℝ) :
    Continuous (exponentialDifferenceKernel a b) :=
  (exponentialDifferenceKernel_joint a).comp (continuous_const.prodMk continuous_id)

private theorem exponential_negative_primitive {k : ℝ} (hk : k ≠ 0) (x : ℝ) :
    HasDerivAt (fun z : ℝ ↦ -Real.exp (-(k * z)) / k) (Real.exp (-(k * x))) x := by
  have hd : HasDerivAt (fun z : ℝ ↦ -(k * z)) (-k) x := by
    simpa only [mul_one] using ((hasDerivAt_id' x).const_mul k).neg
  convert hd.exp.neg.div_const k using 1
  field_simp [hk]

private theorem exponential_integral_formula {k : ℝ} (hk : k ≠ 0) (A B : ℝ) :
    ∫ x in A..B, Real.exp (-(k * x)) = (Real.exp (-(k * A)) - Real.exp (-(k * B))) / k := by
  have hcont : Continuous (fun x : ℝ ↦ Real.exp (-(k * x))) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ ↦ exponential_negative_primitive hk x) (hcont.intervalIntegrable A B)]
  ring

private theorem exponentialDifferenceKernel_zero (a b : ℝ) :
    exponentialDifferenceKernel a b 0 = b - a := by
  simp [exponentialDifferenceKernel]

private theorem exponentialDifferenceKernel_of_ne {x : ℝ} (hx : x ≠ 0) (a b : ℝ) :
    exponentialDifferenceKernel a b x = (Real.exp (-(a * x)) - Real.exp (-(b * x))) / x := by
  simpa only [exponentialDifferenceKernel, mul_comm x] using exponential_integral_formula hx a b

private theorem exponentialDifferenceKernel_parameter (a b x : ℝ) :
    HasDerivAt (fun s ↦ exponentialDifferenceKernel a s x) (Real.exp (-(b * x))) b := by
  have h : Continuous (fun s : ℝ ↦ Real.exp (-(s * x))) := by fun_prop
  exact intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable a b)
    h.aestronglyMeasurable.stronglyMeasurableAtFilter h.continuousAt

private theorem exponential_darboux_cutoff {t : ℝ} (ht : t ≠ 0) (A B : ℝ) :
    orientedIntegral (fun x : ℝ ↦ Real.exp (-(t * x))) A B =
      (Real.exp (-(t * A)) - Real.exp (-(t * B))) / t := by
  rw [orientedIntegral_eq_intervalIntegral_of_continuousOn
    (show ContinuousOn (fun x : ℝ ↦ Real.exp (-(t * x))) (uIcc A B) by fun_prop),
    exponential_integral_formula ht]

private theorem exponential_darboux_tail {t : ℝ} (ht : 0 < t) (A : ℝ) :
    HasTailImproperIntegral (fun x : ℝ ↦ Real.exp (-(t * x))) A (Real.exp (-(t * A)) / t) := by
  have hcont : Continuous (fun x : ℝ ↦ Real.exp (-(t * x))) := by fun_prop
  refine ⟨fun _ hr ↦ Darboux.integrableOn_of_continuousOn hr.le hcont.continuousOn, ?_⟩
  have hmul : Tendsto (fun x : ℝ ↦ t * x) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos ht).mpr tendsto_id
  have hExp := Real.tendsto_exp_neg_atTop_nhds_zero.comp hmul
  simp_rw [exponential_darboux_cutoff ht.ne']
  simpa only [sub_zero] using ((tendsto_const_nhds (x := Real.exp (-(t * A)))).sub hExp).div_const t

private theorem exponential_darboux_uniform_tails {p q : ℝ} (hp : 0 < p) :
    ∀ ε > (0 : ℝ), ∃ A₀ ≥ (0 : ℝ), ∀ t ∈ Icc p q, ∀ A ≥ A₀, ∀ B ≥ A,
      |orientedIntegral (fun x ↦ Real.exp (-(t * x))) A B| < ε := by
  intro ε hε
  have hmul : Tendsto (fun x : ℝ ↦ p * x) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos hp).mpr tendsto_id
  have hExp := (Real.tendsto_exp_neg_atTop_nhds_zero.comp hmul).div_const p
  have hLate : ∀ᶠ A in atTop, Real.exp (-(p * A)) / p < ε :=
    (by simpa only [zero_div] using hExp :
      Tendsto (fun A : ℝ ↦ Real.exp (-(p * A)) / p) atTop (𝓝 0)).eventually (Iio_mem_nhds hε)
  obtain ⟨N, hN⟩ := eventually_atTop.mp hLate
  refine ⟨max N 0, le_max_right _ _, fun t ht A hA B hB ↦ ?_⟩
  have hA0 : 0 ≤ A := (le_max_right N 0).trans hA
  have ht' : 0 < t := hp.trans_le ht.1
  have hsub : 0 ≤ Real.exp (-(t * A)) - Real.exp (-(t * B)) :=
    sub_nonneg.mpr (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hB ht'.le)))
  rw [exponential_darboux_cutoff ht'.ne', abs_of_nonneg (div_nonneg hsub ht'.le)]
  calc
    _ ≤ Real.exp (-(t * A)) / t :=
      div_le_div_of_nonneg_right (sub_le_self _ (Real.exp_nonneg _)) ht'.le
    _ ≤ Real.exp (-(p * A)) / t :=
      div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right ht.1 hA0))) ht'.le
    _ ≤ Real.exp (-(p * A)) / p := div_le_div_of_nonneg_left (Real.exp_nonneg _) hp ht.1
    _ < ε := hN A ((le_max_left N 0).trans hA)

private theorem exponentialDifferenceKernel_left_endpoint {a b R : ℝ} (hR : 0 < R) :
    HasLeftImproperIntegral (fun x ↦ (Real.exp (-(a * x)) - Real.exp (-(b * x))) / x)
      0 R (orientedIntegral (exponentialDifferenceKernel a b) 0 R) := by
  let f := exponentialDifferenceKernel a b
  let u := fun x : ℝ ↦ (Real.exp (-(a * x)) - Real.exp (-(b * x))) / x
  have hcont : Continuous f := exponentialDifferenceKernel_continuous a b
  have hlocal (r : ℝ) (hr : r ∈ Ioo 0 R) : ContinuousOn u (Icc r R) :=
    hcont.continuousOn.congr fun x hx ↦
      (exponentialDifferenceKernel_of_ne (hr.1.trans_le hx.1).ne' a b).symm
  refine ⟨hR, fun r hr ↦ Darboux.integrableOn_of_continuousOn hr.2.le (hlocal r hr), ?_⟩
  have hcontCut : ContinuousAt (fun r ↦ orientedIntegral f r R) 0 := by
    have hprim := intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable R 0)
      hcont.aestronglyMeasurable.stronglyMeasurableAtFilter hcont.continuousAt
    have he : (fun r ↦ orientedIntegral f r R) = (fun r ↦ -(∫ x in R..r, f x)) := by
      funext r
      rw [orientedIntegral_eq_intervalIntegral_of_continuousOn hcont.continuousOn, intervalIntegral.integral_symm]
    rw [he]
    exact hprim.continuousAt.neg
  apply (hcontCut.tendsto.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hR)] with r hr hlt
  have hr' : r ∈ Ioo 0 R := ⟨hr, hlt⟩
  have hle : r ≤ R := hr'.2.le
  rw [orientedIntegral_eq_intervalIntegral_of_continuousOn hcont.continuousOn,
    orientedIntegral_eq_intervalIntegral_of_continuousOn (uIcc_of_le hle ▸ hlocal r hr')]
  apply intervalIntegral.integral_congr
  intro x hx
  rw [uIcc_of_le hle] at hx
  exact exponentialDifferenceKernel_of_ne ((show 0 < r from hr).trans_le hx.1).ne' a b

private theorem exponentialDifferenceKernel_tail_bound (a b x : ℝ) (hx : 1 ≤ x) :
    |(Real.exp (-(a * x)) - Real.exp (-(b * x))) / x| ≤ Real.exp (-(a * x)) + Real.exp (-(b * x)) := by
  have hx' : 0 < x := zero_lt_one.trans_le hx
  rw [abs_div, abs_of_pos hx']
  calc
    _ ≤ |Real.exp (-(a * x)) - Real.exp (-(b * x))| := div_le_self (abs_nonneg _) hx
    _ ≤ _ := by
      simpa only [abs_of_pos (Real.exp_pos _)] using
        (abs_sub (Real.exp (-(a * x))) (Real.exp (-(b * x))))

/-- The absolute value of the unextended Frullani kernel is Darboux integrable
improperly on the tail starting at one. -/
theorem darboux_exponential_frullani_absolute_tail {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∃ C, HasTailImproperIntegral (fun x ↦ |(Real.exp (-(a * x)) - Real.exp (-(b * x))) / x|) 1 C := by
  let d (t x : ℝ) := Real.exp (-(t * x))
  have hd (t : ℝ) : Continuous (d t) := by dsimp [d]; fun_prop
  have hsum : HasTailImproperIntegral (fun x ↦ d a x + d b x) 1 (d a 1 / a + d b 1 / b) := by
    have hcont : Continuous (fun x ↦ d a x + d b x) := (hd a).add (hd b)
    refine ⟨fun R hR ↦ Darboux.integrableOn_of_continuousOn hR.le hcont.continuousOn, ?_⟩
    have he (R : ℝ) : orientedIntegral (fun x ↦ d a x + d b x) 1 R =
        orientedIntegral (d a) 1 R + orientedIntegral (d b) 1 R := by
      rw [orientedIntegral_eq_intervalIntegral_of_continuousOn hcont.continuousOn,
        orientedIntegral_eq_intervalIntegral_of_continuousOn (hd a).continuousOn,
        orientedIntegral_eq_intervalIntegral_of_continuousOn (hd b).continuousOn]
      exact intervalIntegral.integral_add ((hd a).intervalIntegrable 1 R) ((hd b).intervalIntegrable 1 R)
    simp_rw [he]
    exact (exponential_darboux_tail ha 1).2.add (exponential_darboux_tail hb 1).2
  refine darboux_improper_comparison (v := fun x ↦ d a x + d b x) ?_ hsum ?_
  · intro R hR
    apply Darboux.integrableOn_of_continuousOn hR.le
    refine (exponentialDifferenceKernel_continuous a b).abs.continuousOn.congr fun x hx ↦ ?_
    exact congrArg abs (exponentialDifferenceKernel_of_ne (zero_lt_one.trans_le hx.1).ne' a b).symm
  · intro x hx
    rw [abs_abs]
    exact exponentialDifferenceKernel_tail_bound a b x hx

/-- Both endpoints of the exponential Frullani integral are justified in
the Darboux sense. The parameter derivative comes from the uniform-tail
theorem and the value at equal parameters fixes the integration constant. -/
theorem darboux_exponential_frullani {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    let f := exponentialDifferenceKernel a
    let u (x : ℝ) := (Real.exp (-(a * x)) - Real.exp (-(b * x))) / x
    Continuous (f b) ∧ f b 0 = b - a ∧ (∀ x ≠ 0, f b x = u x) ∧
    (∀ x ≥ 1, |u x| ≤ Real.exp (-(a * x)) + Real.exp (-(b * x))) ∧
    (∀ R > 0, HasLeftImproperIntegral u 0 R (orientedIntegral (f b) 0 R)) ∧
    HasTailImproperIntegral (f b) 0 (Real.log (b / a)) ∧
    ∃ F : ℝ → ℝ, HasDerivAt F (1 / b) b ∧ F a = 0 ∧
      ∀ᶠ s in 𝓝 b, HasTailImproperIntegral (f s) 0 (F s) := by
  intro f u
  let p := min a b / 2
  let q := max a b + 1
  have hm : 0 < min a b := lt_min ha hb
  have hp : 0 < p := by dsimp [p]; positivity
  have hpa : p < a := (half_lt_self hm).trans_le (min_le_left _ _)
  have hpb : p < b := (half_lt_self hm).trans_le (min_le_right _ _)
  have haq : a < q := (le_max_left _ _).trans_lt (lt_add_of_pos_right _ zero_lt_one)
  have hbq : b < q := (le_max_right _ _).trans_lt (lt_add_of_pos_right _ zero_lt_one)
  let d (t x : ℝ) := Real.exp (-(t * x))
  have hd : Continuous (Function.uncurry d) := by dsimp [Function.uncurry, d]; fun_prop
  have hzero : HasTailImproperIntegral (f a) 0 0 := by
    have he : f a = (fun _ ↦ (0 : ℝ)) := by funext x; simp [f, exponentialDifferenceKernel]
    rw [he]
    refine ⟨fun R hR ↦ Darboux.integrableOn_of_continuousOn hR.le continuousOn_const, ?_⟩
    simp_rw [Darboux.orientedIntegral_const, zero_mul]
    exact tendsto_const_nhds
  obtain ⟨F, G, hI, _, _, _, _, hFa, _, hder⟩ :=
    darboux_improper_parameter_derivative (p := p) (q := q) (u := f) (d := d)
      ⟨hpa.le, haq.le⟩ (exponentialDifferenceKernel_joint a).continuousOn hd.continuousOn
      (fun x _ t _ ↦ (exponentialDifferenceKernel_parameter a t x).hasDerivWithinAt)
      hzero (exponential_darboux_uniform_tails hp)
  have hD (t : ℝ) (ht : t ∈ Ioo p q) : HasDerivAt F (1 / t) t := by
    have hpos := hp.trans ht.1
    have hExp := (exponential_darboux_tail hpos 0).2
    rw [mul_zero, neg_zero, Real.exp_zero] at hExp
    have hE := tendsto_nhds_unique (hI t (Ioo_subset_Icc_self ht)).2.2 hExp
    exact hE ▸ hder t ht
  have hLog (t : ℝ) (ht : t ∈ Ioo p q) :
      HasDerivAt (fun x : ℝ ↦ Real.log x - Real.log a) (1 / t) t := by
    simpa only [one_div] using (Real.hasDerivAt_log (hp.trans ht.1).ne').sub_const (Real.log a)
  have hEq := isOpen_Ioo.eqOn_of_deriv_eq (s := Ioo p q) isPreconnected_Ioo
    (fun t ht ↦ (hD t ht).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ (hLog t ht).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ (hD t ht).deriv.trans (hLog t ht).deriv.symm)
    (show a ∈ Ioo p q from ⟨hpa, haq⟩) (by simpa using hFa)
  have hFb : F b = Real.log (b / a) := by
    rw [Real.log_div hb.ne' ha.ne']
    exact hEq ⟨hpb, hbq⟩
  refine ⟨exponentialDifferenceKernel_continuous a b, exponentialDifferenceKernel_zero a b,
    fun x hx ↦ exponentialDifferenceKernel_of_ne hx a b, exponentialDifferenceKernel_tail_bound a b,
    fun _ hR ↦ exponentialDifferenceKernel_left_endpoint hR,
    hFb ▸ (hI b ⟨hpb.le, hbq.le⟩).1, ⟨F, hD b ⟨hpb, hbq⟩, hFa, ?_⟩⟩
  have hnear : ∀ᶠ s in 𝓝 b, s ∈ Icc p q := Icc_mem_nhds hpb hbq
  exact hnear.mono fun s hs ↦ (hI s hs).1

end MathLibrary.Analysis
