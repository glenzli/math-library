import MathLibrary.Analysis.DampedCosineIntegral
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

/-!
# The damped sinc integral and its zero-damping limit

The damped derivative uses an exponential majorant on each positive parameter
interval. The original kernels have an oscillatory Darboux tail bound uniform
all the way down to zero damping.
-/

open Filter MeasureTheory Set
open scoped Interval Topology

namespace MathLibrary.Analysis

open Darboux (orientedIntegral orientedIntegral_eq_intervalIntegral_of_continuousOn)

/-- The sinc kernel uses its continuous value one at zero. -/
noncomputable def dampedSincKernel (t x : ℝ) : ℝ :=
  Real.exp (-(t * x)) * Real.sinc x

private noncomputable def dampedSincParameterDerivative (t x : ℝ) : ℝ :=
  -(Real.exp (-(t * x)) * Real.sin x)

private theorem dampedSincKernel_joint : Continuous (Function.uncurry dampedSincKernel) :=
  (show Continuous (fun p : ℝ × ℝ => Real.exp (-(p.1 * p.2))) by fun_prop).mul
    (Real.continuous_sinc.comp continuous_snd)

private theorem dampedSincKernel_continuous (t : ℝ) : Continuous (dampedSincKernel t) :=
  dampedSincKernel_joint.comp (continuous_const.prodMk continuous_id)

private theorem dampedSincParameterDerivative_joint :
    Continuous (Function.uncurry dampedSincParameterDerivative) := by
  change Continuous (fun p : ℝ × ℝ => -(Real.exp (-(p.1 * p.2)) * Real.sin p.2))
  fun_prop

private theorem dampedSincParameterDerivative_continuous (t : ℝ) :
    Continuous (dampedSincParameterDerivative t) :=
  dampedSincParameterDerivative_joint.comp (continuous_const.prodMk continuous_id)

/-- The actual kernel takes value one at zero and agrees off zero with
the expression in the improper integral. -/
theorem damped_sinc_kernel_extension (t : ℝ) :
    Continuous (dampedSincKernel t) ∧ dampedSincKernel t 0 = 1 ∧
      ∀ x ≠ 0, dampedSincKernel t x = Real.exp (-(t * x)) * (Real.sin x / x) := by
  refine ⟨dampedSincKernel_continuous t, by simp [dampedSincKernel], fun x hx => ?_⟩
  rw [dampedSincKernel, Real.sinc_of_ne_zero hx]

private theorem hasDerivAt_dampedSincKernel (t x : ℝ) :
    HasDerivAt (fun s => dampedSincKernel s x) (dampedSincParameterDerivative t x) t := by
  have de : HasDerivAt (fun s : ℝ => -(s * x)) (-x) t := by
    simpa only [one_mul] using ((hasDerivAt_id' t).mul_const x).neg
  convert de.exp.mul_const (Real.sinc x) using 1
  rw [dampedSincParameterDerivative]
  by_cases hx : x = 0
  · simp [hx]
  · rw [Real.sinc_of_ne_zero hx]
    field_simp [hx]

/-- A primitive of the frequency-one damped sine used in the cutoff calculation. -/
noncomputable def dampedSincSinePrimitive (t x : ℝ) : ℝ :=
  -Real.exp (-(t * x)) * (t * Real.sin x + Real.cos x) / (1 + t ^ 2)

private theorem hasDerivAt_dampedSincSinePrimitive (t x : ℝ) :
    HasDerivAt (dampedSincSinePrimitive t) (Real.exp (-(t * x)) * Real.sin x) x := by
  have he : HasDerivAt (fun y : ℝ => -(t * y)) (-t) x := by
    simpa only [mul_one] using ((hasDerivAt_id' x).const_mul t).neg
  have hd := (he.exp.neg.mul (((Real.hasDerivAt_sin x).const_mul t).add (Real.hasDerivAt_cos x))).div_const
    (1 + t ^ 2)
  convert hd using 1
  simp only [Pi.neg_apply, Pi.add_apply]
  field_simp [show (1 : ℝ) + t ^ 2 ≠ 0 by positivity]
  ring

/-- Both endpoints of the finite real sine cutoff use the stated
primitive. Its far endpoint vanishes under positive damping. -/
theorem damped_sinc_sine_cutoff (t : ℝ) :
    (∀ A B : ℝ, orientedIntegral (fun x => Real.exp (-(t * x)) * Real.sin x) A B =
      dampedSincSinePrimitive t B - dampedSincSinePrimitive t A) ∧
      (0 < t → Tendsto (dampedSincSinePrimitive t) atTop (𝓝 0)) := by
  constructor
  · intro A B
    have hp : Continuous (dampedSincSinePrimitive t) :=
      continuous_iff_continuousAt.mpr fun x => (hasDerivAt_dampedSincSinePrimitive t x).continuousAt
    exact (Darboux.orientedIntegral_eq_sub_of_continuousOn (by fun_prop) hp.continuousOn
      (fun x _ => hasDerivAt_dampedSincSinePrimitive t x)).2
  · intro ht
    rw [tendsto_zero_iff_abs_tendsto_zero]
    have hm : Tendsto (fun x : ℝ => t * x) atTop atTop :=
      (tendsto_const_mul_atTop_of_pos ht).mpr tendsto_id
    have he := Real.tendsto_exp_neg_atTop_nhds_zero.comp hm
    have hb (x : ℝ) : |dampedSincSinePrimitive t x| ≤
        Real.exp (-(t * x)) * (t + 1) / (1 + t ^ 2) := by
      rw [dampedSincSinePrimitive, abs_div, abs_mul, abs_neg,
        abs_of_pos (Real.exp_pos _), abs_of_pos (show (0 : ℝ) < 1 + t ^ 2 by positivity)]
      have htrig : |t * Real.sin x + Real.cos x| ≤ t + 1 := calc
        _ ≤ |t * Real.sin x| + |Real.cos x| := abs_add_le _ _
        _ ≤ _ := by
          rw [abs_mul, abs_of_pos ht]
          simpa only [mul_one] using
            add_le_add (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one x) ht.le) (Real.abs_cos_le_one x)
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left htrig (Real.exp_nonneg _))
        (by positivity)
    exact squeeze_zero (fun _ => abs_nonneg _) hb
      (by simpa only [zero_mul, zero_div] using (he.mul_const (t + 1)).div_const (1 + t ^ 2))

private theorem dampedSincExp_tail {t : ℝ} (ht : 0 < t) :
    HasTailImproperIntegral (fun x : ℝ => Real.exp (-(t * x))) 0 (1 / t) := by
  have hC : Continuous (fun x : ℝ => Real.exp (-(t * x))) := by fun_prop
  have hL : IntegrableOn (fun x : ℝ => Real.exp (-(t * x))) (Ioi 0) := by
    simpa only [neg_mul] using integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ht) 0
  have hv : (∫ x : ℝ in Ioi 0, Real.exp (-(t * x))) = 1 / t := by
    simpa only [neg_mul, mul_zero, Real.exp_zero, div_neg, neg_div, neg_neg] using
      integral_exp_mul_Ioi (neg_lt_zero.mpr ht) 0
  exact hv ▸ hasTailImproperIntegral_of_continuous_of_integrableOn hC hL

/-- A common integrable bound for the parameter derivative at every rate
above a fixed positive lower bound. -/
theorem damped_sinc_parameter_majorant {η : ℝ} (hη : 0 < η) :
    HasTailImproperIntegral (fun x : ℝ => Real.exp (-(η * x))) 0 (1 / η) ∧
      ∀ t ≥ η, ∀ x ≥ (0 : ℝ), |-Real.exp (-(t * x)) * Real.sin x| ≤ Real.exp (-(η * x)) := by
  refine ⟨dampedSincExp_tail hη, fun t ht x hx => ?_⟩
  rw [abs_mul, abs_neg, abs_of_pos (Real.exp_pos _)]
  exact (mul_le_of_le_one_right (Real.exp_nonneg _) (Real.abs_sin_le_one _)).trans
    (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right ht hx)))

private theorem darboux_absolute_comparison_cutoffs {f g : ℝ → ℝ} {A B : ℝ}
    (hAB : A ≤ B) (hf : ContinuousOn f (uIcc A B)) (hg : ContinuousOn g (uIcc A B))
    (hle : ∀ x ∈ Icc A B, |f x| ≤ g x) :
    |orientedIntegral f A B| ≤ orientedIntegral g A B := by
  rw [orientedIntegral_eq_intervalIntegral_of_continuousOn hf,
    orientedIntegral_eq_intervalIntegral_of_continuousOn hg]
  exact (intervalIntegral.abs_integral_le_integral_abs hAB).trans
    (intervalIntegral.integral_mono_on hAB hf.abs.intervalIntegrable hg.intervalIntegrable hle)

/-- The original sinc tails have the same bound for every nonnegative
damping rate. -/
theorem damped_sinc_uniform_tail_bound {t A B : ℝ} (ht : 0 ≤ t) (hA : 0 < A) (hAB : A ≤ B) :
    |orientedIntegral (dampedSincKernel t) A B| ≤ 2 / A := by
  let g (x : ℝ) := Real.exp (-(t * x)) / x
  have hG : ContDiffOn ℝ 1 g (Ici A) := by
    have hE : ContDiff ℝ 1 (fun x : ℝ => Real.exp (-(t * x))) := by fun_prop
    exact hE.contDiffOn.div contDiff_id.contDiffOn fun x hx => (hA.trans_le hx).ne'
  have hG_nonneg (x : ℝ) (hx : A ≤ x) : 0 ≤ g x :=
    div_nonneg (Real.exp_nonneg _) (hA.le.trans hx)
  have hG_le (x : ℝ) (hx : A ≤ x) : g x ≤ x⁻¹ := by
    rw [← one_div]
    exact div_le_div_of_nonneg_right
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg ht (hA.le.trans hx)))) (hA.le.trans hx)
  have hMono : AntitoneOn g (Ici A) := by
    intro x hx y hy hxy
    dsimp only [g]
    rw [div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hxy ht)))
      (inv_anti₀ (hA.trans_le hx) hxy) (inv_nonneg.mpr (hA.le.trans hy)) (Real.exp_nonneg _)
  have hGlim : Tendsto g atTop (𝓝 0) :=
    squeeze_zero' ((eventually_ge_atTop A).mono hG_nonneg) ((eventually_ge_atTop A).mono hG_le)
      tendsto_inv_atTop_zero
  have hH (x : ℝ) : HasDerivAt (fun y => -Real.cos y) (Real.sin x) x := by
    simpa only [neg_neg] using (Real.hasDerivAt_cos x).neg
  have hT := (darboux_oscillatory_improper_tail Real.continuous_sin.continuousOn
    (fun x _ => (hH x).hasDerivWithinAt) (M := 1)
    (fun x _ => by simpa only [abs_neg] using Real.abs_cos_le_one x)
    hG hMono hG_nonneg hGlim).1 A le_rfl B hAB
  have hSub : uIcc A B ⊆ Ici A := by
    rw [uIcc_of_le hAB]
    exact fun _ hx => hx.1
  have hEq : orientedIntegral (fun x => g x * Real.sin x) A B =
      orientedIntegral (dampedSincKernel t) A B := by
    have hCont : ContinuousOn (fun x => g x * Real.sin x) (uIcc A B) :=
      (hG.continuousOn.mul Real.continuous_sin.continuousOn).mono hSub
    rw [orientedIntegral_eq_intervalIntegral_of_continuousOn hCont,
      orientedIntegral_eq_intervalIntegral_of_continuousOn (dampedSincKernel_continuous t).continuousOn]
    apply intervalIntegral.integral_congr
    intro x hx
    rw [dampedSincKernel, Real.sinc_of_ne_zero (hA.trans_le (hSub hx)).ne']
    dsimp only [g]
    ring
  rw [hEq] at hT
  exact hT.trans (by simpa only [mul_one, div_eq_mul_inv] using
    mul_le_mul_of_nonneg_left (hG_le A le_rfl) (show (0 : ℝ) ≤ 2 by norm_num))


private theorem damped_sinc_parameter_signed_tail {t : ℝ} (ht : 0 < t) :
    HasTailImproperIntegral (dampedSincParameterDerivative t) 0 (-(1 + t ^ 2)⁻¹) := by
  have hLaplace : HasTailImproperIntegral (fun x : ℝ => Real.exp (-(t * x)) * Real.sin x)
      0 ((1 + t ^ 2)⁻¹) := by
    simpa only [one_mul, one_pow, one_div, add_comm] using damped_sine_darboux_integral ht 1
  have hC : Continuous (fun x : ℝ => Real.exp (-(t * x)) * Real.sin x) := by fun_prop
  have hCut (R : ℝ) : orientedIntegral (dampedSincParameterDerivative t) 0 R =
      -orientedIntegral (fun x : ℝ => Real.exp (-(t * x)) * Real.sin x) 0 R := by
    rw [orientedIntegral_eq_intervalIntegral_of_continuousOn (dampedSincParameterDerivative_continuous t).continuousOn,
      orientedIntegral_eq_intervalIntegral_of_continuousOn hC.continuousOn]
    exact intervalIntegral.integral_neg
  refine ⟨fun R hR => Darboux.integrableOn_of_continuousOn hR.le
    (dampedSincParameterDerivative_continuous t).continuousOn, ?_⟩
  exact hLaplace.2.neg.congr' (Eventually.of_forall fun R => (hCut R).symm)

private theorem damped_sinc_uniform_derivative_tails {p q : ℝ} (hp : 0 < p) :
    ∀ ε > (0 : ℝ), ∃ A₀ ≥ (0 : ℝ), ∀ t ∈ Icc p q, ∀ A ≥ A₀, ∀ B ≥ A,
      |orientedIntegral (dampedSincParameterDerivative t) A B| < ε := by
  obtain ⟨hm, hb⟩ := damped_sinc_parameter_majorant hp
  have hev := (darboux_improper_tail_cauchy hm.1).mp ⟨_, hm⟩
  intro ε hε
  obtain ⟨A₀, hA₀, hnear⟩ := hev ε hε
  refine ⟨A₀, hA₀, fun t ht A hA B hAB => ?_⟩
  have hc : Continuous (fun x : ℝ => Real.exp (-(p * x))) := by fun_prop
  have hBound := darboux_absolute_comparison_cutoffs hAB
    (dampedSincParameterDerivative_continuous t).continuousOn hc.continuousOn (fun x hx => by
      simpa only [dampedSincParameterDerivative, neg_mul] using hb t ht.1 x (hA₀.trans (hA.trans hx.1)))
  exact hBound.trans_lt ((le_abs_self _).trans_lt (hnear A hA B hAB))

private theorem hasDerivAt_darboux_damped_sinc_value {I : ℝ → ℝ}
    (hI : ∀ s ∈ Ici (0 : ℝ), HasTailImproperIntegral (dampedSincKernel s) 0 (I s))
    {t : ℝ} (ht : 0 < t) : HasDerivAt I (-(1 + t ^ 2)⁻¹) t := by
  let p := t / 2
  let q := t + 1
  have hp : 0 < p := by dsimp [p]; positivity
  have ht' : t ∈ Ioo p q := ⟨by dsimp [p]; linarith, by dsimp [q]; linarith⟩
  obtain ⟨F, G, hExists, _, _, _, _, _, _, hD⟩ :=
    darboux_improper_parameter_derivative (Ioo_subset_Icc_self ht') dampedSincKernel_joint.continuousOn
      dampedSincParameterDerivative_joint.continuousOn
      (fun x _ s _ => (hasDerivAt_dampedSincKernel s x).hasDerivWithinAt)
      (hI t ht.le) (damped_sinc_uniform_derivative_tails hp)
  have he : I =ᶠ[𝓝 t] F := by
    filter_upwards [Icc_mem_nhds ht'.1 ht'.2] with s hs
    exact tendsto_nhds_unique (hI s (hp.le.trans hs.1)).2 (hExists s hs).1.2
  have hG : G t = -(1 + t ^ 2)⁻¹ :=
    tendsto_nhds_unique (hExists t (Ioo_subset_Icc_self ht')).2.2 (damped_sinc_parameter_signed_tail ht).2
  exact hG ▸ (hD t ht').congr_of_eventuallyEq he

private theorem damped_sinc_value_le {I : ℝ → ℝ}
    (hI : ∀ s ∈ Ici (0 : ℝ), HasTailImproperIntegral (dampedSincKernel s) 0 (I s))
    {t : ℝ} (ht : 0 < t) : |I t| ≤ 1 / t := by
  have hE : Continuous (fun x : ℝ => Real.exp (-(t * x))) := by fun_prop
  apply le_of_tendsto_of_tendsto (hI t ht.le).2.abs (dampedSincExp_tail ht).2
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
  apply darboux_absolute_comparison_cutoffs hR (dampedSincKernel_continuous t).continuousOn hE.continuousOn
  intro x _
  rw [dampedSincKernel, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_of_le_one_right (Real.exp_nonneg _) (Real.abs_sinc_le_one x)

private theorem arctan_darboux_tail (t : ℝ) :
    HasTailImproperIntegral (fun s : ℝ => (1 + s ^ 2)⁻¹) t (Real.pi / 2 - Real.arctan t) := by
  have hc : Continuous (fun s : ℝ => (1 + s ^ 2)⁻¹) :=
    (show Continuous (fun s : ℝ => 1 + s ^ 2) by fun_prop).inv₀ fun s => by positivity
  rw [← integral_Ioi_inv_one_add_sq]
  exact hasTailImproperIntegral_of_continuous_of_integrableOn hc integrable_inv_one_add_sq.integrableOn

/-- The positive-damping derivative and arctangent value, a uniform tail
estimate extending to zero, and the undamped sinc integral `π / 2`. -/
theorem darboux_damped_sinc_and_zero_limit :
    ∃ I : ℝ → ℝ,
      (∀ t ≥ (0 : ℝ), HasTailImproperIntegral (dampedSincKernel t) 0 (I t)) ∧
      TendstoUniformlyOn (fun R t => orientedIntegral (dampedSincKernel t) 0 R) I atTop (Ici 0) ∧
      ContinuousOn I (Ici 0) ∧
      (∀ t > (0 : ℝ), HasDerivAt I (-(1 + t ^ 2)⁻¹) t ∧
        HasTailImproperIntegral (fun x : ℝ => Real.exp (-(t * x)) * Real.sin x) 0 ((1 + t ^ 2)⁻¹) ∧
        |I t| ≤ 1 / t ∧ HasTailImproperIntegral (fun s : ℝ => (1 + s ^ 2)⁻¹) t (I t) ∧
        I t = Real.pi / 2 - Real.arctan t) ∧
      (∀ t ≥ (0 : ℝ), ∀ A > (0 : ℝ), |I t - orientedIntegral (dampedSincKernel t) 0 A| ≤ 2 / A) ∧
      Tendsto I atTop (𝓝 0) ∧ Tendsto I (𝓝[>] 0) (𝓝 (Real.pi / 2)) ∧ I 0 = Real.pi / 2 ∧
      HasTailImproperIntegral Real.sinc 0 (Real.pi / 2) ∧
      ¬ ∃ L, HasTailImproperIntegral Real.sin 0 L := by
  have htail : ∀ ε > (0 : ℝ), ∃ A₀ ≥ (0 : ℝ), ∀ t ∈ Ici 0, ∀ A ≥ A₀, ∀ B ≥ A,
      |orientedIntegral (dampedSincKernel t) A B| < ε := by
    intro ε hε
    have hLim : Tendsto (fun A : ℝ => 2 / A) atTop (𝓝 0) := by
      simpa only [div_eq_mul_inv, mul_zero] using (tendsto_inv_atTop_zero.const_mul (2 : ℝ))
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hLim.eventually (Iio_mem_nhds hε))
    refine ⟨max 1 N, zero_le_one.trans (le_max_left _ _), fun t ht A hA B hAB => ?_⟩
    have hA' : 0 < A := zero_lt_one.trans_le ((le_max_left 1 N).trans hA)
    exact (damped_sinc_uniform_tail_bound ht hA' hAB).trans_lt
      (hN A ((le_max_right 1 N).trans hA))
  obtain ⟨I, hI, hUniform, hIC⟩ := uniform_darboux_tail_continuity dampedSincKernel_joint.continuousOn htail
  have hD (t : ℝ) (ht : 0 < t) := hasDerivAt_darboux_damped_sinc_value hI ht
  have hB (t : ℝ) (ht : 0 < t) := damped_sinc_value_le hI ht
  have hInf : Tendsto I atTop (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    exact squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _)
      ((eventually_gt_atTop (0 : ℝ)).mono fun t ht => by simpa only [one_div] using hB t ht)
      tendsto_inv_atTop_zero
  let C (s : ℝ) := I s + Real.arctan s
  have hCD (s : ℝ) (hs : s ∈ Ioi 0) : HasDerivAt C 0 s := by
    simpa only [C, neg_add_cancel] using (hD s hs).add (Real.hasDerivAt_arctan' s)
  have hCL : Tendsto C atTop (𝓝 (Real.pi / 2)) := by
    simpa only [C, zero_add] using hInf.add (tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atTop)
  have hVal (t : ℝ) (ht : 0 < t) : I t = Real.pi / 2 - Real.arctan t := by
    have he : EqOn C (fun _ => C t) (Ioi 0) :=
      isOpen_Ioi.eqOn_of_deriv_eq (convex_Ioi (0 : ℝ)).isPreconnected
        (fun z hz => (hCD z hz).differentiableAt.differentiableWithinAt) (differentiableOn_const (C t))
        (fun z hz => by rw [(hCD z hz).deriv, deriv_const]) ht rfl
    have hEvent : C =ᶠ[atTop] fun _ => C t :=
      (eventually_gt_atTop (0 : ℝ)).mono fun s hs => he hs
    have hCt := tendsto_nhds_unique (hCL.congr' hEvent) tendsto_const_nhds
    change Real.pi / 2 = I t + Real.arctan t at hCt
    linarith
  have hRight : Tendsto I (𝓝[>] 0) (𝓝 (Real.pi / 2)) := by
    have hCont : ContinuousAt (fun s => Real.pi / 2 - Real.arctan s) 0 :=
      (Real.hasDerivAt_arctan _).continuousAt.const_sub _
    have h := hCont.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    have hEq : (fun s => Real.pi / 2 - Real.arctan s) =ᶠ[𝓝[>] 0] I := by
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact (hVal s hs).symm
    simpa only [Real.arctan_zero, sub_zero] using h.congr' hEq
  have hZero : I 0 = Real.pi / 2 :=
    tendsto_nhds_unique ((hIC 0 self_mem_Ici).mono Ioi_subset_Ici_self) hRight
  have hTailErr (t : ℝ) (ht : 0 ≤ t) (A : ℝ) (hA : 0 < A) :
      |I t - orientedIntegral (dampedSincKernel t) 0 A| ≤ 2 / A := by
    apply le_of_tendsto ((hI t ht).2.sub_const (orientedIntegral (dampedSincKernel t) 0 A)).abs
    filter_upwards [eventually_ge_atTop A] with B hAB
    have hB := hA.trans_le hAB
    have hAdd := Darboux.orientedIntegral_add ((hI t ht).1 B hB)
      ⟨le_rfl, hB.le⟩ ⟨hA.le, hAB⟩ ⟨hB.le, le_rfl⟩
    have he : orientedIntegral (dampedSincKernel t) 0 B - orientedIntegral (dampedSincKernel t) 0 A =
        orientedIntegral (dampedSincKernel t) A B := by linarith
    simpa only [he] using damped_sinc_uniform_tail_bound ht hA hAB
  refine ⟨I, hI, hUniform, hIC, ?_, hTailErr, hInf, hRight, hZero, ?_, ?_⟩
  · intro t ht
    refine ⟨hD t ht, ?_, hB t ht, (hVal t ht).symm ▸ arctan_darboux_tail t, hVal t ht⟩
    simpa only [one_mul, one_pow, one_div, add_comm] using damped_sine_darboux_integral ht 1
  · have he : dampedSincKernel 0 = Real.sinc := by funext x; simp [dampedSincKernel]
    simpa only [he, hZero] using hI 0 self_mem_Ici
  · simpa only [one_mul] using undamped_sine_no_darboux_tail (b := 1) zero_lt_one

end MathLibrary.Analysis
