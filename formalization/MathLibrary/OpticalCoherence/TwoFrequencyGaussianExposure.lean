import MathLibrary.OpticalCoherence.GaussianExposureVariance
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence

open MeasureTheory ProbabilityTheory Filter Set
open scoped ComplexConjugate ProbabilityTheory Topology

noncomputable section
namespace MathLibrary.OpticalCoherence

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- The field with two independent Gaussian amplitudes at fixed cosine and sine modes. -/
def twoFrequencyExposureField (I ω : ℝ) (Z₁ Z₂ : Ω → ℂ) (q : ℝ × Ω) : ℂ :=
  (Real.sqrt I : ℂ) * ((Real.cos (ω * q.1) : ℂ) * Z₁ q.2 + (Real.sin (ω * q.1) : ℂ) * Z₂ q.2)

private theorem integral_four_products {A B C D : Ω → ℂ}
    (hA : Integrable A μ) (hB : Integrable B μ) (hC : Integrable C μ) (hD : Integrable D μ)
    (a b c d : ℂ) :
    (∫ p, (a * A p + b * B p) + (c * C p + d * D p) ∂μ) =
      (a * ∫ p, A p ∂μ) + (b * ∫ p, B p ∂μ) + ((c * ∫ p, C p ∂μ) + (d * ∫ p, D p ∂μ)) := by
  have ha := hA.const_mul a
  have hb := hB.const_mul b
  have hc := hC.const_mul c
  have hd := hD.const_mul d
  calc
    _ = (∫ p, a * A p + b * B p ∂μ) + (∫ p, c * C p + d * D p ∂μ) := integral_add (ha.add hb) (hc.add hd)
    _ = _ := by
      rw [integral_add ha hb, integral_add hc hd]
      rw [show (∫ p, a * A p ∂μ) = _ from integral_const_mul a A,
        show (∫ p, b * B p ∂μ) = _ from integral_const_mul b B,
        show (∫ p, c * C p ∂μ) = _ from integral_const_mul c C,
        show (∫ p, d * D p ∂μ) = _ from integral_const_mul d D]
      rfl

private theorem independentGaussian_cross_and_pseudo_zero {X Y : Ω → ℂ}
    (hX : HasGaussianLaw X μ) (hY : HasGaussianLaw Y μ) (hInd : IndepFun X Y μ)
    (hY₀ : ∫ p, Y p ∂μ = 0) : cross μ X Y = 0 ∧ opticalPseudoCorrelation μ X Y = 0 := by
  letI := hX.isProbabilityMeasure
  have hC := hInd.comp (φ := fun z : ℂ => conj z) (ψ := id) Complex.continuous_conj.measurable measurable_id
  have hXm : AEStronglyMeasurable (fun p => conj (X p)) μ :=
    Complex.continuous_conj.comp_aestronglyMeasurable hX.memLp_two.1
  refine ⟨?_, ?_⟩
  · have hz : (∫ p, conj (X p) ∂μ) * (∫ p, Y p ∂μ) = 0 := by rw [hY₀, mul_zero]
    exact (hC.integral_fun_mul_eq_mul_integral hXm hY.memLp_two.1).trans hz
  · have hz : (∫ p, X p ∂μ) * (∫ p, Y p ∂μ) = 0 := by rw [hY₀, mul_zero]
    exact (hInd.integral_fun_mul_eq_mul_integral hX.memLp_two.1 hY.memLp_two.1).trans hz

private theorem twoFrequencyGaussianExposure_model {Z₁ Z₂ : Ω → ℂ}
    (hZ₁ : HasGaussianLaw Z₁ μ) (hZ₂ : HasGaussianLaw Z₂ μ) (hInd : IndepFun Z₁ Z₂ μ)
    (hZ₁m : Measurable Z₁) (hZ₂m : Measurable Z₂)
    (hZ₁₀ : ∫ p, Z₁ p ∂μ = 0) (hZ₂₀ : ∫ p, Z₂ p ∂μ = 0)
    (hJ₁ : opticalPseudoCorrelation μ Z₁ Z₁ = 0) (hJ₂ : opticalPseudoCorrelation μ Z₂ Z₂ = 0)
    (hI₁ : intensity μ Z₁ = 1) (hI₂ : intensity μ Z₂ = 1)
    {I : ℝ} (hI : 0 < I) (ω : ℝ) :
    let E := twoFrequencyExposureField I ω Z₁ Z₂
    Measurable E ∧
      (∀ s t, HasGaussianLaw (fun p => (E (s, p), E (t, p))) μ) ∧
      (∀ t, ∫ p, E (t, p) ∂μ = 0) ∧
      (∀ s t, opticalPseudoCorrelation μ (fun p => E (s, p)) (fun p => E (t, p)) = 0) ∧
      (∀ t, intensity μ (fun p => E (t, p)) = I) ∧
      (∀ s t, cross μ (fun p => E (s, p)) (fun p => E (t, p)) = (I : ℂ) * (Real.cos (ω * (t - s)) : ℂ)) := by
  letI := hZ₁.isProbabilityMeasure
  let E := twoFrequencyExposureField I ω Z₁ Z₂
  let c (t : ℝ) : ℂ := ((Real.sqrt I * Real.cos (ω * t) : ℝ) : ℂ)
  let d (t : ℝ) : ℂ := ((Real.sqrt I * Real.sin (ω * t) : ℝ) : ℂ)
  have hE (t : ℝ) (p : Ω) : E (t, p) = c t * Z₁ p + d t * Z₂ p := by
    simp only [E, twoFrequencyExposureField, c, d, Complex.ofReal_mul]
    ring
  obtain ⟨hK₁₂, hJ₁₂⟩ := independentGaussian_cross_and_pseudo_zero hZ₁ hZ₂ hInd hZ₂₀
  obtain ⟨hK₂₁, hJ₂₁⟩ := independentGaussian_cross_and_pseudo_zero hZ₂ hZ₁ hInd.symm hZ₁₀
  have hK (s t : ℝ) : cross μ (fun p => E (s, p)) (fun p => E (t, p)) =
      (I : ℂ) * (Real.cos (ω * (t - s)) : ℂ) := by
    unfold cross
    calc
      _ = ∫ p, (conj (c s) * c t * (conj (Z₁ p) * Z₁ p) +
          conj (c s) * d t * (conj (Z₁ p) * Z₂ p)) +
          (conj (d s) * c t * (conj (Z₂ p) * Z₁ p) +
          conj (d s) * d t * (conj (Z₂ p) * Z₂ p)) ∂μ := by
        apply integral_congr_ae (Eventually.of_forall _)
        intro p
        simp only [hE, map_add, map_mul]
        ring
      _ = (conj (c s) * c t * cross μ Z₁ Z₁ + conj (c s) * d t * cross μ Z₁ Z₂) +
          (conj (d s) * c t * cross μ Z₂ Z₁ + conj (d s) * d t * cross μ Z₂ Z₂) :=
        integral_four_products (cross_integrable hZ₁.memLp_two hZ₁.memLp_two)
          (cross_integrable hZ₁.memLp_two hZ₂.memLp_two)
          (cross_integrable hZ₂.memLp_two hZ₁.memLp_two)
          (cross_integrable hZ₂.memLp_two hZ₂.memLp_two) _ _ _ _
      _ = _ := by
        rw [cross_self, cross_self, hI₁, hI₂, hK₁₂, hK₂₁]
        simp only [c, d, Complex.conj_ofReal, Complex.ofReal_one, mul_zero, add_zero, zero_add, mul_one]
        norm_cast
        rw [mul_sub, Real.cos_sub]
        calc
          _ = (Real.sqrt I) ^ 2 * (Real.cos (ω * t) * Real.cos (ω * s) +
              Real.sin (ω * t) * Real.sin (ω * s)) := by ring
          _ = _ := by rw [Real.sq_sqrt hI.le]
  refine ⟨?_, ?_, ?_, ?_, ?_, hK⟩
  · unfold twoFrequencyExposureField
    fun_prop
  · intro s t
    let L := ContinuousLinearMap.fst ℝ ℂ ℂ
    let R := ContinuousLinearMap.snd ℝ ℂ ℂ
    refine ((hInd.hasGaussianLaw hZ₁ hZ₂).map ((c s • L + d s • R).prod
      (c t • L + d t • R))).congr (Eventually.of_forall ?_)
    intro p
    change (c s * Z₁ p + d s * Z₂ p, c t * Z₁ p + d t * Z₂ p) = (E (s, p), E (t, p))
    rw [hE, hE]
  · intro t
    change (∫ p, E (t, p) ∂μ) = 0
    simp only [hE]
    calc
      _ = (∫ p, c t * Z₁ p ∂μ) + (∫ p, d t * Z₂ p ∂μ) :=
        integral_add ((hZ₁.memLp_two.integrable (by norm_num)).const_mul _) ((hZ₂.memLp_two.integrable (by norm_num)).const_mul _)
      _ = c t * (∫ p, Z₁ p ∂μ) + d t * (∫ p, Z₂ p ∂μ) :=
        congrArg₂ (· + ·) (integral_const_mul _ _) (integral_const_mul _ _)
      _ = _ := by rw [hZ₁₀, hZ₂₀, mul_zero, mul_zero, add_zero]
  · intro s t
    change (∫ p, E (s, p) * E (t, p) ∂μ) = 0
    calc
      _ = ∫ p, (c s * c t * (Z₁ p * Z₁ p) + c s * d t * (Z₁ p * Z₂ p)) +
          (d s * c t * (Z₂ p * Z₁ p) + d s * d t * (Z₂ p * Z₂ p)) ∂μ := by
        apply integral_congr_ae (Eventually.of_forall _)
        intro p
        simp only [hE]
        ring
      _ = (c s * c t * opticalPseudoCorrelation μ Z₁ Z₁ + c s * d t * opticalPseudoCorrelation μ Z₁ Z₂) +
          (d s * c t * opticalPseudoCorrelation μ Z₂ Z₁ + d s * d t * opticalPseudoCorrelation μ Z₂ Z₂) :=
        integral_four_products (hZ₁.memLp_two.integrable_mul hZ₁.memLp_two)
          (hZ₁.memLp_two.integrable_mul hZ₂.memLp_two) (hZ₂.memLp_two.integrable_mul hZ₁.memLp_two)
          (hZ₂.memLp_two.integrable_mul hZ₂.memLp_two) _ _ _ _
      _ = _ := by simp only [hJ₁, hJ₂, hJ₁₂, hJ₂₁, mul_zero, add_zero]
  · intro t
    have h := hK t t
    rw [sub_self, mul_zero, Real.cos_zero, Complex.ofReal_one, mul_one, cross_self] at h
    exact Complex.ofReal_injective h

private theorem triangular_cosine_squared {ω T : ℝ} (hω : ω ≠ 0) :
    (∫ t in (0 : ℝ)..T, (T - t) * Real.cos (ω * t) ^ 2) =
      T ^ 2 / 4 + Real.sin (ω * T) ^ 2 / (4 * ω ^ 2) := by
  let a := 2 * ω
  let F (t : ℝ) : ℝ := (T * t - t ^ 2 / 2 + (T - t) * Real.sin (a * t) / a -
    Real.cos (a * t) / a ^ 2) / 2
  have hd (t : ℝ) : HasDerivAt F ((T - t) * Real.cos (ω * t) ^ 2) t := by
    have h₁ := ((hasDerivAt_id t).const_mul T).sub (((hasDerivAt_id t).pow 2).div_const 2)
    have h₂ := (((hasDerivAt_id t).const_sub T).mul ((hasDerivAt_id t).const_mul a).sin).div_const a
    have h₃ := (((hasDerivAt_id t).const_mul a).cos).div_const (a ^ 2)
    convert ((h₁.add h₂).sub h₃).div_const 2 using 1
    simp only [id_eq, mul_one, pow_one, Nat.cast_ofNat, show (2 - 1 : ℕ) = 1 by decide]
    simp only [a, mul_assoc, Real.cos_two_mul]
    field_simp [hω]
    ring
  have hi : IntervalIntegrable (fun t : ℝ => (T - t) * Real.cos (ω * t) ^ 2) volume 0 T := by
    apply Continuous.intervalIntegrable
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t) hi]
  simp only [F, sub_self, mul_zero, Real.sin_zero, zero_mul, zero_div, add_zero, sub_zero, a,
    mul_assoc, Real.cos_two_mul_eq_one_sub]
  field_simp [hω]
  ring

/-- Math Workspace anchor: h-fba9366c91306800. The cosine coherence and exact relative exposure variance. -/
theorem twoFrequencyExposure_coherence_and_variance {Z₁ Z₂ : Ω → ℂ}
    (hZ₁ : HasGaussianLaw Z₁ μ) (hZ₂ : HasGaussianLaw Z₂ μ) (hInd : IndepFun Z₁ Z₂ μ)
    (hZ₁m : Measurable Z₁) (hZ₂m : Measurable Z₂)
    (hZ₁₀ : ∫ p, Z₁ p ∂μ = 0) (hZ₂₀ : ∫ p, Z₂ p ∂μ = 0)
    (hJ₁ : opticalPseudoCorrelation μ Z₁ Z₁ = 0) (hJ₂ : opticalPseudoCorrelation μ Z₂ Z₂ = 0)
    (hI₁ : intensity μ Z₁ = 1) (hI₂ : intensity μ Z₂ = 1)
    {I ω T : ℝ} (hI : 0 < I) (hω : 0 < ω) (hT : 0 < T) :
    let E := twoFrequencyExposureField I ω Z₁ Z₂
    (∀ s t, normalizedOpticalCoherence μ (fun p => E (s, p)) (fun p => E (t, p)) =
      (Real.cos (ω * (t - s)) : ℂ)) ∧
      Var[rectangularExposureIntensity T E; μ] / I ^ 2 =
        1 / 2 + (1 / 2) * (Real.sin (ω * T) / (ω * T)) ^ 2 := by
  letI := hZ₁.isProbabilityMeasure
  obtain ⟨hE, hG, hm, hJ, hPow, hK⟩ :=
    twoFrequencyGaussianExposure_model hZ₁ hZ₂ hInd hZ₁m hZ₂m hZ₁₀ hZ₂₀ hJ₁ hJ₂ hI₁ hI₂ hI ω
  refine ⟨?_, ?_⟩
  · intro s t
    rw [normalizedOpticalCoherence, hK, hPow, hPow, ← pow_two, Real.sqrt_sq hI.le]
    field_simp [Complex.ofReal_ne_zero.mpr hI.ne']
  · have hv := (rectangularGaussianExposure_variance hE hG hm hJ hI hT hPow
      (g := fun τ => (Real.cos (ω * τ) : ℂ)) hK).2.2
    simp_rw [Complex.norm_real, Real.norm_eq_abs, sq_abs] at hv
    rw [hv, triangular_cosine_squared hω.ne']
    field_simp [hω.ne', hT.ne']
    ring

private theorem bounded_ratio_atTop {f : ℝ → ℝ} {M a : ℝ} (ha : 0 < a)
    (hf : ∀ x, ‖f x‖ ≤ M) : Tendsto (fun T : ℝ => f T / (a * T)) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have hm : Tendsto (fun T : ℝ => (M / a) * T⁻¹) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul (M / a)
  refine squeeze_zero' (Eventually.of_forall fun T => norm_nonneg _) ?_ hm
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  rw [norm_div, Real.norm_of_nonneg (mul_pos ha hT).le]
  calc
    _ ≤ M / (a * T) := div_le_div_of_nonneg_right (hf T) (mul_pos ha hT).le
    _ = _ := by rw [div_mul_eq_div_div, div_eq_mul_inv (M / a) T]

/-- Math Workspace anchor: h-f42104d88895dc00. The actual relative variance retains one half in the long limit. -/
theorem twoFrequencyExposure_variance_limit {Z₁ Z₂ : Ω → ℂ}
    (hZ₁ : HasGaussianLaw Z₁ μ) (hZ₂ : HasGaussianLaw Z₂ μ) (hInd : IndepFun Z₁ Z₂ μ)
    (hZ₁m : Measurable Z₁) (hZ₂m : Measurable Z₂)
    (hZ₁₀ : ∫ p, Z₁ p ∂μ = 0) (hZ₂₀ : ∫ p, Z₂ p ∂μ = 0)
    (hJ₁ : opticalPseudoCorrelation μ Z₁ Z₁ = 0) (hJ₂ : opticalPseudoCorrelation μ Z₂ Z₂ = 0)
    (hI₁ : intensity μ Z₁ = 1) (hI₂ : intensity μ Z₂ = 1)
    {I ω : ℝ} (hI : 0 < I) (hω : 0 < ω) :
    Tendsto (fun T : ℝ => Var[rectangularExposureIntensity T (twoFrequencyExposureField I ω Z₁ Z₂); μ] / I ^ 2)
      atTop (𝓝 (1 / 2)) := by
  have hs := bounded_ratio_atTop (f := fun T => Real.sin (ω * T)) hω (fun T => by
    simpa only [Real.norm_eq_abs] using Real.abs_sin_le_one (ω * T))
  have hf : Tendsto (fun T : ℝ => 1 / 2 + (1 / 2) * (Real.sin (ω * T) / (ω * T)) ^ 2) atTop (𝓝 (1 / 2)) := by
    simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, add_zero] using
      (tendsto_const_nhds (x := (1 / 2 : ℝ))).add ((hs.pow 2).const_mul (1 / 2))
  refine hf.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  exact (twoFrequencyExposure_coherence_and_variance hZ₁ hZ₂ hInd hZ₁m hZ₂m hZ₁₀ hZ₂₀
    hJ₁ hJ₂ hI₁ hI₂ hI hω hT).2.symm

private theorem twoFrequencyIntensity_harmonics {I : ℝ} (hI : 0 ≤ I) (x : ℝ) (z₁ z₂ : ℂ) :
    ‖(Real.sqrt I : ℂ) * ((Real.cos x : ℂ) * z₁ + (Real.sin x : ℂ) * z₂)‖ ^ 2 =
      (I / 2) * (‖z₁‖ ^ 2 + ‖z₂‖ ^ 2) +
      ((I / 2) * (‖z₁‖ ^ 2 - ‖z₂‖ ^ 2)) * Real.cos (2 * x) +
      (I * (z₁.re * z₂.re + z₁.im * z₂.im)) * Real.sin (2 * x) := by
  rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg I),
    Real.sq_sqrt hI]
  have h :
      ‖(Real.cos x : ℂ) * z₁ + (Real.sin x : ℂ) * z₂‖ ^ 2 =
        Real.cos x ^ 2 * ‖z₁‖ ^ 2 + Real.sin x ^ 2 * ‖z₂‖ ^ 2 +
        2 * Real.cos x * Real.sin x * (z₁.re * z₂.re + z₁.im * z₂.im) := by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
    ring
  rw [h, Real.cos_sq, Real.sin_sq_eq_half_sub, Real.sin_two_mul]
  ring

private theorem harmonicExposure_average {a T : ℝ} (ha : a ≠ 0) (hT : T ≠ 0) (A B C : ℝ) :
    (1 / T) * (∫ t in (0 : ℝ)..T, A + B * Real.cos (a * t) + C * Real.sin (a * t)) =
      A + B * (Real.sin (a * T) / (a * T)) + C * ((1 - Real.cos (a * T)) / (a * T)) := by
  let F (t : ℝ) : ℝ := A * t + (B / a) * Real.sin (a * t) - (C / a) * Real.cos (a * t)
  have hd (t : ℝ) : HasDerivAt F (A + B * Real.cos (a * t) + C * Real.sin (a * t)) t := by
    have h₁ := (hasDerivAt_id t).const_mul A
    have h₂ := (((hasDerivAt_id t).const_mul a).sin).const_mul (B / a)
    have h₃ := (((hasDerivAt_id t).const_mul a).cos).const_mul (C / a)
    convert (h₁.add h₂).sub h₃ using 1
    simp only [id_eq, mul_one]
    field_simp [ha]
    ring
  have hi : IntervalIntegrable (fun t : ℝ => A + B * Real.cos (a * t) + C * Real.sin (a * t)) volume 0 T := by
    apply Continuous.intervalIntegrable
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t) hi]
  simp only [F, mul_zero, Real.sin_zero, Real.cos_zero, mul_one, add_zero, zero_sub]
  field_simp [ha, hT]
  ring

omit [MeasurableSpace Ω] in
/-- Math Workspace anchor: h-f42104d88895dc00. Along each sample the exposure
converges to the average of the two fixed random mode intensities. -/
theorem twoFrequencyExposure_sample_limit (Z₁ Z₂ : Ω → ℂ) (p : Ω) {I ω : ℝ}
    (hI : 0 ≤ I) (hω : 0 < ω) :
    Tendsto (fun T : ℝ => rectangularExposureIntensity T (twoFrequencyExposureField I ω Z₁ Z₂) p)
      atTop (𝓝 ((I / 2) * (‖Z₁ p‖ ^ 2 + ‖Z₂ p‖ ^ 2))) := by
  let A := (I / 2) * (‖Z₁ p‖ ^ 2 + ‖Z₂ p‖ ^ 2)
  let B := (I / 2) * (‖Z₁ p‖ ^ 2 - ‖Z₂ p‖ ^ 2)
  let C := I * ((Z₁ p).re * (Z₂ p).re + (Z₁ p).im * (Z₂ p).im)
  let a := 2 * ω
  have ha : 0 < a := mul_pos two_pos hω
  have hs := bounded_ratio_atTop (f := fun T => Real.sin (a * T)) ha (fun T => by
    simpa only [Real.norm_eq_abs] using Real.abs_sin_le_one (a * T))
  have hc := bounded_ratio_atTop (f := fun T => 1 - Real.cos (a * T)) (M := 2) ha (fun T => by
    rw [Real.norm_of_nonneg (sub_nonneg.mpr (Real.cos_le_one _))]
    linarith [Real.neg_one_le_cos (x := a * T)])
  have hf : Tendsto (fun T : ℝ => A + B * (Real.sin (a * T) / (a * T)) +
      C * ((1 - Real.cos (a * T)) / (a * T))) atTop (𝓝 A) := by
    simpa only [mul_zero, add_zero] using
      ((tendsto_const_nhds (x := A)).add (hs.const_mul B)).add (hc.const_mul C)
  refine hf.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  rw [rectangularExposureIntensity_eq_interval hT]
  have h (t : ℝ) : ‖twoFrequencyExposureField I ω Z₁ Z₂ (t, p)‖ ^ 2 =
      A + B * Real.cos (a * t) + C * Real.sin (a * t) := by
    simpa only [twoFrequencyExposureField, A, B, C, a, mul_assoc] using
      twoFrequencyIntensity_harmonics hI (ω * t) (Z₁ p) (Z₂ p)
  simp_rw [h]
  exact (harmonicExposure_average ha.ne' hT.ne' A B C).symm

end MathLibrary.OpticalCoherence
