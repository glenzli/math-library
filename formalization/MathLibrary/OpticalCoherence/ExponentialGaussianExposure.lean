import MathLibrary.OpticalCoherence.GaussianExposureVariance
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

open MeasureTheory ProbabilityTheory Filter Set
open scoped ComplexConjugate ProbabilityTheory Topology

noncomputable section
namespace MathLibrary.OpticalCoherence

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Real exponential decay in the complex degree of coherence. -/
def exponentialExposureDegree (κ τ : ℝ) : ℂ := Real.exp (-κ * |τ|)

private theorem exponentialExposureDegree_norm_sq (κ τ : ℝ) :
    ‖exponentialExposureDegree κ τ‖ ^ 2 = Real.exp (-(2 * κ) * |τ|) := by
  rw [exponentialExposureDegree, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le,
    pow_two, ← Real.exp_add]
  congr 1
  ring

private theorem triangular_exponential_integral {a T : ℝ} (ha : a ≠ 0) :
    (∫ t in (0 : ℝ)..T, (T - t) * Real.exp (-a * t)) =
      (a * T - 1 + Real.exp (-a * T)) / a ^ 2 := by
  let F : ℝ → ℝ := fun t => Real.exp (-a * t) * ((a * t + 1 - a * T) / a ^ 2)
  have hderiv (t : ℝ) : HasDerivAt F ((T - t) * Real.exp (-a * t)) t := by
    have h₁ := ((hasDerivAt_id t).const_mul (-a)).exp
    have h₂ := ((((hasDerivAt_id t).const_mul a).add_const 1).sub_const (a * T)).div_const (a ^ 2)
    convert h₁.mul h₂ using 1
    simp only [id_eq, mul_one]
    field_simp [ha]
    ring
  have hint : IntervalIntegrable (fun t : ℝ => (T - t) * Real.exp (-a * t)) volume 0 T := by
    apply Continuous.intervalIntegrable
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hderiv t) hint]
  simp only [F, mul_zero, zero_add, Real.exp_zero, one_mul]
  field_simp [ha]
  ring

/-- Math Workspace anchor: h-f3ec6e6c7adc833d. The exponential coherence exposure formula. -/
theorem exponentialGaussianExposure_variance [IsProbabilityMeasure μ]
    {E : ℝ × Ω → ℂ} (hE : Measurable E)
    (hG : ∀ s t, HasGaussianLaw (fun ω => (E (s, ω), E (t, ω))) μ)
    (h₀ : ∀ t, ∫ ω, E (t, ω) ∂μ = 0)
    (hJ : ∀ s t, opticalPseudoCorrelation μ (fun ω => E (s, ω)) (fun ω => E (t, ω)) = 0)
    {I T κ : ℝ} (hI : 0 < I) (hT : 0 < T) (hκ : 0 < κ)
    (hpow : ∀ t, intensity μ (fun ω => E (t, ω)) = I)
    (hK : ∀ s t, cross μ (fun ω => E (s, ω)) (fun ω => E (t, ω)) =
      (I : ℂ) * exponentialExposureDegree κ (t - s)) :
    Var[rectangularExposureIntensity T E; μ] / I ^ 2 =
      2 * (2 * κ * T - 1 + Real.exp (-(2 * κ * T))) / (2 * κ * T) ^ 2 := by
  rw [(rectangularGaussianExposure_variance hE hG h₀ hJ hI hT hpow hK).2.2]
  simp_rw [exponentialExposureDegree_norm_sq]
  have he : (∫ t in (0 : ℝ)..T, (T - t) * Real.exp (-(2 * κ) * |t|)) =
      ∫ t in (0 : ℝ)..T, (T - t) * Real.exp (-(2 * κ) * t) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hT.le] at ht
    change (T - t) * Real.exp (-(2 * κ) * |t|) = (T - t) * Real.exp (-(2 * κ) * t)
    rw [abs_of_nonneg ht.1]
  rw [he, triangular_exponential_integral (mul_pos two_pos hκ).ne']
  rw [neg_mul]
  field_simp [hκ.ne', hT.ne']

private theorem exponentialExposureDegree_mass {κ : ℝ} (hκ : 0 < κ) :
    IntegrableOn (fun τ : ℝ => ‖exponentialExposureDegree κ τ‖ ^ 2) (Ici 0) ∧
      2 * (∫ τ : ℝ in Ici 0, ‖exponentialExposureDegree κ τ‖ ^ 2) = 1 / κ := by
  have hneg : -(2 * κ) < 0 := neg_neg_of_pos (mul_pos two_pos hκ)
  have he : (fun τ : ℝ => ‖exponentialExposureDegree κ τ‖ ^ 2) =ᵐ[(volume : Measure ℝ).restrict (Ici 0)]
      fun τ => Real.exp (-(2 * κ) * τ) := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (s := Ici 0) measurableSet_Ici] with τ hτ
    rw [exponentialExposureDegree_norm_sq, abs_of_nonneg hτ]
  have hi := integrableOn_exp_mul_Ioi hneg 0
  refine ⟨((integrableOn_Ici_iff_integrableOn_Ioi).mpr hi).congr he.symm, ?_⟩
  rw [integral_congr_ae he, integral_Ici_eq_integral_Ioi, integral_exp_mul_Ioi hneg, mul_zero, Real.exp_zero]
  field_simp [hκ.ne']

/-- Math Workspace anchor: h-f3ec6e6c7adc833d. The small- and large-window limits of exponential coherence. -/
theorem exponentialGaussianExposure_limits [IsProbabilityMeasure μ]
    {E : ℝ × Ω → ℂ} (hE : Measurable E)
    (hG : ∀ s t, HasGaussianLaw (fun ω => (E (s, ω), E (t, ω))) μ)
    (h₀ : ∀ t, ∫ ω, E (t, ω) ∂μ = 0)
    (hJ : ∀ s t, opticalPseudoCorrelation μ (fun ω => E (s, ω)) (fun ω => E (t, ω)) = 0)
    {I κ : ℝ} (hI : 0 < I) (hκ : 0 < κ)
    (hpow : ∀ t, intensity μ (fun ω => E (t, ω)) = I)
    (hK : ∀ s t, cross μ (fun ω => E (s, ω)) (fun ω => E (t, ω)) =
      (I : ℂ) * exponentialExposureDegree κ (t - s)) :
    Tendsto (fun T : ℝ => Var[rectangularExposureIntensity T E; μ] / I ^ 2)
        (𝓝[Set.Ioi 0] 0) (𝓝 1) ∧
      Tendsto (fun T : ℝ => T * (Var[rectangularExposureIntensity T E; μ] / I ^ 2))
        atTop (𝓝 (1 / κ)) := by
  have hcont : Continuous (exponentialExposureDegree κ) := by unfold exponentialExposureDegree; fun_prop
  obtain ⟨hInt, hmass⟩ := exponentialExposureDegree_mass hκ
  exact ⟨rectangularGaussianExposure_short hE hG h₀ hJ hI hpow hK hcont.continuousAt,
    by simpa only [hmass] using rectangularGaussianExposure_long hE hG h₀ hJ hI hpow hK hInt⟩

/-- A single random amplitude with a deterministic time phase. -/
def monochromaticExposureField (I ω : ℝ) (Z : Ω → ℂ) (q : ℝ × Ω) : ℂ :=
  (Real.sqrt I : ℂ) * Z q.2 * phase (ω * q.1)

private theorem monochromaticPhase_product (a b : ℝ) :
    conj (phase a) * phase b = phase (b - a) := by
  simp only [phase, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- Math Workspace anchor: h-f3ec6e6c7adc833d. The single-amplitude field satisfies
the Gaussian, centering, and properness hypotheses of the exposure model. -/
theorem monochromaticGaussianExposure_law {Z : Ω → ℂ} (hZ : HasGaussianLaw Z μ)
    (hZm : Measurable Z) (hZ₀ : ∫ p, Z p ∂μ = 0) (hJ : opticalPseudoCorrelation μ Z Z = 0)
    (I ω : ℝ) :
    let E := monochromaticExposureField I ω Z
    Measurable E ∧
      (∀ s t, HasGaussianLaw (fun p => (E (s, p), E (t, p))) μ) ∧
      (∀ t, ∫ p, E (t, p) ∂μ = 0) ∧
      (∀ s t, opticalPseudoCorrelation μ (fun p => E (s, p)) (fun p => E (t, p)) = 0) := by
  let c (t : ℝ) : ℂ := (Real.sqrt I : ℂ) * phase (ω * t)
  have hc (t : ℝ) (p : Ω) : monochromaticExposureField I ω Z (t, p) = c t * Z p := by
    simp only [monochromaticExposureField, c]
    ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold monochromaticExposureField phase
    fun_prop
  · intro s t
    let e := ContinuousLinearMap.id ℝ ℂ
    simpa only [hc, Function.comp_apply, ContinuousLinearMap.prod_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.id_apply, smul_eq_mul] using hZ.map ((c s • e).prod (c t • e))
  · intro t
    simp only [hc]
    calc
      _ = c t * ∫ p, Z p ∂μ := integral_const_mul (c t) Z
      _ = _ := by rw [hZ₀, mul_zero]
  · intro s t
    simp only [opticalPseudoCorrelation, hc]
    calc
      _ = ∫ p, (c s * c t) * (Z p * Z p) ∂μ := by
        congr with p
        ring
      _ = (c s * c t) * opticalPseudoCorrelation μ Z Z := integral_const_mul _ _
      _ = _ := by rw [hJ, mul_zero]

/-- Math Workspace anchor: h-f3ec6e6c7adc833d. One persistent random amplitude cannot be averaged away. -/
theorem monochromaticGaussianExposure_variance {Z : Ω → ℂ} (hZ : HasGaussianLaw Z μ)
    (hZ₀ : ∫ p, Z p ∂μ = 0) (hJ : opticalPseudoCorrelation μ Z Z = 0) (hZ₁ : intensity μ Z = 1)
    {I T : ℝ} (hI : 0 < I) (hT : 0 < T) (ω : ℝ) :
    let E := monochromaticExposureField I ω Z
    (∀ s t, cross μ (fun p => E (s, p)) (fun p => E (t, p)) = (I : ℂ) * phase (ω * (t - s))) ∧
      (∀ p, rectangularExposureIntensity T E p = I * ‖Z p‖ ^ 2) ∧
      Var[rectangularExposureIntensity T E; μ] / I ^ 2 = 1 ∧
      ¬ IntegrableOn (fun τ : ℝ => ‖phase (ω * τ)‖ ^ 2) (Ici 0) := by
  let E := monochromaticExposureField I ω Z
  letI : IsProbabilityMeasure (rectangularExposureMeasure T) := rectangularExposureMeasure_probability hT
  have hCross (s t : ℝ) : cross μ (fun p => E (s, p)) (fun p => E (t, p)) =
      (I : ℂ) * phase (ω * (t - s)) := by
    have he (p : Ω) : conj (E (s, p)) * E (t, p) =
        ((I : ℂ) * phase (ω * (t - s))) * (conj (Z p) * Z p) := by
      simp only [E, monochromaticExposureField, map_mul, Complex.conj_ofReal]
      calc
        _ = ((Real.sqrt I : ℂ) ^ 2) * (conj (phase (ω * s)) * phase (ω * t)) *
            (conj (Z p) * Z p) := by ring
        _ = _ := by
          rw [monochromaticPhase_product, ← Complex.ofReal_pow, Real.sq_sqrt hI.le, mul_sub]
    calc
      _ = ∫ p, ((I : ℂ) * phase (ω * (t - s))) * (conj (Z p) * Z p) ∂μ :=
        integral_congr_ae (Eventually.of_forall he)
      _ = ((I : ℂ) * phase (ω * (t - s))) * cross μ Z Z := integral_const_mul _ _
      _ = _ := by rw [cross_self, hZ₁, Complex.ofReal_one, mul_one]
  have hQ (p : Ω) : rectangularExposureIntensity T E p = I * ‖Z p‖ ^ 2 := by
    simp only [rectangularExposureIntensity, E, monochromaticExposureField, norm_mul, norm_phase,
      mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), mul_pow,
      Real.sq_sqrt hI.le]
    simp
  have hv : Var[rectangularExposureIntensity T E; μ] / I ^ 2 = 1 := by
    rw [funext hQ, variance_const_mul, properGaussianIntensity_variance hZ hZ₀ hJ, hZ₁]
    simp [pow_ne_zero 2 hI.ne']
  have hi : ¬ IntegrableOn (fun τ : ℝ => ‖phase (ω * τ)‖ ^ 2) (Ici 0) := by
    simp only [norm_phase, one_pow]
    norm_num
  exact ⟨hCross, hQ, hv, hi⟩

end MathLibrary.OpticalCoherence
