import MathLibrary.OpticalCoherence.GaussianIntensityExamples
import Mathlib.Probability.Independence.Integration

open MeasureTheory ProbabilityTheory Filter Set
open scoped ProbabilityTheory Topology

noncomputable section
namespace MathLibrary.OpticalCoherence

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- A single centered proper Gaussian mode has intensity variance equal to squared mean. -/
theorem properGaussianIntensity_variance {E : Ω → ℂ} (hE : HasGaussianLaw E μ)
    (hE₀ : ∫ ω, E ω ∂μ = 0) (hJ : opticalPseudoCorrelation μ E E = 0) :
    Var[fun ω => ‖E ω‖ ^ 2; μ] = intensity μ E ^ 2 := by
  have hEE : HasGaussianLaw (fun ω => (E ω, E ω)) μ :=
    hE.map ((ContinuousLinearMap.id ℝ ℂ).prod (ContinuousLinearMap.id ℝ ℂ))
  have hsq := gaussianInstantaneousIntensity_memLp hE
  have he := centeredComplexGaussian_intensity_covariance hEE hE₀ hE₀
  rw [covariance_self hsq.aemeasurable, hJ, cross_self, norm_zero,
    zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (intensity_nonneg E)] at he
  exact he

/-- Math Workspace anchor: h-cd4f9826f3fa0821. Two equal-brightness, uncorrelated Gaussian detectors. -/
theorem equalBrightnessGaussian_uncorrelated {E F : Ω → ℂ}
    (hEF : HasGaussianLaw (fun ω => (E ω, F ω)) μ)
    (hE₀ : ∫ ω, E ω ∂μ = 0) (hF₀ : ∫ ω, F ω ∂μ = 0)
    (hJE : opticalPseudoCorrelation μ E E = 0) (hJF : opticalPseudoCorrelation μ F F = 0)
    (hJ : opticalPseudoCorrelation μ E F = 0) (hK : cross μ E F = 0)
    {I : ℝ} (hI : 0 < I) (hIE : intensity μ E = I) (hIF : intensity μ F = I) :
    let Q : Ω → ℝ := fun ω => ‖E ω‖ ^ 2 + ‖F ω‖ ^ 2
    (∫ ω, Q ω ∂μ) = 2 * I ∧ Var[Q; μ] = 2 * I ^ 2 ∧
      (∫ ω, Q ω ∂μ) ^ 2 / Var[Q; μ] = 2 := by
  letI := hEF.isProbabilityMeasure
  have hE : HasGaussianLaw E μ := hEF.map (ContinuousLinearMap.fst ℝ ℂ ℂ)
  have hF : HasGaussianLaw F μ := hEF.map (ContinuousLinearMap.snd ℝ ℂ ℂ)
  have hE₂ := gaussianInstantaneousIntensity_memLp hE
  have hF₂ := gaussianInstantaneousIntensity_memLp hF
  let Q : Ω → ℝ := fun ω => ‖E ω‖ ^ 2 + ‖F ω‖ ^ 2
  have hm : ∫ ω, Q ω ∂μ = 2 * I := by
    calc
      _ = intensity μ E + intensity μ F :=
        integral_add (hE₂.integrable (by norm_num)) (hF₂.integrable (by norm_num))
      _ = _ := by rw [hIE, hIF]; ring
  have hv : Var[Q; μ] = 2 * I ^ 2 := by
    unfold Q
    rw [variance_fun_add hE₂ hF₂, properGaussianIntensity_variance hE hE₀ hJE,
      properGaussianIntensity_variance hF hF₀ hJF,
      centeredComplexGaussian_intensity_covariance hEF hE₀ hF₀, hK, hJ, hIE, hIF]
    simp only [norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)]
    ring
  exact ⟨hm, hv, by rw [hm, hv]; field_simp [hI.ne']⟩

/-- Math Workspace anchor: h-cd4f9826f3fa0821. Two coherent detectors instead duplicate each intensity sample. -/
theorem equalBrightnessGaussian_fullyCoherent {E : Ω → ℂ} (hE : HasGaussianLaw E μ)
    (hE₀ : ∫ ω, E ω ∂μ = 0) (hJE : opticalPseudoCorrelation μ E E = 0)
    {I : ℝ} (hI : 0 < I) (hIE : intensity μ E = I) (φ : ℝ) :
    let Q : Ω → ℝ := fun ω => ‖E ω‖ ^ 2 + ‖phase φ * E ω‖ ^ 2
    (∫ ω, Q ω ∂μ) = 2 * I ∧ Var[Q; μ] = 4 * I ^ 2 ∧
      (∫ ω, Q ω ∂μ) ^ 2 / Var[Q; μ] = 1 := by
  let Q : Ω → ℝ := fun ω => ‖E ω‖ ^ 2 + ‖phase φ * E ω‖ ^ 2
  have hQ : Q = fun ω => 2 * ‖E ω‖ ^ 2 := by
    funext ω
    simp only [Q, norm_mul, norm_phase, one_mul, two_mul]
  have hm : ∫ ω, Q ω ∂μ = 2 * I := by
    rw [hQ, integral_const_mul]
    exact congrArg (fun x : ℝ => 2 * x) hIE
  have hv : Var[Q; μ] = 4 * I ^ 2 := by
    rw [hQ, variance_const_mul, properGaussianIntensity_variance hE hE₀ hJE, hIE]
    norm_num
  exact ⟨hm, hv, by rw [hm, hv]; field_simp [hI.ne']; norm_num⟩

/-- Math Workspace anchor: h-e28163854a38f25d. Actual mean, variance and effective count of two independent modes. -/
theorem independentStandardGaussian_twoMode_moments {Z₁ Z₂ : Ω → ℂ}
    (hZ₁ : HasGaussianLaw Z₁ μ) (hZ₂ : HasGaussianLaw Z₂ μ) (hInd : IndepFun Z₁ Z₂ μ)
    (hZ₁₀ : ∫ ω, Z₁ ω ∂μ = 0) (hZ₂₀ : ∫ ω, Z₂ ω ∂μ = 0)
    (hJ₁ : opticalPseudoCorrelation μ Z₁ Z₁ = 0) (hJ₂ : opticalPseudoCorrelation μ Z₂ Z₂ = 0)
    (hI₁ : intensity μ Z₁ = 1) (hI₂ : intensity μ Z₂ = 1) (a b : ℝ) :
    let Q : Ω → ℝ := fun ω => a * ‖Z₁ ω‖ ^ 2 + b * ‖Z₂ ω‖ ^ 2
    (∫ ω, Q ω ∂μ) = a + b ∧ Var[Q; μ] = a ^ 2 + b ^ 2 ∧
      (∫ ω, Q ω ∂μ) ^ 2 / Var[Q; μ] = (a + b) ^ 2 / (a ^ 2 + b ^ 2) := by
  letI := hZ₁.isProbabilityMeasure
  let X : Ω → ℝ := fun ω => a * ‖Z₁ ω‖ ^ 2
  let Y : Ω → ℝ := fun ω => b * ‖Z₂ ω‖ ^ 2
  let Q : Ω → ℝ := fun ω => X ω + Y ω
  have hmX : ∫ ω, X ω ∂μ = a := (integral_const_mul a _).trans (by rw [show
    (∫ ω, ‖Z₁ ω‖ ^ 2 ∂μ) = 1 from hI₁, mul_one])
  have hmY : ∫ ω, Y ω ∂μ = b := (integral_const_mul b _).trans (by rw [show
    (∫ ω, ‖Z₂ ω‖ ^ 2 ∂μ) = 1 from hI₂, mul_one])
  have hX : MemLp X 2 μ := (gaussianInstantaneousIntensity_memLp hZ₁).const_smul a
  have hY : MemLp Y 2 μ := (gaussianInstantaneousIntensity_memLp hZ₂).const_smul b
  have hi : IndepFun X Y μ :=
    hInd.comp (φ := fun z : ℂ => a * ‖z‖ ^ 2) (ψ := fun z : ℂ => b * ‖z‖ ^ 2) (by fun_prop) (by fun_prop)
  have hmean : ∫ ω, Q ω ∂μ = a + b := by
    unfold Q
    rw [integral_add (hX.integrable (by norm_num)) (hY.integrable (by norm_num)), hmX, hmY]
  have hvar : Var[Q; μ] = a ^ 2 + b ^ 2 := by
    unfold Q
    rw [hi.variance_fun_add hX hY]
    unfold X Y
    rw [variance_const_mul, variance_const_mul, properGaussianIntensity_variance hZ₁ hZ₁₀ hJ₁,
      properGaussianIntensity_variance hZ₂ hZ₂₀ hJ₂, hI₁, hI₂]
    norm_num
  exact ⟨hmean, hvar, by rw [hmean, hvar]⟩

/-- Math Workspace anchor: h-e28163854a38f25d. The minimum relative variance at a fixed positive total. -/
theorem independentGaussian_twoMode_minimum {a b : ℝ} (h : 0 < a + b) :
    1 / 2 ≤ (a ^ 2 + b ^ 2) / (a + b) ^ 2 ∧
      ((a ^ 2 + b ^ 2) / (a + b) ^ 2 = 1 / 2 ↔ a = b) := by
  have hsq : 0 < (a + b) ^ 2 := pow_pos h _
  constructor
  · apply (le_div_iff₀ hsq).mpr
    nlinarith only [sq_nonneg (a - b)]
  · rw [div_eq_iff hsq.ne']
    constructor
    · intro he
      have hs : (a - b) ^ 2 = 0 := by nlinarith only [he]
      linarith [pow_eq_zero_iff (by decide : (2 : ℕ) ≠ 0) |>.mp hs]
    · intro he
      rw [he]
      ring

theorem independentGaussian_twoMode_minimum_attained {L : ℝ} (hL : 0 < L) :
    ((L / 2) ^ 2 + (L / 2) ^ 2) / (L / 2 + L / 2) ^ 2 = 1 / 2 :=
  (independentGaussian_twoMode_minimum (by linarith : 0 < L / 2 + L / 2)).2.mpr rfl

/-- Math Workspace anchor: h-e28163854a38f25d. Limits with one weight going to zero and fixed total. -/
theorem independentGaussian_twoMode_vanishing_weight {L : ℝ} (hL : 0 < L) :
    Tendsto (fun a : ℝ => ((L - a) ^ 2 + a ^ 2) / L ^ 2) (𝓝[Set.Ioi 0] 0) (𝓝 1) ∧
      Tendsto (fun a : ℝ => L ^ 2 / ((L - a) ^ 2 + a ^ 2)) (𝓝[Set.Ioi 0] 0) (𝓝 1) := by
  have hnum : ContinuousAt (fun a : ℝ => (L - a) ^ 2 + a ^ 2) 0 := by fun_prop
  have hconst : ContinuousAt (fun _ : ℝ => L ^ 2) 0 := continuousAt_const
  have hne : L ^ 2 ≠ 0 := pow_ne_zero 2 hL.ne'
  have hne' : (L - 0) ^ 2 + (0 : ℝ) ^ 2 ≠ 0 := by simpa using hne
  refine ⟨?_, ?_⟩
  · simpa [hne] using ((hnum.div hconst hne).tendsto.mono_left nhdsWithin_le_nhds :
      Tendsto (fun a : ℝ => ((L - a) ^ 2 + a ^ 2) / L ^ 2) (𝓝[Set.Ioi 0] 0)
        (𝓝 (((L - 0) ^ 2 + (0 : ℝ) ^ 2) / L ^ 2)))
  · simpa [hne] using ((hconst.div hnum hne').tendsto.mono_left nhdsWithin_le_nhds :
      Tendsto (fun a : ℝ => L ^ 2 / ((L - a) ^ 2 + a ^ 2)) (𝓝[Set.Ioi 0] 0)
        (𝓝 (L ^ 2 / ((L - 0) ^ 2 + (0 : ℝ) ^ 2))))

end MathLibrary.OpticalCoherence
