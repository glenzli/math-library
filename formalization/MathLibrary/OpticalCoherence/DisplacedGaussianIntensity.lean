import MathLibrary.OpticalCoherence.GaussianIntensityMoments

open MeasureTheory ProbabilityTheory Filter
open scoped ComplexConjugate ProbabilityTheory

noncomputable section
namespace MathLibrary.OpticalCoherence

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

private theorem centeredComplexGaussian_reflected_law {Z : Ω → ℂ × ℂ}
    (hZ : HasGaussianLaw Z μ) (hZ₀ : ∫ ω, Z ω ∂μ = 0) :
    μ.map (fun ω => -Z ω) = μ.map Z := by
  have hn : HasGaussianLaw (fun ω => -Z ω) μ :=
    hZ.map (-ContinuousLinearMap.id ℝ (ℂ × ℂ))
  letI := hZ.isGaussian_map
  letI := hn.isGaussian_map
  apply Measure.ext_of_charFunDual
  funext L
  rw [hn.charFunDual_map_eq_fun L, hZ.charFunDual_map_eq_fun L]
  have hL₀ : ∫ ω, L (Z ω) ∂μ = 0 :=
    (L.integral_comp_comm hZ.integrable).trans ((congrArg L hZ₀).trans (map_zero L))
  simp only [map_neg, integral_neg, hL₀, neg_zero, variance_fun_neg]

private theorem centeredComplexGaussian_odd_expectation {Z : Ω → ℂ × ℂ}
    (hZ : HasGaussianLaw Z μ) (hZ₀ : ∫ ω, Z ω ∂μ = 0) {f : ℂ × ℂ → ℝ}
    (hf : Continuous f) (ho : ∀ z, f (-z) = -f z) :
    ∫ ω, f (Z ω) ∂μ = 0 := by
  have hh := centeredComplexGaussian_reflected_law hZ hZ₀
  have hs : (∫ ω, f (Z ω) ∂μ) = -(∫ ω, f (Z ω) ∂μ) := by
    calc
      _ = ∫ z, f z ∂μ.map Z := (integral_map hZ.aemeasurable hf.aestronglyMeasurable).symm
      _ = ∫ z, f z ∂μ.map (fun ω => -Z ω) := by rw [hh]
      _ = ∫ ω, f (-Z ω) ∂μ := integral_map hZ.aemeasurable.neg hf.aestronglyMeasurable
      _ = _ := by simp only [ho, integral_neg]
  linarith

private def linearIntensityTerm (a z : ℂ) : ℝ := 2 * (conj a * z).re

private theorem linearIntensityTerm_continuous (a : ℂ) : Continuous (linearIntensityTerm a) := by
  unfold linearIntensityTerm
  fun_prop

private theorem linearIntensityTerm_neg (a z : ℂ) : linearIntensityTerm a (-z) = -linearIntensityTerm a z := by
  simp only [linearIntensityTerm, mul_neg, Complex.neg_re]

private theorem linearIntensityTerm_memLp (a : ℂ) {E : Ω → ℂ} (hE : MemLp E 2 μ) :
    MemLp (fun ω => linearIntensityTerm a (E ω)) 2 μ := by
  let L : ℂ →L[ℝ] ℝ := (2 : ℝ) • (Complex.reCLM.comp (conj a • ContinuousLinearMap.id ℝ ℂ))
  exact hE.continuousLinearMap_comp L

private theorem displaced_intensity_value (a z : ℂ) :
    ‖a + z‖ ^ 2 = (‖z‖ ^ 2 + linearIntensityTerm a z) + ‖a‖ ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_add, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
  have h : (a * conj z).re = (conj a * z).re := by
    simpa only [map_mul, starRingEnd_self_apply] using (Complex.conj_re (a * conj z)).symm
  rw [h, linearIntensityTerm]
  ring

private theorem linearIntensityTerm_product (a b x y : ℂ) :
    ((linearIntensityTerm a x * linearIntensityTerm b y : ℝ) : ℂ) =
      ((a * conj b) * (conj x * y) + conj ((a * conj b) * (conj x * y))) +
      ((conj a * conj b) * (x * y) + conj ((conj a * conj b) * (x * y))) := by
  have h (a z : ℂ) : (linearIntensityTerm a z : ℂ) = conj a * z + conj (conj a * z) :=
    (Complex.add_conj (conj a * z)).symm
  rw [Complex.ofReal_mul, h a x, h b y]
  simp only [map_mul, starRingEnd_self_apply]
  ring

private theorem linearIntensityTerm_inner {E F : Ω → ℂ} (a b : ℂ)
    (hE : MemLp E 2 μ) (hF : MemLp F 2 μ) (hJ : opticalPseudoCorrelation μ E F = 0) :
    (∫ ω, linearIntensityTerm a (E ω) * linearIntensityTerm b (F ω) ∂μ) =
      2 * (a * conj b * cross μ E F).re := by
  let t : Ω → ℂ := fun ω => (a * conj b) * (conj (E ω) * F ω)
  let r : Ω → ℂ := fun ω => (conj a * conj b) * (E ω * F ω)
  have ht : Integrable t μ := (cross_integrable hE hF).const_mul _
  have hr : Integrable r μ := (hE.integrable_mul hF).const_mul _
  have htc : Integrable (fun ω => conj (t ω)) μ := Complex.conjCLE.integrable_comp_iff.mpr ht
  have hrc : Integrable (fun ω => conj (r ω)) μ := Complex.conjCLE.integrable_comp_iff.mpr hr
  have hT : ∫ ω, t ω ∂μ = a * conj b * cross μ E F := integral_const_mul _ _
  have hR : ∫ ω, r ω ∂μ = 0 :=
    (integral_const_mul (conj a * conj b) (fun ω => E ω * F ω)).trans
      ((congrArg (fun z : ℂ => (conj a * conj b) * z) hJ).trans (mul_zero _))
  apply Complex.ofReal_injective
  calc
    _ = ∫ ω, ((linearIntensityTerm a (E ω) * linearIntensityTerm b (F ω) : ℝ) : ℂ) ∂μ :=
      integral_complex_ofReal.symm
    _ = ∫ ω, (t ω + conj (t ω)) + (r ω + conj (r ω)) ∂μ :=
      integral_congr_ae (Eventually.of_forall fun ω => linearIntensityTerm_product a b (E ω) (F ω))
    _ = (∫ ω, t ω + conj (t ω) ∂μ) + ∫ ω, r ω + conj (r ω) ∂μ :=
      integral_add (ht.add htc) (hr.add hrc)
    _ = ((∫ ω, t ω ∂μ) + conj (∫ ω, t ω ∂μ)) +
        ((∫ ω, r ω ∂μ) + conj (∫ ω, r ω ∂μ)) :=
      congrArg₂ (· + ·) ((integral_add ht htc).trans (congrArg (fun z : ℂ => (∫ ω, t ω ∂μ) + z) integral_conj))
        ((integral_add hr hrc).trans (congrArg (fun z : ℂ => (∫ ω, r ω ∂μ) + z) integral_conj))
    _ = _ := by rw [hT, hR, map_zero, zero_add, add_zero, Complex.add_conj]

/-- Math Workspace anchor: h-665af00c1ba72199. Adding stable amplitudes introduces the signed covariance term. -/
theorem displacedProperGaussian_intensity_covariance {E F : Ω → ℂ}
    (hEF : HasGaussianLaw (fun ω => (E ω, F ω)) μ)
    (hE₀ : ∫ ω, E ω ∂μ = 0) (hF₀ : ∫ ω, F ω ∂μ = 0)
    (hJ : opticalPseudoCorrelation μ E F = 0) (a b : ℂ) :
    cov[(fun ω => ‖a + E ω‖ ^ 2), (fun ω => ‖b + F ω‖ ^ 2); μ] =
      ‖cross μ E F‖ ^ 2 + 2 * (a * conj b * cross μ E F).re := by
  letI := hEF.isProbabilityMeasure
  let Q : Ω → ℂ × ℂ := fun ω => (E ω, F ω)
  let X : Ω → ℝ := fun ω => ‖E ω‖ ^ 2
  let Y : Ω → ℝ := fun ω => ‖F ω‖ ^ 2
  let U : Ω → ℝ := fun ω => linearIntensityTerm a (E ω)
  let V : Ω → ℝ := fun ω => linearIntensityTerm b (F ω)
  have hE : HasGaussianLaw E μ := hEF.map (ContinuousLinearMap.fst ℝ ℂ ℂ)
  have hF : HasGaussianLaw F μ := hEF.map (ContinuousLinearMap.snd ℝ ℂ ℂ)
  have hh : ∫ ω, Q ω ∂μ = 0 := by
    apply Prod.ext
    · exact ((ContinuousLinearMap.fst ℝ ℂ ℂ).integral_comp_comm hEF.integrable).symm.trans hE₀
    · exact ((ContinuousLinearMap.snd ℝ ℂ ℂ).integral_comp_comm hEF.integrable).symm.trans hF₀
  have hu₀ : ∫ ω, U ω ∂μ = 0 :=
    centeredComplexGaussian_odd_expectation hEF hh
      ((linearIntensityTerm_continuous a).comp continuous_fst) fun z =>
        linearIntensityTerm_neg a z.1
  have hv₀ : ∫ ω, V ω ∂μ = 0 :=
    centeredComplexGaussian_odd_expectation hEF hh
      ((linearIntensityTerm_continuous b).comp continuous_snd) fun z =>
        linearIntensityTerm_neg b z.2
  have hxv : ∫ ω, X ω * V ω ∂μ = 0 := by
    apply centeredComplexGaussian_odd_expectation hEF hh
      ((continuous_norm.comp continuous_fst).pow 2 |>.mul
        ((linearIntensityTerm_continuous b).comp continuous_snd))
    intro z
    change ‖-z.1‖ ^ 2 * linearIntensityTerm b (-z.2) = -(‖z.1‖ ^ 2 * linearIntensityTerm b z.2)
    rw [norm_neg, linearIntensityTerm_neg, mul_neg]
  have huy : ∫ ω, U ω * Y ω ∂μ = 0 := by
    apply centeredComplexGaussian_odd_expectation hEF hh
      (((linearIntensityTerm_continuous a).comp continuous_fst).mul
        ((continuous_norm.comp continuous_snd).pow 2))
    intro z
    change linearIntensityTerm a (-z.1) * ‖-z.2‖ ^ 2 = -(linearIntensityTerm a z.1 * ‖z.2‖ ^ 2)
    rw [norm_neg, linearIntensityTerm_neg, neg_mul]
  have hX : MemLp X 2 μ := gaussianInstantaneousIntensity_memLp hE
  have hY : MemLp Y 2 μ := gaussianInstantaneousIntensity_memLp hF
  have hU : MemLp U 2 μ := linearIntensityTerm_memLp a hE.memLp_two
  have hV : MemLp V 2 μ := linearIntensityTerm_memLp b hF.memLp_two
  have hxvCov : cov[X, V; μ] = 0 := by
    rw [covariance_eq_sub hX hV]
    change (∫ ω, X ω * V ω ∂μ) - (∫ ω, X ω ∂μ) * ∫ ω, V ω ∂μ = 0
    rw [hxv, hv₀, mul_zero, sub_zero]
  have huyCov : cov[U, Y; μ] = 0 := by
    rw [covariance_eq_sub hU hY]
    change (∫ ω, U ω * Y ω ∂μ) - (∫ ω, U ω ∂μ) * ∫ ω, Y ω ∂μ = 0
    rw [huy, hu₀, zero_mul, sub_zero]
  have hUV : cov[U, V; μ] = 2 * (a * conj b * cross μ E F).re := by
    rw [covariance_eq_sub hU hV]
    change (∫ ω, U ω * V ω ∂μ) - (∫ ω, U ω ∂μ) * ∫ ω, V ω ∂μ = _
    rw [hu₀, zero_mul, sub_zero]
    exact linearIntensityTerm_inner a b hE.memLp_two hF.memLp_two hJ
  have hXY : cov[X, Y; μ] = ‖cross μ E F‖ ^ 2 := by
    have hc := centeredComplexGaussian_intensity_covariance hEF hE₀ hF₀
    rw [hJ] at hc
    simpa only [X, Y, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero] using hc
  simp only [displaced_intensity_value]
  change cov[(fun ω => (X + U) ω + ‖a‖ ^ 2), (fun ω => (Y + V) ω + ‖b‖ ^ 2); μ] = _
  rw [covariance_add_const_left ((hX.add hU).integrable (by norm_num)),
    covariance_add_const_right ((hY.add hV).integrable (by norm_num)),
    covariance_add_left hX hU (hY.add hV), covariance_add_right hX hY hV, covariance_add_right hU hY hV,
    hXY, hxvCov, huyCov, hUV]
  ring

/-- Math Workspace anchor: h-665af00c1ba72199. Opposite unit displacements give covariance minus one. -/
theorem displacedProperGaussian_negativeExample {Z : Ω → ℂ} (hZ : HasGaussianLaw Z μ)
    (hZ₀ : ∫ ω, Z ω ∂μ = 0) (hJ : opticalPseudoCorrelation μ Z Z = 0) (hI : intensity μ Z = 1) :
    cov[(fun ω => ‖1 + Z ω‖ ^ 2), (fun ω => ‖-1 + Z ω‖ ^ 2); μ] = -1 := by
  have hZZ : HasGaussianLaw (fun ω => (Z ω, Z ω)) μ :=
    hZ.map ((ContinuousLinearMap.id ℝ ℂ).prod (ContinuousLinearMap.id ℝ ℂ))
  rw [displacedProperGaussian_intensity_covariance hZZ hZ₀ hZ₀ hJ, cross_self, hI]
  norm_num

end MathLibrary.OpticalCoherence
