import MathLibrary.OpticalCoherence.FirstOrder
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic

open MeasureTheory ProbabilityTheory Filter
open scoped ComplexConjugate ProbabilityTheory

noncomputable section
namespace MathLibrary.OpticalCoherence

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

private theorem centeredGaussianMgf_fourthDerivative (v : ℝ) :
    iteratedDeriv 4 (fun t : ℝ => Real.exp (v * t ^ 2 / 2)) 0 = 3 * v ^ 2 := by
  let f : ℝ → ℝ := fun t => Real.exp (v * t ^ 2 / 2)
  let p₁ : ℝ → ℝ := fun t => v * t
  let p₂ : ℝ → ℝ := fun t => v + v ^ 2 * t ^ 2
  let p₃ : ℝ → ℝ := fun t => 3 * v ^ 2 * t + v ^ 3 * t ^ 3
  have hp₁ (t : ℝ) : HasDerivAt p₁ v t := by
    simpa only [mul_one] using (hasDerivAt_id t).const_mul v
  have hp₂ (t : ℝ) : HasDerivAt p₂ (v ^ 2 * (2 * t)) t := by
    simpa only [Nat.cast_ofNat, show (2 - 1 : ℕ) = 1 by decide, pow_one, mul_one] using
      (((hasDerivAt_id t).pow 2).const_mul (v ^ 2)).const_add v
  have hp₃ : HasDerivAt p₃ (3 * v ^ 2) 0 := by
    simpa [p₃] using (((hasDerivAt_id (0 : ℝ)).const_mul (3 * v ^ 2)).add
      (((hasDerivAt_id (0 : ℝ)).pow 3).const_mul (v ^ 3)))
  have hf (t : ℝ) : HasDerivAt f (p₁ t * f t) t := by
    convert ((((hasDerivAt_id t).pow 2).const_mul v).div_const 2).exp using 1
    dsimp [p₁, f]
    ring
  have h₁ : deriv f = fun t => p₁ t * f t := funext fun t => (hf t).deriv
  have h₂ : deriv (fun t => p₁ t * f t) = fun t => p₂ t * f t := by
    funext t
    change deriv (p₁ * f) t = _
    rw [((hp₁ t).mul (hf t)).deriv]
    dsimp [p₁, p₂]
    ring
  have h₃ : deriv (fun t => p₂ t * f t) = fun t => p₃ t * f t := by
    funext t
    change deriv (p₂ * f) t = _
    rw [((hp₂ t).mul (hf t)).deriv]
    dsimp [p₁, p₂, p₃]
    ring
  change iteratedDeriv 4 f 0 = _
  rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_succ,
    iteratedDeriv_zero, h₁, h₂, h₃]
  change deriv (p₃ * f) 0 = _
  rw [(hp₃.mul (hf 0)).deriv]
  simp [f, p₁, p₃]

private theorem gaussianRealLaw_map {X : Ω → ℝ} (hX : HasGaussianLaw X μ) :
    μ.map X = gaussianReal (∫ ω, X ω ∂μ) (Var[X; μ]).toNNReal := by
  have h := hX.isGaussian_map.eq_gaussianReal (μ.map X)
  rw [integral_map hX.aemeasurable aestronglyMeasurable_id,
    variance_map aemeasurable_id hX.aemeasurable] at h
  exact h

private theorem gaussianRealLaw_interior {X : Ω → ℝ} (hX : HasGaussianLaw X μ) :
    (0 : ℝ) ∈ interior (integrableExpSet X μ) := by
  letI := hX.isProbabilityMeasure
  have hs : integrableExpSet X μ = Set.univ := Set.eq_univ_of_forall fun t => by
    change Integrable (fun ω => Real.exp (t * X ω)) μ
    exact (mgf_pos_iff (X := X) (t := t)).mp
      (by rw [mgf_gaussianReal (gaussianRealLaw_map hX)]; positivity)
  rw [hs, interior_univ]
  exact Set.mem_univ _

/-- The fourth moment of a centered real Gaussian, including variance zero. -/
theorem centeredGaussian_fourthMoment {X : Ω → ℝ} (hX : HasGaussianLaw X μ)
    (hX₀ : ∫ ω, X ω ∂μ = 0) :
    (∫ ω, X ω ^ 4 ∂μ) = 3 * Var[X; μ] ^ 2 := by
  have hmgf : mgf X μ = fun t => Real.exp (Var[X; μ] * t ^ 2 / 2) := by
    funext t
    rw [mgf_gaussianReal (gaussianRealLaw_map hX), hX₀, zero_mul, zero_add,
      Real.coe_toNNReal _ (variance_nonneg X μ)]
  calc
    _ = iteratedDeriv 4 (mgf X μ) 0 := (iteratedDeriv_mgf_zero (gaussianRealLaw_interior hX) 4).symm
    _ = _ := by rw [hmgf, centeredGaussianMgf_fourthDerivative]

private theorem gaussianRealLaw_power_integrable {X : Ω → ℝ} (hX : HasGaussianLaw X μ) (k : ℕ) :
    Integrable (fun ω => X ω ^ k) μ :=
  integrable_pow_of_mem_interior_integrableExpSet (gaussianRealLaw_interior hX) k

private theorem gaussianRealLaw_squared_memLp {X : Ω → ℝ} (hX : HasGaussianLaw X μ) :
    MemLp (fun ω => X ω ^ 2) 2 μ := by
  refine (memLp_two_iff_integrable_sq (hX.memLp_two.1.pow 2)).mpr ?_
  change Integrable (fun ω => (X ω ^ 2) ^ 2) μ
  simp only [← pow_mul]
  exact gaussianRealLaw_power_integrable hX 4

private theorem centeredGaussian_real_square_moment {X : Ω → ℝ} (hX : HasGaussianLaw X μ)
    (hX₀ : ∫ ω, X ω ∂μ = 0) :
    Var[X; μ] = ∫ ω, X ω ^ 2 ∂μ := by
  rw [variance_eq_integral hX.aemeasurable, hX₀]
  simp

/-- A mixed fourth moment of an arbitrary centered real Gaussian pair. -/
theorem centeredGaussian_squared_pair_moment {X Y : Ω → ℝ}
    (hXY : HasGaussianLaw (fun ω => (X ω, Y ω)) μ)
    (hX₀ : ∫ ω, X ω ∂μ = 0) (hY₀ : ∫ ω, Y ω ∂μ = 0) :
    (∫ ω, X ω ^ 2 * Y ω ^ 2 ∂μ) =
      (∫ ω, X ω ^ 2 ∂μ) * (∫ ω, Y ω ^ 2 ∂μ) + 2 * (∫ ω, X ω * Y ω ∂μ) ^ 2 := by
  letI := hXY.isProbabilityMeasure
  let L := ContinuousLinearMap.fst ℝ ℝ ℝ
  let R := ContinuousLinearMap.snd ℝ ℝ ℝ
  have hX : HasGaussianLaw X μ := hXY.map L
  have hY : HasGaussianLaw Y μ := hXY.map R
  have hp : HasGaussianLaw (fun ω => X ω + Y ω) μ := hXY.map (L + R)
  have hm : HasGaussianLaw (fun ω => X ω - Y ω) μ := hXY.map (L - R)
  have hp₀ : ∫ ω, (X ω + Y ω) ∂μ = 0 := by rw [integral_add hX.integrable hY.integrable, hX₀, hY₀, add_zero]
  have hm₀ : ∫ ω, (X ω - Y ω) ∂μ = 0 := by rw [integral_sub hX.integrable hY.integrable, hX₀, hY₀, sub_zero]
  have hM : Integrable (fun ω => X ω ^ 2 * Y ω ^ 2) μ :=
    (gaussianRealLaw_squared_memLp hX).integrable_mul (gaussianRealLaw_squared_memLp hY)
  have hA := gaussianRealLaw_power_integrable hX 4
  have hB := gaussianRealLaw_power_integrable hY 4
  have hsum :
      (∫ ω, (X ω + Y ω) ^ 4 ∂μ) + (∫ ω, (X ω - Y ω) ^ 4 ∂μ) =
        2 * (∫ ω, X ω ^ 4 ∂μ) + 12 * (∫ ω, X ω ^ 2 * Y ω ^ 2 ∂μ) + 2 * (∫ ω, Y ω ^ 4 ∂μ) := by
    calc
      _ = ∫ ω, ((X ω + Y ω) ^ 4 + (X ω - Y ω) ^ 4) ∂μ :=
        (integral_add (gaussianRealLaw_power_integrable hp 4) (gaussianRealLaw_power_integrable hm 4)).symm
      _ = ∫ ω, (2 * X ω ^ 4 + 12 * (X ω ^ 2 * Y ω ^ 2) + 2 * Y ω ^ 4) ∂μ := by
        congr with ω
        ring
      _ = (∫ ω, (2 * X ω ^ 4 + 12 * (X ω ^ 2 * Y ω ^ 2)) ∂μ) + ∫ ω, 2 * Y ω ^ 4 ∂μ :=
        integral_add ((hA.const_mul 2).add (hM.const_mul 12)) (hB.const_mul 2)
      _ = ((∫ ω, 2 * X ω ^ 4 ∂μ) + ∫ ω, 12 * (X ω ^ 2 * Y ω ^ 2) ∂μ) +
          ∫ ω, 2 * Y ω ^ 4 ∂μ :=
        congrArg (· + _) (integral_add (hA.const_mul 2) (hM.const_mul 12))
      _ = _ :=
        congrArg₂ (· + ·) (congrArg₂ (· + ·) (integral_const_mul 2 _) (integral_const_mul 12 _))
          (integral_const_mul 2 _)
  have hcov : cov[X, Y; μ] = ∫ ω, X ω * Y ω ∂μ := by
    unfold ProbabilityTheory.covariance
    rw [hX₀, hY₀]
    simp
  rw [centeredGaussian_fourthMoment hp hp₀, centeredGaussian_fourthMoment hm hm₀,
    centeredGaussian_fourthMoment hX hX₀, centeredGaussian_fourthMoment hY hY₀,
    variance_fun_add hX.memLp_two hY.memLp_two, variance_fun_sub hX.memLp_two hY.memLp_two, hcov,
    centeredGaussian_real_square_moment hX hX₀, centeredGaussian_real_square_moment hY hY₀] at hsum
  nlinarith only [hsum]


private theorem centeredGaussian_squared_pair_covariance {X Y : Ω → ℝ}
    (hXY : HasGaussianLaw (fun ω => (X ω, Y ω)) μ)
    (hX₀ : ∫ ω, X ω ∂μ = 0) (hY₀ : ∫ ω, Y ω ∂μ = 0) :
    cov[(fun ω => X ω ^ 2), (fun ω => Y ω ^ 2); μ] = 2 * (∫ ω, X ω * Y ω ∂μ) ^ 2 := by
  letI := hXY.isProbabilityMeasure
  have hX : HasGaussianLaw X μ := hXY.map (ContinuousLinearMap.fst ℝ ℝ ℝ)
  have hY : HasGaussianLaw Y μ := hXY.map (ContinuousLinearMap.snd ℝ ℝ ℝ)
  rw [covariance_eq_sub (gaussianRealLaw_squared_memLp hX) (gaussianRealLaw_squared_memLp hY)]
  have hv := centeredGaussian_squared_pair_moment hXY hX₀ hY₀
  change (∫ ω, X ω ^ 2 * Y ω ^ 2 ∂μ) - (∫ ω, X ω ^ 2 ∂μ) * (∫ ω, Y ω ^ 2 ∂μ) = _
  rw [hv]
  ring

/-- The unconjugated second moment of two complex amplitudes. -/
def opticalPseudoCorrelation (μ : Measure Ω) (E F : Ω → ℂ) : ℂ :=
  ∫ ω, E ω * F ω ∂μ

private theorem complex_intensity_components (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  ring

theorem gaussianInstantaneousIntensity_memLp {E : Ω → ℂ} (hE : HasGaussianLaw E μ) :
    MemLp (fun ω => ‖E ω‖ ^ 2) 2 μ := by
  have hr : HasGaussianLaw (fun ω => (E ω).re) μ := hE.map Complex.reCLM
  have hi : HasGaussianLaw (fun ω => (E ω).im) μ := hE.map Complex.imCLM
  simpa only [complex_intensity_components] using
    (gaussianRealLaw_squared_memLp hr).add (gaussianRealLaw_squared_memLp hi)

/-- Math Workspace anchor: h-89d234c6c060d2a4. The intensity covariance includes both complex moments. -/
theorem centeredComplexGaussian_intensity_covariance {E F : Ω → ℂ}
    (hEF : HasGaussianLaw (fun ω => (E ω, F ω)) μ)
    (hE₀ : ∫ ω, E ω ∂μ = 0) (hF₀ : ∫ ω, F ω ∂μ = 0) :
    cov[(fun ω => ‖E ω‖ ^ 2), (fun ω => ‖F ω‖ ^ 2); μ] =
      ‖cross μ E F‖ ^ 2 + ‖opticalPseudoCorrelation μ E F‖ ^ 2 := by
  letI := hEF.isProbabilityMeasure
  let P := ContinuousLinearMap.fst ℝ ℂ ℂ
  let Q := ContinuousLinearMap.snd ℝ ℂ ℂ
  let eRe := Complex.reCLM.comp P
  let eIm := Complex.imCLM.comp P
  let fRe := Complex.reCLM.comp Q
  let fIm := Complex.imCLM.comp Q
  let x : Ω → ℝ := fun ω => (E ω).re
  let y : Ω → ℝ := fun ω => (E ω).im
  let u : Ω → ℝ := fun ω => (F ω).re
  let v : Ω → ℝ := fun ω => (F ω).im
  have hE : HasGaussianLaw E μ := hEF.map P
  have hF : HasGaussianLaw F μ := hEF.map Q
  have hx : HasGaussianLaw x μ := hEF.map eRe
  have hy : HasGaussianLaw y μ := hEF.map eIm
  have hu : HasGaussianLaw u μ := hEF.map fRe
  have hv : HasGaussianLaw v μ := hEF.map fIm
  have hx₀ : ∫ ω, x ω ∂μ = 0 :=
    (Complex.reCLM.integral_comp_comm hE.integrable).trans (by simp [hE₀])
  have hy₀ : ∫ ω, y ω ∂μ = 0 :=
    (Complex.imCLM.integral_comp_comm hE.integrable).trans (by simp [hE₀])
  have hu₀ : ∫ ω, u ω ∂μ = 0 :=
    (Complex.reCLM.integral_comp_comm hF.integrable).trans (by simp [hF₀])
  have hv₀ : ∫ ω, v ω ∂μ = 0 :=
    (Complex.imCLM.integral_comp_comm hF.integrable).trans (by simp [hF₀])
  have hxu : HasGaussianLaw (fun ω => (x ω, u ω)) μ := hEF.map (eRe.prod fRe)
  have hxv : HasGaussianLaw (fun ω => (x ω, v ω)) μ := hEF.map (eRe.prod fIm)
  have hyu : HasGaussianLaw (fun ω => (y ω, u ω)) μ := hEF.map (eIm.prod fRe)
  have hyv : HasGaussianLaw (fun ω => (y ω, v ω)) μ := hEF.map (eIm.prod fIm)
  have hK := cross_integrable hE.memLp_two hF.memLp_two
  have hJ : Integrable (fun ω => E ω * F ω) μ := hE.memLp_two.integrable_mul hF.memLp_two
  have i₁ : Integrable (fun ω => x ω * u ω) μ := hx.memLp_two.integrable_mul hu.memLp_two
  have i₂ : Integrable (fun ω => x ω * v ω) μ := hx.memLp_two.integrable_mul hv.memLp_two
  have i₃ : Integrable (fun ω => y ω * u ω) μ := hy.memLp_two.integrable_mul hu.memLp_two
  have i₄ : Integrable (fun ω => y ω * v ω) μ := hy.memLp_two.integrable_mul hv.memLp_two
  have hKr : (cross μ E F).re = (∫ ω, x ω * u ω ∂μ) + ∫ ω, y ω * v ω ∂μ := by
    calc
      _ = ∫ ω, (conj (E ω) * F ω).re ∂μ := (Complex.reCLM.integral_comp_comm hK).symm
      _ = _ := by
        simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, neg_mul, sub_neg_eq_add]
        exact integral_add i₁ i₄
  have hKi : (cross μ E F).im = (∫ ω, x ω * v ω ∂μ) - ∫ ω, y ω * u ω ∂μ := by
    calc
      _ = ∫ ω, (conj (E ω) * F ω).im ∂μ := (Complex.imCLM.integral_comp_comm hK).symm
      _ = _ := by
        simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im, neg_mul, ← sub_eq_add_neg]
        exact integral_sub i₂ i₃
  have hJr : (opticalPseudoCorrelation μ E F).re = (∫ ω, x ω * u ω ∂μ) - ∫ ω, y ω * v ω ∂μ := by
    calc
      _ = ∫ ω, (E ω * F ω).re ∂μ := (Complex.reCLM.integral_comp_comm hJ).symm
      _ = _ := by
        simp only [Complex.mul_re]
        exact integral_sub i₁ i₄
  have hJi : (opticalPseudoCorrelation μ E F).im = (∫ ω, x ω * v ω ∂μ) + ∫ ω, y ω * u ω ∂μ := by
    calc
      _ = ∫ ω, (E ω * F ω).im ∂μ := (Complex.imCLM.integral_comp_comm hJ).symm
      _ = _ := by
        simp only [Complex.mul_im]
        exact integral_add i₂ i₃
  have he : (fun ω => ‖E ω‖ ^ 2) = (fun ω => x ω ^ 2) + (fun ω => y ω ^ 2) :=
    funext fun ω => complex_intensity_components (E ω)
  have hf : (fun ω => ‖F ω‖ ^ 2) = (fun ω => u ω ^ 2) + (fun ω => v ω ^ 2) :=
    funext fun ω => complex_intensity_components (F ω)
  rw [he, hf]
  have mx := gaussianRealLaw_squared_memLp hx
  have my := gaussianRealLaw_squared_memLp hy
  have mu := gaussianRealLaw_squared_memLp hu
  have mv := gaussianRealLaw_squared_memLp hv
  rw [covariance_add_left mx my (mu.add mv), covariance_add_right mx mu mv, covariance_add_right my mu mv,
    centeredGaussian_squared_pair_covariance hxu hx₀ hu₀,
    centeredGaussian_squared_pair_covariance hxv hx₀ hv₀,
    centeredGaussian_squared_pair_covariance hyu hy₀ hu₀,
    centeredGaussian_squared_pair_covariance hyv hy₀ hv₀, complex_intensity_components (cross μ E F),
    complex_intensity_components (opticalPseudoCorrelation μ E F), hKr, hKi, hJr, hJi]
  ring

/-- Math Workspace anchor: h-89d234c6c060d2a4. Any two coordinates of the actual finite Gaussian field. -/
theorem finiteComplexGaussian_intensity_covariance {ι : Type*} [Fintype ι]
    {E : Ω → EuclideanSpace ℂ ι} (hE : HasGaussianLaw E μ)
    (hE₀ : ∀ j, ∫ ω, (E ω).ofLp j ∂μ = 0) (j k : ι) :
    cov[(fun ω => ‖(E ω).ofLp j‖ ^ 2), (fun ω => ‖(E ω).ofLp k‖ ^ 2); μ] =
      ‖cross μ (fun ω => (E ω).ofLp j) (fun ω => (E ω).ofLp k)‖ ^ 2 +
      ‖opticalPseudoCorrelation μ (fun ω => (E ω).ofLp j) (fun ω => (E ω).ofLp k)‖ ^ 2 := by
  let L (i : ι) : EuclideanSpace ℂ ι →L[ℝ] ℂ :=
    PiLp.proj (𝕜 := ℝ) (p := 2) (β := fun _ : ι => ℂ) i
  exact centeredComplexGaussian_intensity_covariance (hE.map ((L j).prod (L k))) (hE₀ j) (hE₀ k)

/-- The normalized second-order intensity correlation of a pair of amplitudes. -/
def opticalIntensityCorrelation (μ : Measure Ω) (E F : Ω → ℂ) : ℝ :=
  (∫ ω, ‖E ω‖ ^ 2 * ‖F ω‖ ^ 2 ∂μ) / (intensity μ E * intensity μ F)

/-- The complex coherence normalized by the two mean intensities. -/
def normalizedOpticalCoherence (μ : Measure Ω) (E F : Ω → ℂ) : ℂ :=
  cross μ E F / (Real.sqrt (intensity μ E * intensity μ F) : ℂ)

/-- Math Workspace anchor: h-89d234c6c060d2a4. The proper Gaussian Siegert relation. -/
theorem centeredProperComplexGaussian_intensity_correlation {E F : Ω → ℂ}
    (hEF : HasGaussianLaw (fun ω => (E ω, F ω)) μ)
    (hE₀ : ∫ ω, E ω ∂μ = 0) (hF₀ : ∫ ω, F ω ∂μ = 0)
    (hproper : opticalPseudoCorrelation μ E F = 0) (hI : 0 < intensity μ E * intensity μ F) :
    opticalIntensityCorrelation μ E F = 1 + ‖normalizedOpticalCoherence μ E F‖ ^ 2 := by
  letI := hEF.isProbabilityMeasure
  have hE : HasGaussianLaw E μ := hEF.map (ContinuousLinearMap.fst ℝ ℂ ℂ)
  have hF : HasGaussianLaw F μ := hEF.map (ContinuousLinearMap.snd ℝ ℂ ℂ)
  have heq := covariance_eq_sub (gaussianInstantaneousIntensity_memLp hE)
    (gaussianInstantaneousIntensity_memLp hF)
  rw [centeredComplexGaussian_intensity_covariance hEF hE₀ hF₀, hproper, norm_zero,
    zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero] at heq
  change ‖cross μ E F‖ ^ 2 =
    (∫ ω, ‖E ω‖ ^ 2 * ‖F ω‖ ^ 2 ∂μ) - intensity μ E * intensity μ F at heq
  have hnorm : ‖normalizedOpticalCoherence μ E F‖ ^ 2 =
      ‖cross μ E F‖ ^ 2 / (intensity μ E * intensity μ F) := by
    simp only [normalizedOpticalCoherence, norm_div, div_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hI.le]
  rw [opticalIntensityCorrelation, hnorm, one_add_div hI.ne']
  exact congrArg (fun z : ℝ => z / (intensity μ E * intensity μ F)) (by linarith)

theorem centeredProperComplexGaussian_coherence_norm {E F : Ω → ℂ}
    (hEF : HasGaussianLaw (fun ω => (E ω, F ω)) μ)
    (hE₀ : ∫ ω, E ω ∂μ = 0) (hF₀ : ∫ ω, F ω ∂μ = 0)
    (hproper : opticalPseudoCorrelation μ E F = 0) (hI : 0 < intensity μ E * intensity μ F) :
    Real.sqrt (opticalIntensityCorrelation μ E F - 1) = ‖normalizedOpticalCoherence μ E F‖ := by
  rw [centeredProperComplexGaussian_intensity_correlation hEF hE₀ hF₀ hproper hI]
  simp [Real.sqrt_sq, norm_nonneg]

theorem opticalIntensityCorrelation_phase (μ : Measure Ω) (E F : Ω → ℂ) (θ : ℝ) :
    opticalIntensityCorrelation μ E (fun ω => phase θ * F ω) = opticalIntensityCorrelation μ E F := by
  simp only [opticalIntensityCorrelation, intensity, norm_mul, norm_phase, one_mul]

theorem normalizedOpticalCoherence_phase (μ : Measure Ω) (E F : Ω → ℂ) (θ : ℝ) :
    normalizedOpticalCoherence μ E (fun ω => phase θ * F ω) = phase θ * normalizedOpticalCoherence μ E F := by
  simp only [normalizedOpticalCoherence, intensity, norm_mul, norm_phase, one_mul, cross]
  have hK : (∫ ω, conj (E ω) * (phase θ * F ω) ∂μ) =
      phase θ * ∫ ω, conj (E ω) * F ω ∂μ := by
    calc
      _ = ∫ ω, phase θ * (conj (E ω) * F ω) ∂μ := by
        congr with ω
        ring
      _ = _ := integral_const_mul _ _
  rw [hK, mul_div_assoc]

theorem centeredComplexGaussian_zeroIntensity_covariance {E F : Ω → ℂ}
    (hEF : HasGaussianLaw (fun ω => (E ω, F ω)) μ)
    (hE₀ : ∫ ω, E ω ∂μ = 0) (hF₀ : ∫ ω, F ω ∂μ = 0)
    (hzero : intensity μ E = 0 ∨ intensity μ F = 0) :
    cov[(fun ω => ‖E ω‖ ^ 2), (fun ω => ‖F ω‖ ^ 2); μ] = 0 := by
  have hE : HasGaussianLaw E μ := hEF.map (ContinuousLinearMap.fst ℝ ℂ ℂ)
  have hF : HasGaussianLaw F μ := hEF.map (ContinuousLinearMap.snd ℝ ℂ ℂ)
  have he : ∀ᵐ ω ∂μ, E ω = 0 ∨ F ω = 0 := by
    rcases hzero with hz | hz
    · filter_upwards [(intensity_eq_zero_iff hE.memLp_two).mp hz] with ω h using Or.inl h
    · filter_upwards [(intensity_eq_zero_iff hF.memLp_two).mp hz] with ω h using Or.inr h
  have hk : cross μ E F = 0 := by
    rw [cross, ← integral_zero Ω ℂ (μ := μ)]
    apply integral_congr_ae
    filter_upwards [he] with ω h
    rcases h with h | h <;> simp [h]
  have hj : opticalPseudoCorrelation μ E F = 0 := by
    rw [opticalPseudoCorrelation, ← integral_zero Ω ℂ (μ := μ)]
    apply integral_congr_ae
    filter_upwards [he] with ω h
    rcases h with h | h <;> simp [h]
  rw [centeredComplexGaussian_intensity_covariance hEF hE₀ hF₀, hk, hj]
  simp

end MathLibrary.OpticalCoherence
