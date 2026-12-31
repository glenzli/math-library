import MathLibrary.OpticalCoherence.TwoDetectorIntensityMoments

open MeasureTheory ProbabilityTheory Filter
open scoped ComplexConjugate ProbabilityTheory

noncomputable section
namespace MathLibrary.OpticalCoherence

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

private theorem independentGaussianJointLaw {E F : Ω → ℂ} (hE : HasGaussianLaw E μ)
    (hF : HasGaussianLaw F μ) (hInd : IndepFun E F μ) : HasGaussianLaw (fun ω => (E ω, F ω)) μ := by
  letI := hE.isProbabilityMeasure
  letI := hE.isGaussian_map
  letI := hF.isGaussian_map
  refine ⟨?_⟩
  rw [(indepFun_iff_map_prod_eq_prod_map_map hE.aemeasurable hF.aemeasurable).mp hInd]
  infer_instance

private theorem mixedGaussianCross_scale (μ : Measure Ω) (E F : Ω → ℂ) (a b : ℂ) :
    cross μ (fun ω => a * E ω) (fun ω => b * F ω) = conj a * b * cross μ E F := by
  calc
    _ = ∫ ω, (conj a * b) * (conj (E ω) * F ω) ∂μ := by
      unfold cross
      congr with ω
      rw [map_mul]
      ring
    _ = _ := integral_const_mul _ _

private theorem mixedGaussianIntensity_scale (μ : Measure Ω) (E : Ω → ℂ) (a : ℂ) :
    intensity μ (fun ω => a * E ω) = ‖a‖ ^ 2 * intensity μ E := by
  simp only [intensity, norm_mul, mul_pow]
  exact integral_const_mul _ _

private theorem mixedGaussianCross_add {E F G : Ω → ℂ}
    (hE : MemLp E 2 μ) (hF : MemLp F 2 μ) (hG : MemLp G 2 μ) :
    cross μ E (fun ω => F ω + G ω) = cross μ E F + cross μ E G := by
  unfold cross
  simp only [mul_add]
  exact integral_add (cross_integrable hE hF) (cross_integrable hE hG)

private theorem mixedGaussianPseudo_add {E F G : Ω → ℂ}
    (hE : MemLp E 2 μ) (hF : MemLp F 2 μ) (hG : MemLp G 2 μ) :
    opticalPseudoCorrelation μ E (fun ω => F ω + G ω) =
      opticalPseudoCorrelation μ E F + opticalPseudoCorrelation μ E G := by
  unfold opticalPseudoCorrelation
  simp only [mul_add]
  exact integral_add (hE.integrable_mul hF) (hE.integrable_mul hG)

private theorem mixedGaussianPseudo_scale (μ : Measure Ω) (E F : Ω → ℂ) (a b : ℂ) :
    opticalPseudoCorrelation μ (fun ω => a * E ω) (fun ω => b * F ω) =
      a * b * opticalPseudoCorrelation μ E F := by
  calc
    _ = ∫ ω, (a * b) * (E ω * F ω) ∂μ := by
      unfold opticalPseudoCorrelation
      congr with ω
      ring
    _ = _ := integral_const_mul _ _

private theorem mixedGaussianPseudo_comm (μ : Measure Ω) (E F : Ω → ℂ) :
    opticalPseudoCorrelation μ E F = opticalPseudoCorrelation μ F E := by
  simp only [opticalPseudoCorrelation, mul_comm]

/-- Math Workspace anchor: h-f0eb879a78595925. Mixing independent proper illumination preserves phase in γ only. -/
theorem independentProperGaussian_mixedIntensity {Z₁ Z₂ : Ω → ℂ}
    (hZ₁ : HasGaussianLaw Z₁ μ) (hZ₂ : HasGaussianLaw Z₂ μ) (hInd : IndepFun Z₁ Z₂ μ)
    (hZ₁₀ : ∫ ω, Z₁ ω ∂μ = 0) (hZ₂₀ : ∫ ω, Z₂ ω ∂μ = 0)
    (hJ₁ : opticalPseudoCorrelation μ Z₁ Z₁ = 0) (hJ₂ : opticalPseudoCorrelation μ Z₂ Z₂ = 0)
    (hI₁ : intensity μ Z₁ = 1) (hI₂ : intensity μ Z₂ = 1)
    {A B : ℝ} (hA : 0 < A) (hB : 0 < B) {c : ℂ} (hc : ‖c‖ ≤ 1) :
    let E : Ω → ℂ := fun ω => (Real.sqrt A : ℂ) * Z₁ ω
    let F : Ω → ℂ := fun ω => (Real.sqrt B : ℂ) *
      (c * Z₁ ω + (Real.sqrt (1 - ‖c‖ ^ 2) : ℂ) * Z₂ ω)
    intensity μ E = A ∧ intensity μ F = B ∧ opticalPseudoCorrelation μ E E = 0 ∧
      opticalPseudoCorrelation μ F F = 0 ∧ opticalPseudoCorrelation μ E F = 0 ∧
      normalizedOpticalCoherence μ E F = c ∧
      cov[(fun ω => ‖E ω‖ ^ 2), (fun ω => ‖F ω‖ ^ 2); μ] = A * B * ‖c‖ ^ 2 ∧
      opticalIntensityCorrelation μ E F = 1 + ‖c‖ ^ 2 := by
  letI := hZ₁.isProbabilityMeasure
  let s : ℂ := Real.sqrt (1 - ‖c‖ ^ 2)
  let U : Ω → ℂ := fun ω => c * Z₁ ω
  let W : Ω → ℂ := fun ω => s * Z₂ ω
  let V : Ω → ℂ := fun ω => U ω + W ω
  let E : Ω → ℂ := fun ω => (Real.sqrt A : ℂ) * Z₁ ω
  let F : Ω → ℂ := fun ω => (Real.sqrt B : ℂ) * V ω
  have hKW : cross μ Z₁ Z₂ = 0 := by
    have hh : IndepFun (fun ω => conj (Z₁ ω)) Z₂ μ :=
      hInd.comp (φ := fun z : ℂ => conj z) (ψ := id) Complex.continuous_conj.measurable measurable_id
    have hms : AEStronglyMeasurable (fun ω => conj (Z₁ ω)) μ :=
      Complex.continuous_conj.comp_aestronglyMeasurable hZ₁.memLp_two.1
    change (∫ ω, conj (Z₁ ω) * Z₂ ω ∂μ) = 0
    have hz : (∫ ω, conj (Z₁ ω) ∂μ) * (∫ ω, Z₂ ω ∂μ) = 0 := by rw [hZ₂₀, mul_zero]
    exact (hh.integral_fun_mul_eq_mul_integral hms hZ₂.memLp_two.1).trans hz
  have hJW : opticalPseudoCorrelation μ Z₁ Z₂ = 0 := by
    have hz : (∫ ω, Z₁ ω ∂μ) * (∫ ω, Z₂ ω ∂μ) = 0 := by rw [hZ₂₀, mul_zero]
    exact (hInd.integral_fun_mul_eq_mul_integral hZ₁.memLp_two.1 hZ₂.memLp_two.1).trans hz
  have hJWinv : opticalPseudoCorrelation μ Z₂ Z₁ = 0 :=
    (mixedGaussianPseudo_comm μ Z₂ Z₁).trans hJW
  have hU : MemLp U 2 μ := hZ₁.memLp_two.const_smul c
  have hW : MemLp W 2 μ := hZ₂.memLp_two.const_smul s
  have hV : MemLp V 2 μ := hU.add hW
  have hUV : cross μ U Z₂ = 0 := by
    change cross μ (fun ω => c * Z₁ ω) (fun ω => Z₂ ω) = 0
    simpa only [one_mul, mul_one, hKW, mul_zero] using mixedGaussianCross_scale μ Z₁ Z₂ c 1
  have hs : ‖s‖ ^ 2 = 1 - ‖c‖ ^ 2 := by
    have hs₁ : 0 ≤ 1 - ‖c‖ ^ 2 := by nlinarith [norm_nonneg c]
    simp [s, Complex.norm_real, hs₁, Real.sq_sqrt]
  have hIV : intensity μ V = 1 := by
    change intensity μ (combined U Z₂ s) = 1
    rw [combined_intensity hU hZ₂.memLp_two, hUV, mul_zero, Complex.zero_re, mul_zero, add_zero]
    change intensity μ (fun ω => c * Z₁ ω) + ‖s‖ ^ 2 * intensity μ Z₂ = 1
    rw [mixedGaussianIntensity_scale, hI₁, hI₂, hs]
    ring
  have hKV : cross μ Z₁ V = c := by
    rw [show cross μ Z₁ V = cross μ Z₁ U + cross μ Z₁ W from mixedGaussianCross_add hZ₁.memLp_two hU hW]
    have hU' : cross μ Z₁ U = c := by
      simpa only [U, one_mul, map_one, mul_one, cross_self, hI₁, Complex.ofReal_one] using
        mixedGaussianCross_scale μ Z₁ Z₁ 1 c
    have hW' : cross μ Z₁ W = 0 := by
      simpa only [W, one_mul, map_one, hKW, mul_zero] using mixedGaussianCross_scale μ Z₁ Z₂ 1 s
    rw [hU', hW', add_zero]
  have hJV : opticalPseudoCorrelation μ Z₁ V = 0 := by
    rw [show opticalPseudoCorrelation μ Z₁ V =
        opticalPseudoCorrelation μ Z₁ U + opticalPseudoCorrelation μ Z₁ W from
          mixedGaussianPseudo_add hZ₁.memLp_two hU hW]
    have hU' : opticalPseudoCorrelation μ Z₁ U = 0 := by
      simpa only [U, one_mul, hJ₁, mul_zero] using mixedGaussianPseudo_scale μ Z₁ Z₁ 1 c
    have hW' : opticalPseudoCorrelation μ Z₁ W = 0 := by
      simpa only [W, one_mul, hJW, mul_zero] using mixedGaussianPseudo_scale μ Z₁ Z₂ 1 s
    rw [hU', hW', add_zero]
  have hJVu : opticalPseudoCorrelation μ U V = 0 := by
    simpa only [U, one_mul, mul_one, hJV, mul_zero] using mixedGaussianPseudo_scale μ Z₁ V c 1
  have hJwv : opticalPseudoCorrelation μ Z₂ V = 0 := by
    rw [show opticalPseudoCorrelation μ Z₂ V =
        opticalPseudoCorrelation μ Z₂ U + opticalPseudoCorrelation μ Z₂ W from
          mixedGaussianPseudo_add hZ₂.memLp_two hU hW]
    have h₁ : opticalPseudoCorrelation μ Z₂ U = 0 := by
      simpa only [U, one_mul, hJWinv, mul_zero] using mixedGaussianPseudo_scale μ Z₂ Z₁ 1 c
    have h₂ : opticalPseudoCorrelation μ Z₂ W = 0 := by
      simpa only [W, one_mul, hJ₂, mul_zero] using mixedGaussianPseudo_scale μ Z₂ Z₂ 1 s
    rw [h₁, h₂, add_zero]
  have hJWV : opticalPseudoCorrelation μ W V = 0 := by
    simpa only [W, one_mul, mul_one, hJwv, mul_zero] using mixedGaussianPseudo_scale μ Z₂ V s 1
  have hJVV : opticalPseudoCorrelation μ V V = 0 := by
    calc
      _ = opticalPseudoCorrelation μ V U + opticalPseudoCorrelation μ V W := mixedGaussianPseudo_add hV hU hW
      _ = opticalPseudoCorrelation μ U V + opticalPseudoCorrelation μ W V := by
        rw [mixedGaussianPseudo_comm μ V U, mixedGaussianPseudo_comm μ V W]
      _ = _ := by rw [hJVu, hJWV, add_zero]
  have hIE : intensity μ E = A := by
    simp only [E, mixedGaussianIntensity_scale, hI₁, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hA.le]
  have hIF : intensity μ F = B := by
    simp only [F, mixedGaussianIntensity_scale, hIV, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hB.le]
  have hPE : opticalPseudoCorrelation μ E E = 0 := by
    simpa only [E, hJ₁, mul_zero] using
      mixedGaussianPseudo_scale μ Z₁ Z₁ (Real.sqrt A : ℂ) (Real.sqrt A : ℂ)
  have hPF : opticalPseudoCorrelation μ F F = 0 := by
    simpa only [F, hJVV, mul_zero] using
      mixedGaussianPseudo_scale μ V V (Real.sqrt B : ℂ) (Real.sqrt B : ℂ)
  have hPEF : opticalPseudoCorrelation μ E F = 0 := by
    simpa only [E, F, hJV, mul_zero] using mixedGaussianPseudo_scale μ Z₁ V (Real.sqrt A : ℂ) (Real.sqrt B : ℂ)
  have hcross : cross μ E F = (Real.sqrt (A * B) : ℂ) * c := by
    calc
      _ = ((Real.sqrt A : ℂ) * (Real.sqrt B : ℂ)) * c := by
        simpa only [E, F, hKV, Complex.conj_ofReal] using
          mixedGaussianCross_scale μ Z₁ V (Real.sqrt A : ℂ) (Real.sqrt B : ℂ)
      _ = _ := by rw [Real.sqrt_mul hA.le, Complex.ofReal_mul]
  have hpos : 0 < A * B := mul_pos hA hB
  have hγ : normalizedOpticalCoherence μ E F = c := by
    rw [normalizedOpticalCoherence, hIE, hIF, hcross]
    exact (div_eq_iff (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 hpos).ne')).mpr (mul_comm _ _)
  let L := ContinuousLinearMap.fst ℝ ℂ ℂ
  let R := ContinuousLinearMap.snd ℝ ℂ ℂ
  have hEF : HasGaussianLaw (fun ω => (E ω, F ω)) μ :=
    (independentGaussianJointLaw hZ₁ hZ₂ hInd).map
      (((Real.sqrt A : ℂ) • L).prod ((Real.sqrt B : ℂ) • (c • L + s • R)))
  have hmE : ∫ ω, E ω ∂μ = 0 :=
    (integral_const_mul (Real.sqrt A : ℂ) Z₁).trans
      ((congrArg (fun z : ℂ => (Real.sqrt A : ℂ) * z) hZ₁₀).trans (mul_zero _))
  have hmV : ∫ ω, V ω ∂μ = 0 := by
    have h₁ : ∫ ω, U ω ∂μ = 0 :=
      (integral_const_mul c Z₁).trans ((congrArg (fun z : ℂ => c * z) hZ₁₀).trans (mul_zero c))
    have h₂ : ∫ ω, W ω ∂μ = 0 :=
      (integral_const_mul s Z₂).trans ((congrArg (fun z : ℂ => s * z) hZ₂₀).trans (mul_zero s))
    exact (integral_add (hU.integrable (by norm_num)) (hW.integrable (by norm_num))).trans
      (by rw [h₁, h₂, add_zero])
  have hmF : ∫ ω, F ω ∂μ = 0 :=
    (integral_const_mul (Real.sqrt B : ℂ) V).trans
      ((congrArg (fun z : ℂ => (Real.sqrt B : ℂ) * z) hmV).trans (mul_zero _))
  have hcov : cov[(fun ω => ‖E ω‖ ^ 2), (fun ω => ‖F ω‖ ^ 2); μ] = A * B * ‖c‖ ^ 2 := by
    rw [centeredComplexGaussian_intensity_covariance hEF hmE hmF, hPEF, hcross]
    simp [mul_pow, Complex.norm_real, Real.norm_eq_abs, Real.sq_sqrt hpos.le]
  have hgood : 0 < intensity μ E * intensity μ F := by rwa [hIE, hIF]
  have hg₂ := centeredProperComplexGaussian_intensity_correlation hEF hmE hmF hPEF hgood
  rw [hγ] at hg₂
  exact ⟨hIE, hIF, hPE, hPF, hPEF, hγ, hcov, hg₂⟩

/-- Math Workspace anchor: h-f0eb879a78595925. The quarter-turn changes γ by i and preserves the other readings. -/
theorem independentProperGaussian_mixedIntensity_quarterTurn {Z₁ Z₂ : Ω → ℂ}
    (hZ₁ : HasGaussianLaw Z₁ μ) (hZ₂ : HasGaussianLaw Z₂ μ) (hInd : IndepFun Z₁ Z₂ μ)
    (hZ₁₀ : ∫ ω, Z₁ ω ∂μ = 0) (hZ₂₀ : ∫ ω, Z₂ ω ∂μ = 0)
    (hJ₁ : opticalPseudoCorrelation μ Z₁ Z₁ = 0) (hJ₂ : opticalPseudoCorrelation μ Z₂ Z₂ = 0)
    (hI₁ : intensity μ Z₁ = 1) (hI₂ : intensity μ Z₂ = 1)
    {A B : ℝ} (hA : 0 < A) (hB : 0 < B) {c : ℂ} (hc : ‖c‖ ≤ 1) :
    let E : Ω → ℂ := fun ω => (Real.sqrt A : ℂ) * Z₁ ω
    let F : Ω → ℂ := fun ω => (Real.sqrt B : ℂ) *
      ((Complex.I * c) * Z₁ ω + (Real.sqrt (1 - ‖Complex.I * c‖ ^ 2) : ℂ) * Z₂ ω)
    normalizedOpticalCoherence μ E F = Complex.I * c ∧
      cov[(fun ω => ‖E ω‖ ^ 2), (fun ω => ‖F ω‖ ^ 2); μ] = A * B * ‖c‖ ^ 2 ∧
      opticalIntensityCorrelation μ E F = 1 + ‖c‖ ^ 2 := by
  have hrot : ‖Complex.I * c‖ ≤ 1 := by simpa using hc
  obtain ⟨_, _, _, _, _, hγ, hCov, hG⟩ := independentProperGaussian_mixedIntensity hZ₁ hZ₂ hInd
    hZ₁₀ hZ₂₀ hJ₁ hJ₂ hI₁ hI₂ hA hB hrot
  exact ⟨hγ, by simpa using hCov, by simpa using hG⟩

end MathLibrary.OpticalCoherence
