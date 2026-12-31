import MathLibrary.OpticalCoherence.GaussianInverse

open MeasureTheory ProbabilityTheory
open scoped NNReal

noncomputable section
namespace MathLibrary.OpticalCoherence

/-- The free space shear moves each position by its propagation time times
its angular frequency, and preserves the angular frequency. -/
def freePhaseSpaceShear (τ : ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ + τ • ContinuousLinearMap.snd ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)

theorem freePhaseSpaceShear_apply (τ : ℝ) (z : ℝ × ℝ) : freePhaseSpaceShear τ z = (z.1 + τ * z.2, z.2) := rfl

/-- Math Workspace anchor: h-21df72681df652f5.
The centered covariance entries of a true pushforward measure obey equation
11.4. The covariance determinant stays fixed. -/
theorem freePhaseSpaceShear_centered_moments (μ : Measure (ℝ × ℝ)) [IsFiniteMeasure μ] (τ : ℝ)
    (hU : MemLp (fun z : ℝ × ℝ => z.1) 2 μ) (hP : MemLp (fun z : ℝ × ℝ => z.2) 2 μ)
    (hu : (∫ z : ℝ × ℝ, z.1 ∂μ) = 0) (hp : (∫ z : ℝ × ℝ, z.2 ∂μ) = 0) :
    let ν := μ.map (freePhaseSpaceShear τ)
    let A := ∫ z : ℝ × ℝ, z.1 ^ 2 ∂μ
    let B := ∫ z : ℝ × ℝ, z.1 * z.2 ∂μ
    let C := ∫ z : ℝ × ℝ, z.2 ^ 2 ∂μ
    let A' := ∫ z : ℝ × ℝ, z.1 ^ 2 ∂ν
    let B' := ∫ z : ℝ × ℝ, z.1 * z.2 ∂ν
    let C' := ∫ z : ℝ × ℝ, z.2 ^ 2 ∂ν
    (∫ z : ℝ × ℝ, z.1 ∂ν) = 0 ∧ (∫ z : ℝ × ℝ, z.2 ∂ν) = 0 ∧
      A' = A + 2 * τ * B + τ ^ 2 * C ∧ B' = B + τ * C ∧ C' = C ∧
      gaussianCovarianceDelta A' B' C' = gaussianCovarianceDelta A B C := by
  let ν := μ.map (freePhaseSpaceShear τ)
  let A := ∫ z : ℝ × ℝ, z.1 ^ 2 ∂μ
  let B := ∫ z : ℝ × ℝ, z.1 * z.2 ∂μ
  let C := ∫ z : ℝ × ℝ, z.2 ^ 2 ∂μ
  have hMeas : AEMeasurable (freePhaseSpaceShear τ) μ := (freePhaseSpaceShear τ).continuous.measurable.aemeasurable
  have hMap (f : ℝ × ℝ → ℝ) (hf : Measurable f) : (∫ z, f z ∂ν) = ∫ z, f (freePhaseSpaceShear τ z) ∂μ :=
    integral_map hMeas hf.aestronglyMeasurable
  have hUU : Integrable (fun z : ℝ × ℝ => z.1 ^ 2) μ := by
    simpa only [pow_two] using hU.integrable_mul hU
  have hPP : Integrable (fun z : ℝ × ℝ => z.2 ^ 2) μ := by
    simpa only [pow_two] using hP.integrable_mul hP
  have hUP : Integrable (fun z : ℝ × ℝ => z.1 * z.2) μ := hU.integrable_mul hP
  have hu' : (∫ z : ℝ × ℝ, z.1 ∂ν) = 0 := by
    rw [hMap Prod.fst measurable_fst]
    simp only [freePhaseSpaceShear_apply]
    rw [integral_add (hU.integrable (by norm_num)) ((hP.integrable (by norm_num)).const_mul τ),
      integral_const_mul, hu, hp, mul_zero, zero_add]
  have hp' : (∫ z : ℝ × ℝ, z.2 ∂ν) = 0 := by
    rw [hMap Prod.snd measurable_snd]
    simpa only [freePhaseSpaceShear_apply] using hp
  have hA : (∫ z : ℝ × ℝ, z.1 ^ 2 ∂ν) = A + 2 * τ * B + τ ^ 2 * C := by
    rw [hMap (fun z => z.1 ^ 2) (by fun_prop)]
    simp only [freePhaseSpaceShear_apply]
    have hPoint (z : ℝ × ℝ) : (z.1 + τ * z.2) ^ 2 =
        z.1 ^ 2 + (2 * τ) * (z.1 * z.2) + τ ^ 2 * z.2 ^ 2 := by ring
    simp_rw [hPoint]
    have h₁ : Integrable (fun z : ℝ × ℝ => z.1 ^ 2 + (2 * τ) * (z.1 * z.2)) μ :=
      hUU.add (hUP.const_mul _)
    rw [integral_add h₁ (hPP.const_mul _), integral_add hUU (hUP.const_mul _),
      integral_const_mul, integral_const_mul]
  have hB : (∫ z : ℝ × ℝ, z.1 * z.2 ∂ν) = B + τ * C := by
    rw [hMap (fun z => z.1 * z.2) (by fun_prop)]
    simp only [freePhaseSpaceShear_apply]
    have hPoint (z : ℝ × ℝ) : (z.1 + τ * z.2) * z.2 = z.1 * z.2 + τ * z.2 ^ 2 := by ring
    simp_rw [hPoint]
    rw [integral_add hUP (hPP.const_mul _), integral_const_mul]
  have hC : (∫ z : ℝ × ℝ, z.2 ^ 2 ∂ν) = C := by
    rw [hMap (fun z => z.2 ^ 2) (by fun_prop)]
    rfl
  refine ⟨hu', hp', hA, hB, hC, ?_⟩
  change gaussianCovarianceDelta (∫ z : ℝ × ℝ, z.1 ^ 2 ∂ν) (∫ z : ℝ × ℝ, z.1 * z.2 ∂ν)
    (∫ z : ℝ × ℝ, z.2 ^ 2 ∂ν) = gaussianCovarianceDelta A B C
  rw [hA, hB, hC]
  unfold gaussianCovarianceDelta
  ring

/-- The Gaussian–Schell phase-space probability measure after the free shear. -/
def gaussianFreeShearMeasure (s β τ : ℝ) (r : NNReal) : Measure (ℝ × ℝ) :=
  (gaussianPhasePairMeasure s β r).map (freePhaseSpaceShear τ)

theorem gaussianFreeShear_isGaussian (s β τ : ℝ) (r : NNReal) : IsGaussian (gaussianFreeShearMeasure s β τ r) := by
  haveI : IsGaussian (gaussianPhasePairMeasure s β r) :=
    normalPairGaussian β (gaussianPhaseVar s) (gaussianPhaseConditionalVar s r)
  unfold gaussianFreeShearMeasure
  infer_instance

/-- Math Workspace anchor: h-21df72681df652f5.
The shear sends the actual centered Gaussian–Schell law to the Gaussian law
with exactly the propagated covariance, including zero input coherence decay. -/
theorem gaussianFreeShear_exact_law (s β τ : ℝ) (r : NNReal) (hs : 0 < s) :
    let A := s ^ 2
    let B := β * A
    let C := β ^ 2 * A + gaussianPhaseAlpha s r
    let A' := A + 2 * τ * B + τ ^ 2 * C
    let B' := B + τ * C
    let ν := gaussianFreeShearMeasure s β τ r
    0 < A' ∧ gaussianCovarianceDelta A' B' C = 1 / 4 + s ^ 2 * (r : ℝ) ∧
      (∫ z : ℝ × ℝ, z.1 ∂ν) = 0 ∧ (∫ z : ℝ × ℝ, z.2 ∂ν) = 0 ∧
      (∫ z : ℝ × ℝ, z.1 ^ 2 ∂ν) = A' ∧ (∫ z : ℝ × ℝ, z.1 * z.2 ∂ν) = B' ∧
      (∫ z : ℝ × ℝ, z.2 ^ 2 ∂ν) = C ∧ ν = generalGaussianMeasure A' B' C := by
  let μ := gaussianPhasePairMeasure s β r
  let ν := gaussianFreeShearMeasure s β τ r
  let A := s ^ 2
  let B := β * A
  let C := β ^ 2 * A + gaussianPhaseAlpha s r
  let A' := A + 2 * τ * B + τ ^ 2 * C
  let B' := B + τ * C
  haveI : IsGaussian μ := normalPairGaussian β (gaussianPhaseVar s) (gaussianPhaseConditionalVar s r)
  haveI : IsGaussian ν := gaussianFreeShear_isGaussian s β τ r
  have hU : MemLp (fun z : ℝ × ℝ => z.1) 2 μ :=
    (IsGaussian.memLp_two_id (μ := μ)).continuousLinearMap_comp (ContinuousLinearMap.fst ℝ ℝ ℝ)
  have hP : MemLp (fun z : ℝ × ℝ => z.2) 2 μ :=
    (IsGaussian.memLp_two_id (μ := μ)).continuousLinearMap_comp (ContinuousLinearMap.snd ℝ ℝ ℝ)
  obtain ⟨hu, hp, hA, hB, hC⟩ := gaussian_phase_pair_actual_moments s β r
  change (∫ z : ℝ × ℝ, z.1 ^ 2 ∂μ) = A at hA
  change (∫ z : ℝ × ℝ, z.1 * z.2 ∂μ) = B at hB
  change (∫ z : ℝ × ℝ, z.2 ^ 2 ∂μ) = C at hC
  obtain ⟨hu', hp', hA', hB', hC', hD⟩ := freePhaseSpaceShear_centered_moments μ τ hU hP hu hp
  rw [hA, hB, hC] at hA' hD
  rw [hB, hC] at hB'
  rw [hC] at hC'
  change (∫ z : ℝ × ℝ, z.1 ^ 2 ∂ν) = A' at hA'
  change (∫ z : ℝ × ℝ, z.1 * z.2 ∂ν) = B' at hB'
  change (∫ z : ℝ × ℝ, z.2 ^ 2 ∂ν) = C at hC'
  change gaussianCovarianceDelta (∫ z : ℝ × ℝ, z.1 ^ 2 ∂ν) (∫ z : ℝ × ℝ, z.1 * z.2 ∂ν)
    (∫ z : ℝ × ℝ, z.2 ^ 2 ∂ν) = gaussianCovarianceDelta A B C at hD
  rw [hA', hB', hC'] at hD
  have hBaseDet : gaussianCovarianceDelta A B C = 1 / 4 + s ^ 2 * (r : ℝ) := by
    dsimp [A, B, C, gaussianCovarianceDelta, gaussianPhaseAlpha]
    field_simp [hs.ne']
    ring
  have hDet : gaussianCovarianceDelta A' B' C = 1 / 4 + s ^ 2 * (r : ℝ) := hD.trans hBaseDet
  have hDetPos : 0 < gaussianCovarianceDelta A' B' C := by rw [hDet]; positivity
  have hCpos : 0 < C := add_pos_of_nonneg_of_pos (mul_nonneg (sq_nonneg β) (sq_nonneg s))
    (gaussian_phase_alpha_pos s r hs)
  have hApos : 0 < A' := by
    unfold gaussianCovarianceDelta at hDetPos
    exact pos_of_mul_pos_left (by linarith [sq_nonneg B']) hCpos.le
  exact ⟨hApos, hDet, hu', hp', hA', hB', hC',
    general_gaussian_unique A' B' C hApos hDetPos ν hu' hp' hA' hB' hC'⟩

/-- Math Workspace anchor: h-198f8d1b71394462.
Math Workspace anchor: h-f0e1c988f5f74f37.
The actual propagated law and reconstructed optical kernel for exercise 11.1. -/
theorem gaussianFreeShear_exercise_eleven_one (T : ℝ) (hT : 0 < T) :
    let ν := gaussianFreeShearMeasure 1 0 2 (1 / 4)
    let s := gaussianInverseScale 3
    let β := gaussianInverseChirp 3 1
    let r := gaussianInverseRate 3 1 (1 / 2)
    let K := continuousKernel (gaussianReal 0 r) (gaussianPhaseField s β (gaussianInversePeak 3 T))
    (∫ z : ℝ × ℝ, z.1 ^ 2 ∂ν) = 3 ∧ (∫ z : ℝ × ℝ, z.1 * z.2 ∂ν) = 1 ∧
      (∫ z : ℝ × ℝ, z.2 ^ 2 ∂ν) = 1 / 2 ∧ ν = generalGaussianMeasure 3 1 (1 / 2) ∧
      s = Real.sqrt 3 ∧ gaussianInverseLength 3 1 (1 / 2) = 2 * Real.sqrt 3 ∧ β = 1 / 3 ∧
      ∀ u v : ℝ, K (u + v / 2, u - v / 2) = (T / Real.sqrt (6 * Real.pi) : ℝ) *
        Complex.exp (-(u : ℂ) ^ 2 / 6 - (v : ℂ) ^ 2 / 12 + Complex.I * (u : ℂ) * (v : ℂ) / 3) := by
  obtain ⟨_, _, _, _, hA, hB, hC, hLaw⟩ := gaussianFreeShear_exact_law 1 0 2 (1 / 4) (by norm_num)
  norm_num [gaussianPhaseAlpha] at hA hB hC hLaw
  have hD : gaussianCovarianceDelta (3 : ℝ) 1 (1 / 2) = 1 / 2 := by norm_num [gaussianCovarianceDelta]
  refine ⟨hA, hB, hC, hLaw, rfl, ?_, rfl, ?_⟩
  · rw [gaussianInverseLength, hD, show (3 : ℝ) / (1 / 2 - 1 / 4) = 4 * 3 by norm_num,
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
    norm_num
  · intro u v
    have hK := (gaussian_inverse_actual_source_kernel 3 1 (1 / 2) T (by norm_num)
      (by rw [hD]; norm_num) hT u v).2.1
    rw [hK, hD]
    congr 1
    · congr 3
      ring
    · congr 1
      push_cast
      ring

end MathLibrary.OpticalCoherence
