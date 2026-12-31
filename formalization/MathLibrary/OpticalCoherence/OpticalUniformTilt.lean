import MathLibrary.OpticalCoherence.GaussianFreeShearMoments
import MathLibrary.OpticalCoherence.ParaxialWignerShear

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal ProbabilityTheory

noncomputable section
namespace MathLibrary.OpticalCoherence

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)

/-- A true linear phase on the field translates the angular frequency in the
separation Fourier integral. -/
theorem opticalKernelWigner_uniformTilt (F : Ω × ℝ → ℂ) (T p₀ u p : ℝ) :
    opticalKernelWigner T (fun x y => continuousKernel μ (phaseMultiply (fun z => p₀ * z) F) (x, y)) u p =
      opticalKernelWigner T (fun x y => continuousKernel μ F (x, y)) u (p - p₀) := by
  unfold opticalKernelWigner
  congr 1
  apply integral_congr_ae
  refine Eventually.of_forall fun v => ?_
  change phase (-p * v) * continuousKernel μ (phaseMultiply (fun z => p₀ * z) F) (u + v / 2, u - v / 2) =
    phase (-(p - p₀) * v) * continuousKernel μ F (u + v / 2, u - v / 2)
  rw [phaseMultiply_kernel, ← mul_assoc, ← temporal_phase_add]
  congr 2
  ring

/-- The linear-test means translate and all linear-test covariances stay
fixed under a deterministic translation of a phase-space law. -/
theorem opticalPhaseSpaceTranslation_stats (ν : Measure (ℝ × ℝ)) [IsProbabilityMeasure ν]
    (hLp : MemLp (id : ℝ × ℝ → ℝ × ℝ) 2 ν) (b : ℝ × ℝ) :
    let ν' := ν.map (fun z => z + b)
    (∀ L : (ℝ × ℝ) →L[ℝ] ℝ, (∫ z, L z ∂ν') = (∫ z, L z ∂ν) + L b) ∧
      (∀ L M : (ℝ × ℝ) →L[ℝ] ℝ, cov[L, M; ν'] = cov[L, M; ν]) := by
  let ν' := ν.map (fun z => z + b)
  have hMeas : AEMeasurable (fun z : ℝ × ℝ => z + b) ν := by fun_prop
  have hInt (L : (ℝ × ℝ) →L[ℝ] ℝ) : Integrable L ν := (hLp.continuousLinearMap_comp L).integrable (by norm_num)
  constructor
  · intro L
    change (∫ z, L z ∂ν') = _
    rw [integral_map hMeas L.continuous.aestronglyMeasurable]
    simp only [map_add]
    rw [integral_add (hInt L) (integrable_const _), integral_const]
    simp
  · intro L M
    change cov[L, M; ν'] = _
    rw [covariance_map_fun L.continuous.aestronglyMeasurable M.continuous.aestronglyMeasurable hMeas]
    simp only [map_add]
    rw [covariance_add_const_left (hInt L), covariance_add_const_right (hInt M)]

private theorem opticalPhaseSpaceTranslation_density (D : ℝ × ℝ → ℝ≥0∞) (hD : Measurable D)
    (b : ℝ × ℝ) :
    ((volume.prod volume).withDensity D).map (fun z => z + b) =
      (volume.prod volume).withDensity (fun z => D (z - b)) := by
  let ρ : Measure (ℝ × ℝ) := volume.prod volume
  have hPres : MeasurePreserving (fun z : ℝ × ℝ => z + b) ρ ρ :=
    (measurePreserving_add_right (volume : Measure ℝ) b.1).prod (measurePreserving_add_right (volume : Measure ℝ) b.2)
  have hShift : Measurable (fun z : ℝ × ℝ => D (z - b)) := hD.comp (by fun_prop)
  apply (Measure.ext_iff_lintegral _).2
  intro f hf
  change (∫⁻ z, f z ∂((ρ.withDensity D).map (fun z => z + b))) = ∫⁻ z, f z ∂ρ.withDensity (fun z => D (z - b))
  have hLeft := lintegral_withDensity_eq_lintegral_mul ρ hD (hf.comp hPres.measurable)
  change (∫⁻ z, f (z + b) ∂ρ.withDensity D) = ∫⁻ z, D z * f (z + b) ∂ρ at hLeft
  rw [lintegral_map hf hPres.measurable, hLeft, lintegral_withDensity_eq_lintegral_mul _ hShift hf]
  calc
    _ = ∫⁻ z : ℝ × ℝ, (fun w => D (w - b) * f w) (z + b) ∂ρ := by
      apply lintegral_congr
      intro z
      simp
    _ = _ := hPres.lintegral_comp (hShift.mul hf)

/-- Math Workspace anchor: h-f94820e3893f9d28.
Math Workspace anchor: h-38e2ecbf960775fe.
Exercise 11.5 for the actual Gaussian–Schell field, its translated Wigner
density, and the true phase-space law after free propagation. -/
theorem gaussianUniformTilt_exercise (s β I₀ p₀ τ : ℝ) (r : NNReal) (hs : 0 < s) (hI : 0 < I₀) :
    let F := gaussianPhaseField s β I₀
    let Ft := phaseMultiply (fun x => p₀ * x) F
    let T := gaussianCoherenceTrace s I₀
    let M := gaussianPhasePairMeasure s β r
    let M' := M.map (fun z : ℝ × ℝ => z + (0, p₀))
    let N := gaussianFreeShearMeasure s β τ r
    let N' := M'.map (freePhaseSpaceShear τ)
    (∀ u p, opticalKernelWigner T (fun x y => continuousKernel (gaussianReal 0 r) Ft (x, y)) u p =
      (gaussianJointDensity s β r (u, p - p₀) : ℂ)) ∧
    M' = (volume.prod volume).withDensity (fun z => ENNReal.ofReal (gaussianJointDensity s β r (z.1, z.2 - p₀))) ∧
    (∫ z : ℝ × ℝ, z.1 ∂M') = 0 ∧ (∫ z : ℝ × ℝ, z.2 ∂M') = p₀ ∧
    N' = N.map (fun z : ℝ × ℝ => z + (τ * p₀, p₀)) ∧
    (∫ z : ℝ × ℝ, z.1 ∂N') = τ * p₀ ∧ (∫ z : ℝ × ℝ, z.2 ∂N') = p₀ ∧
    (∀ L M : (ℝ × ℝ) →L[ℝ] ℝ, cov[L, M; N'] = cov[L, M; N]) := by
  let F := gaussianPhaseField s β I₀
  let Ft := phaseMultiply (fun x => p₀ * x) F
  let T := gaussianCoherenceTrace s I₀
  let M := gaussianPhasePairMeasure s β r
  let M' := M.map (fun z : ℝ × ℝ => z + (0, p₀))
  let N := gaussianFreeShearMeasure s β τ r
  let N' := M'.map (freePhaseSpaceShear τ)
  haveI : IsGaussian M := normalPairGaussian β (gaussianPhaseVar s) (gaussianPhaseConditionalVar s r)
  haveI : IsGaussian N := gaussianFreeShear_isGaussian s β τ r
  have hDensity : M' =
      (volume.prod volume).withDensity (fun z => ENNReal.ofReal (gaussianJointDensity s β r (z.1, z.2 - p₀))) := by
    change (gaussianPhasePairMeasure s β r).map (fun z : ℝ × ℝ => z + (0, p₀)) = _
    rw [gaussian_phase_pair_density_measure s β r hs]
    have h := opticalPhaseSpaceTranslation_density (fun z => ENNReal.ofReal (gaussianJointDensity s β r z))
      (gaussian_joint_density_measurable s β r).ennreal_ofReal (0, p₀)
    have hForm (z : ℝ × ℝ) : z - (0, p₀) = (z.1, z.2 - p₀) := by
      apply Prod.ext <;> simp
    simpa only [hForm] using h
  have hN' : N' = N.map (fun z : ℝ × ℝ => z + (τ * p₀, p₀)) := by
    have hsMeas := (freePhaseSpaceShear τ).continuous.measurable
    have hMadd : Measurable (fun z : ℝ × ℝ => z + (0, p₀)) := by fun_prop
    have hNadd : Measurable (fun z : ℝ × ℝ => z + (τ * p₀, p₀)) := by fun_prop
    change (M.map (fun z : ℝ × ℝ => z + (0, p₀))).map (freePhaseSpaceShear τ) =
      (M.map (freePhaseSpaceShear τ)).map (fun z : ℝ × ℝ => z + (τ * p₀, p₀))
    rw [Measure.map_map hsMeas hMadd, Measure.map_map hNadd hsMeas]
    congr 1
    funext z
    simp only [Function.comp_apply, freePhaseSpaceShear_apply, Prod.fst_add, Prod.snd_add]
    apply Prod.ext
    · change z.1 + 0 + τ * (z.2 + p₀) = z.1 + τ * z.2 + τ * p₀
      ring
    · rfl
  obtain ⟨hMmean, _⟩ := opticalPhaseSpaceTranslation_stats M (IsGaussian.memLp_two_id (μ := M)) (0, p₀)
  obtain ⟨hNmean, hCov⟩ := opticalPhaseSpaceTranslation_stats N (IsGaussian.memLp_two_id (μ := N)) (τ * p₀, p₀)
  obtain ⟨hMu, hMp, _, _, _⟩ := gaussian_phase_pair_actual_moments s β r
  obtain ⟨_, _, hNu, hNp, _, _, _, _⟩ := gaussianFreeShear_exact_law s β τ r hs
  have hM'u := hMmean (ContinuousLinearMap.fst ℝ ℝ ℝ)
  have hM'p := hMmean (ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hN'u := hNmean (ContinuousLinearMap.fst ℝ ℝ ℝ)
  have hN'p := hNmean (ContinuousLinearMap.snd ℝ ℝ ℝ)
  change (∫ z : ℝ × ℝ, z.1 ∂M') = (∫ z : ℝ × ℝ, z.1 ∂M) + 0 at hM'u
  change (∫ z : ℝ × ℝ, z.2 ∂M') = (∫ z : ℝ × ℝ, z.2 ∂M) + p₀ at hM'p
  change (∫ z : ℝ × ℝ, z.1 ∂N.map (fun z : ℝ × ℝ => z + (τ * p₀, p₀))) = (∫ z : ℝ × ℝ, z.1 ∂N) + τ * p₀ at hN'u
  change (∫ z : ℝ × ℝ, z.2 ∂N.map (fun z : ℝ × ℝ => z + (τ * p₀, p₀))) = (∫ z : ℝ × ℝ, z.2 ∂N) + p₀ at hN'p
  change (∫ z : ℝ × ℝ, z.1 ∂M) = 0 at hMu
  change (∫ z : ℝ × ℝ, z.2 ∂M) = 0 at hMp
  change (∫ z : ℝ × ℝ, z.1 ∂N) = 0 at hNu
  change (∫ z : ℝ × ℝ, z.2 ∂N) = 0 at hNp
  rw [hMu, zero_add] at hM'u
  rw [hMp, zero_add] at hM'p
  rw [← hN', hNu, zero_add] at hN'u
  rw [← hN', hNp, zero_add] at hN'p
  refine ⟨?_, hDensity, hM'u, hM'p, hN', hN'u, hN'p, ?_⟩
  · intro u p
    change opticalKernelWigner T (fun x y => continuousKernel (gaussianReal 0 r) Ft (x, y)) u p = _
    rw [show Ft = phaseMultiply (fun x => p₀ * x) F from rfl, opticalKernelWigner_uniformTilt]
    have h := gaussian_phase_fourier_density s β I₀ r hs hI u (p - p₀)
    simpa only [gaussianPhaseWigner, opticalKernelWigner, one_div, Complex.ofReal_inv] using h
  · intro L Q
    change cov[L, Q; N'] = cov[L, Q; N]
    rw [hN']
    exact hCov L Q

end MathLibrary.OpticalCoherence
