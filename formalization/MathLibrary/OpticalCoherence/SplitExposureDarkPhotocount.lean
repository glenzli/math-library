import MathLibrary.OpticalCoherence.SplitExposurePhotocount

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal ProbabilityTheory

noncomputable section
namespace MathLibrary.OpticalCoherence

/-- The ideal split experiment and the two independent Poisson dark counts. -/
def darkPhotocountExperiment (μ : Measure NNReal) (η₁ η₂ d₁ d₂ : NNReal) : Measure ((ℕ × ℕ) × (ℕ × ℕ)) :=
  (splitExposurePhotocountLaw μ η₁ η₂).prod ((poissonMeasure d₁).prod (poissonMeasure d₂))

private theorem darkDetector_mixed (μ : Measure NNReal) [IsProbabilityMeasure μ] (η : NNReal) :
    letI : IsProbabilityMeasure (μ.map (fun x : NNReal => η * x)) :=
      Measure.isProbabilityMeasure_map (show Measurable (fun x : NNReal => η * x) from by fun_prop).aemeasurable
    exposurePoissonKernel η ∘ₘ μ = mixedPoissonMeasure (μ.map (fun x => η * x)) := by
  letI : IsProbabilityMeasure (μ.map (fun x : NNReal => η * x)) :=
    Measure.isProbabilityMeasure_map (show Measurable (fun x : NNReal => η * x) from by fun_prop).aemeasurable
  apply Measure.ext_of_singleton
  intro k
  have hGain : Measurable (fun x : NNReal => η * x) := by fun_prop
  rw [Measure.bind_apply (measurableSet_singleton k) (exposurePoissonKernel η).aemeasurable, mixedPoisson_singleton,
    lintegral_map (poisson_kernel_measurable k).ennreal_ofReal hGain]
  apply lintegral_congr
  intro x
  change (poissonMeasure (η * x)) {k} = ENNReal.ofReal (poissonPMFReal (η * x) k)
  rw [poissonMeasure, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), poissonPMFReal_ofReal_eq_poissonPMF]

private theorem darkDetector_ideal_memLp (μ : Measure NNReal) [IsProbabilityMeasure μ]
    (hQ : MemLp (fun x : NNReal => (x : ℝ)) 2 μ) (η : NNReal) :
    MemLp (fun k : ℕ => (k : ℝ)) 2 (exposurePoissonKernel η ∘ₘ μ) := by
  let f := fun x : NNReal => η * x
  have hf : AEMeasurable f μ := by fun_prop
  letI := Measure.isProbabilityMeasure_map hf
  have hScale : (fun x : NNReal => (x : ℝ)) ∘ f = fun x : NNReal => (η : ℝ) * (x : ℝ) := by funext x; rfl
  rw [darkDetector_mixed μ η]
  exact (mixed_poisson_memLp_two_iff (μ.map f)).mpr
    ((memLp_map_measure_iff NNReal.continuous_coe.aestronglyMeasurable hf).mpr
      (hScale.symm ▸ hQ.const_smul (η : ℝ)))

private theorem fixedDarkCount_moments (d : NNReal) :
    let N := fun k : ℕ => (k : ℝ)
    MemLp N 2 (poissonMeasure d) ∧ (∫ k, N k ∂poissonMeasure d) = (d : ℝ) ∧ Var[N; poissonMeasure d] = (d : ℝ) := by
  let r := fun x : NNReal => (x : ℝ)
  have hLaw : poissonMeasure d = mixedPoissonMeasure (Measure.dirac d) := by
    have h := darkDetector_mixed (Measure.dirac d) 1
    change (Measure.dirac d).bind (exposurePoissonKernel 1) = _ at h
    rw [Measure.dirac_bind (Kernel.measurable _)] at h
    simpa [exposurePoissonKernel] using h
  have hD : MemLp r 2 (Measure.dirac d) :=
    (memLp_two_iff_integrable_sq (by fun_prop)).mpr (integrable_dirac (by simp))
  have hLp := (mixed_poisson_memLp_two_iff (Measure.dirac d)).mpr hD
  have hMean := mixed_poisson_real_mean (Measure.dirac d)
  rw [integral_dirac] at hMean
  have hZero : Var[r; Measure.dirac d] = 0 := by
    rw [variance_eq_sub hD, integral_dirac, integral_dirac]
    exact sub_self _
  have h := mixed_poisson_actual_variance (Measure.dirac d) hLp
  have he := h.1.trans h.2.1
  rw [hMean, show Var[(fun x : NNReal => (x : ℝ)); Measure.dirac d] = 0 from hZero, sub_eq_zero] at he
  rw [hLaw]
  exact ⟨hLp, hMean, he⟩

private theorem dark_covariance_fst_snd {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} [IsProbabilityMeasure μ] {ν : Measure β} [IsProbabilityMeasure ν]
    {X : α → ℝ} {Y : β → ℝ} (hX : MemLp X 2 μ) (hY : MemLp Y 2 ν) :
    cov[fun p : α × β => X p.1, fun p : α × β => Y p.2; μ.prod ν] = 0 :=
  (indepFun_prod₀ hX.aemeasurable hY.aemeasurable).covariance_eq_zero (hX.comp_fst ν) (hY.comp_snd μ)

/-- Math Workspace anchor: h-22543f7086ab898b.
Math Workspace anchor: h-93b15235395b603f.
Exercise 14.5. Adding two independent dark Poisson counts changes each
marginal mean and variance by its dark rate, and preserves cross covariance. -/
theorem splitExposureDarkPhotocount_exercise (μ : Measure NNReal) [IsProbabilityMeasure μ] (η₁ η₂ d₁ d₂ : NNReal)
    (hη₁ : 0 < η₁) (hη₂ : 0 < η₂) (hQ : MemLp (fun x : NNReal => (x : ℝ)) 2 μ) :
    let ρ := splitExposurePhotocountLaw μ η₁ η₂
    let P := darkPhotocountExperiment μ η₁ η₂ d₁ d₂
    let Q := fun x : NNReal => (x : ℝ)
    let N₁ := fun p : ℕ × ℕ => (p.1 : ℝ)
    let N₂ := fun p : ℕ × ℕ => (p.2 : ℝ)
    let Y₁ := fun p : (ℕ × ℕ) × (ℕ × ℕ) => (p.1.1 + p.2.1 : ℕ)
    let Y₂ := fun p : (ℕ × ℕ) × (ℕ × ℕ) => (p.1.2 + p.2.2 : ℕ)
    let X₁ := fun p => (Y₁ p : ℝ)
    let X₂ := fun p => (Y₂ p : ℝ)
    (∫ p, X₁ p ∂P) = (∫ p, N₁ p ∂ρ) + (d₁ : ℝ) ∧
    (∫ p, X₂ p ∂P) = (∫ p, N₂ p ∂ρ) + (d₂ : ℝ) ∧
    Var[X₁; P] = Var[N₁; ρ] + (d₁ : ℝ) ∧ Var[X₂; P] = Var[N₂; ρ] + (d₂ : ℝ) ∧
    cov[X₁, X₂; P] = cov[N₁, N₂; ρ] ∧
    (0 < Var[Q; μ] →
      (((∫ p, X₁ p ∂P) - (d₁ : ℝ)) * ((∫ p, X₂ p ∂P) - (d₂ : ℝ))) / cov[X₁, X₂; P] =
        (∫ x, Q x ∂μ) ^ 2 / Var[Q; μ]) := by
  let ρ := splitExposurePhotocountLaw μ η₁ η₂
  let ν := (poissonMeasure d₁).prod (poissonMeasure d₂)
  let P := ρ.prod ν
  let N := fun k : ℕ => (k : ℝ)
  let N₁ := N ∘ (Prod.fst : ℕ × ℕ → ℕ)
  let N₂ := N ∘ (Prod.snd : ℕ × ℕ → ℕ)
  let X₁ := fun p : (ℕ × ℕ) × (ℕ × ℕ) => N₁ p.1 + N₁ p.2
  let X₂ := fun p : (ℕ × ℕ) × (ℕ × ℕ) => N₂ p.1 + N₂ p.2
  have hMap₁ : ρ.map Prod.fst = exposurePoissonKernel η₁ ∘ₘ μ := by
    unfold ρ splitExposurePhotocountLaw
    rw [Measure.map_comp _ _ measurable_fst, ← Kernel.fst_eq, Kernel.fst_prod]
  have hMap₂ : ρ.map Prod.snd = exposurePoissonKernel η₂ ∘ₘ μ := by
    unfold ρ splitExposurePhotocountLaw
    rw [Measure.map_comp _ _ measurable_snd, ← Kernel.snd_eq, Kernel.snd_prod]
  have hN : StronglyMeasurable N := by fun_prop
  have hN₁ : MemLp N₁ 2 ρ := (memLp_map_measure_iff hN.aestronglyMeasurable measurable_fst.aemeasurable).mp
    (hMap₁.symm ▸ darkDetector_ideal_memLp μ hQ η₁)
  have hN₂ : MemLp N₂ 2 ρ := (memLp_map_measure_iff hN.aestronglyMeasurable measurable_snd.aemeasurable).mp
    (hMap₂.symm ▸ darkDetector_ideal_memLp μ hQ η₂)
  obtain ⟨hDark₁, hMean₁, hVar₁⟩ := fixedDarkCount_moments d₁
  obtain ⟨hDark₂, hMean₂, hVar₂⟩ := fixedDarkCount_moments d₂
  have hD₁ : MemLp N₁ 2 ν := hDark₁.comp_fst _
  have hD₂ : MemLp N₂ 2 ν := hDark₂.comp_snd _
  have hDMean₁ : (∫ p, N₁ p ∂ν) = (d₁ : ℝ) := by
    change (∫ p : ℕ × ℕ, N p.1 ∂(poissonMeasure d₁).prod (poissonMeasure d₂)) = _
    simpa only [integral_fun_fst, probReal_univ, one_smul] using hMean₁
  have hDMean₂ : (∫ p, N₂ p ∂ν) = (d₂ : ℝ) := by
    change (∫ p : ℕ × ℕ, N p.2 ∂(poissonMeasure d₁).prod (poissonMeasure d₂)) = _
    simpa only [integral_fun_snd, probReal_univ, one_smul] using hMean₂
  have hDVar₁ : Var[N₁; ν] = (d₁ : ℝ) := by
    exact (measurePreserving_fst.variance_fun_comp hDark₁.aemeasurable).trans hVar₁
  have hDVar₂ : Var[N₂; ν] = (d₂ : ℝ) := by
    exact (measurePreserving_snd.variance_fun_comp hDark₂.aemeasurable).trans hVar₂
  have hXMean₁ : (∫ p, X₁ p ∂P) = (∫ p, N₁ p ∂ρ) + (d₁ : ℝ) := by
    unfold X₁ P
    rw [integral_add ((hN₁.comp_fst ν).integrable (by norm_num)) ((hD₁.comp_snd ρ).integrable (by norm_num))]
    simp only [integral_fun_fst, integral_fun_snd, probReal_univ, one_smul, hDMean₁]
  have hXMean₂ : (∫ p, X₂ p ∂P) = (∫ p, N₂ p ∂ρ) + (d₂ : ℝ) := by
    unfold X₂ P
    rw [integral_add ((hN₂.comp_fst ν).integrable (by norm_num)) ((hD₂.comp_snd ρ).integrable (by norm_num))]
    simp only [integral_fun_fst, integral_fun_snd, probReal_univ, one_smul, hDMean₂]
  have hXVar₁ : Var[X₁; P] = Var[N₁; ρ] + (d₁ : ℝ) :=
    (variance_add_prod hN₁ hD₁).trans (congrArg (Var[N₁; ρ] + ·) hDVar₁)
  have hXVar₂ : Var[X₂; P] = Var[N₂; ρ] + (d₂ : ℝ) :=
    (variance_add_prod hN₂ hD₂).trans (congrArg (Var[N₂; ρ] + ·) hDVar₂)
  have hCross : cov[X₁, X₂; P] = cov[N₁, N₂; ρ] := by
    let A₁ := N₁ ∘ (Prod.fst : (ℕ × ℕ) × (ℕ × ℕ) → ℕ × ℕ)
    let A₂ := N₂ ∘ (Prod.fst : (ℕ × ℕ) × (ℕ × ℕ) → ℕ × ℕ)
    let B₁ := N₁ ∘ (Prod.snd : (ℕ × ℕ) × (ℕ × ℕ) → ℕ × ℕ)
    let B₂ := N₂ ∘ (Prod.snd : (ℕ × ℕ) × (ℕ × ℕ) → ℕ × ℕ)
    have hA₁ : MemLp A₁ 2 P := hN₁.comp_fst ν
    have hA₂ : MemLp A₂ 2 P := hN₂.comp_fst ν
    have hB₁ : MemLp B₁ 2 P := hD₁.comp_snd ρ
    have hB₂ : MemLp B₂ 2 P := hD₂.comp_snd ρ
    have hAB : cov[A₁, B₂; P] = 0 := dark_covariance_fst_snd hN₁ hD₂
    have hBA : cov[B₁, A₂; P] = 0 := (covariance_comm B₁ A₂).trans (dark_covariance_fst_snd hN₂ hD₁)
    have hDD : cov[N₁, N₂; ν] = 0 := dark_covariance_fst_snd hDark₁ hDark₂
    have hBB : cov[B₁, B₂; P] = 0 := by
      have h : P.map Prod.snd = ν := measurePreserving_snd.map_eq
      exact (covariance_map_fun (μ := P) (Z := Prod.snd)
        (h.symm ▸ hD₁.aestronglyMeasurable) (h.symm ▸ hD₂.aestronglyMeasurable) measurable_snd.aemeasurable).symm.trans
        (by rw [h]; exact hDD)
    have hAA : cov[A₁, A₂; P] = cov[N₁, N₂; ρ] := by
      have h : P.map Prod.fst = ρ := measurePreserving_fst.map_eq
      exact (covariance_map_fun (μ := P) (Z := Prod.fst)
        (h.symm ▸ hN₁.aestronglyMeasurable) (h.symm ▸ hN₂.aestronglyMeasurable) measurable_fst.aemeasurable).symm.trans
        (by rw [h])
    change cov[A₁ + B₁, A₂ + B₂; P] = _
    rw [covariance_add_left hA₁ hB₁ (hA₂.add hB₂), covariance_add_right hA₁ hA₂ hB₂,
      covariance_add_right hB₁ hA₂ hB₂, hAA, hAB, hBA, hBB, add_zero, add_zero, add_zero]
  have hX₁ : (fun p : (ℕ × ℕ) × (ℕ × ℕ) => ((p.1.1 + p.2.1 : ℕ) : ℝ)) = X₁ := by
    funext p; exact Nat.cast_add _ _
  have hX₂ : (fun p : (ℕ × ℕ) × (ℕ × ℕ) => ((p.1.2 + p.2.2 : ℕ) : ℝ)) = X₂ := by
    funext p; exact Nat.cast_add _ _
  dsimp only
  rw [hX₁, hX₂]
  refine ⟨hXMean₁, hXMean₂, hXVar₁, hXVar₂, hCross, ?_⟩
  intro hV
  change (((∫ p, X₁ p ∂P) - (d₁ : ℝ)) * ((∫ p, X₂ p ∂P) - (d₂ : ℝ))) / cov[X₁, X₂; P] = _
  rw [hCross, hXMean₁, hXMean₂, add_sub_cancel_right, add_sub_cancel_right]
  exact (splitExposure_effective_modes_source μ η₁ η₂ hη₁ hη₂ hQ hV).2

end MathLibrary.OpticalCoherence
