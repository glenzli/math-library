import MathLibrary.OpticalCoherence.SumDifferencePortExposure
import MathLibrary.OpticalCoherence.SplitExposurePhotocount
import MathLibrary.OpticalCoherence.MixedPoissonSimpleExamples

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal ProbabilityTheory

noncomputable section
namespace MathLibrary.OpticalCoherence

/-- Separate Poisson draws conditional on the two actual exposure rates. -/
def pairedExposurePoissonKernel : Kernel (NNReal × NNReal) (ℕ × ℕ) :=
  ((exposurePoissonKernel 1).comap Prod.fst measurable_fst) ×ₖ
    ((exposurePoissonKernel 1).comap Prod.snd measurable_snd)

instance pairedExposurePoissonKernel_markov : IsMarkovKernel pairedExposurePoissonKernel := by
  unfold pairedExposurePoissonKernel
  infer_instance

theorem pairedExposurePoissonKernel_apply (x : NNReal × NNReal) :
    pairedExposurePoissonKernel x = (poissonMeasure x.1).prod (poissonMeasure x.2) := by
  rw [pairedExposurePoissonKernel, Kernel.prod_apply, Kernel.comap_apply, Kernel.comap_apply]
  change (poissonMeasure (1 * x.1)).prod (poissonMeasure (1 * x.2)) = _
  simp

/-- The joint measured count law averaged over the two exposure rates. -/
def pairedExposurePhotocountLaw (ν : Measure (NNReal × NNReal)) : Measure (ℕ × ℕ) :=
  pairedExposurePoissonKernel ∘ₘ ν

instance pairedExposurePhotocountLaw_prob (ν : Measure (NNReal × NNReal)) [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (pairedExposurePhotocountLaw ν) := by
  unfold pairedExposurePhotocountLaw
  infer_instance

private theorem unitExposurePoisson_mixed (ν : Measure NNReal) [IsProbabilityMeasure ν] :
    exposurePoissonKernel 1 ∘ₘ ν = mixedPoissonMeasure ν := by
  apply Measure.ext_of_singleton
  intro n
  rw [Measure.bind_apply (measurableSet_singleton n) (exposurePoissonKernel 1).aemeasurable, mixedPoisson_singleton]
  apply lintegral_congr
  intro x
  change poissonMeasure (1 * x) {n} = _
  rw [one_mul, poissonMeasure, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    poissonPMFReal_ofReal_eq_poissonPMF]

private theorem paired_count_marginal_moments {ν : Measure (NNReal × NNReal)} [IsProbabilityMeasure ν]
    (ρ : Measure (ℕ × ℕ)) (q : NNReal × NNReal → NNReal) (n : ℕ × ℕ → ℕ)
    (hq : Measurable q) (hn : Measurable n)
    (hMap : letI := Measure.isProbabilityMeasure_map (μ := ν) hq.aemeasurable
      ρ.map n = mixedPoissonMeasure (ν.map q))
    (hQ : MemLp (fun x => (q x : ℝ)) 2 ν) :
    MemLp (fun k => (n k : ℝ)) 2 ρ ∧
    (∫ k, (n k : ℝ) ∂ρ) = (∫ x, (q x : ℝ) ∂ν) ∧
    Var[fun k => (n k : ℝ); ρ] = (∫ x, (q x : ℝ) ∂ν) + Var[fun x => (q x : ℝ); ν] := by
  letI := Measure.isProbabilityMeasure_map (μ := ν) hq.aemeasurable
  have hCast : Measurable (fun k : ℕ => (k : ℝ)) := Measurable.of_discrete
  have hRate : MemLp (fun x : NNReal => (x : ℝ)) 2 (ν.map q) :=
    (memLp_map_measure_iff NNReal.continuous_coe.aestronglyMeasurable hq.aemeasurable).mpr hQ
  have hCount := (mixed_poisson_memLp_two_iff (ν.map q)).mpr hRate
  have hLp := (memLp_map_measure_iff hCast.aestronglyMeasurable hn.aemeasurable).mp (hMap.symm ▸ hCount)
  have hMean : (∫ k, (n k : ℝ) ∂ρ) = (∫ x, (q x : ℝ) ∂ν) := by
    rw [← integral_map hn.aemeasurable hCast.aestronglyMeasurable, hMap, mixed_poisson_real_mean,
      integral_map hq.aemeasurable NNReal.continuous_coe.aestronglyMeasurable]
  have hVar := (mixed_poisson_actual_variance (ν.map q) hCount).1.trans
    (mixed_poisson_actual_variance (ν.map q) hCount).2.1
  rw [← hMap, variance_map hCast.aemeasurable hn.aemeasurable,
    integral_map hn.aemeasurable hCast.aestronglyMeasurable,
    variance_map NNReal.continuous_coe.measurable.aemeasurable hq.aemeasurable] at hVar
  rw [hMean] at hVar
  exact ⟨hLp, hMean, sub_eq_iff_eq_add'.mp hVar⟩

private theorem poisson_first_nonnegative_integral (x : NNReal) :
    (∫⁻ k : ℕ, ENNReal.ofReal (k : ℝ) ∂poissonMeasure x) = ENNReal.ofReal (x : ℝ) := by
  rw [← fixed_intensity_poisson, mixed_poisson_first_lintegral,
    lintegral_dirac' _ (by fun_prop)]

private theorem pairedExposurePhotocount_cross (ν : Measure (NNReal × NNReal)) :
    (∫ k : ℕ × ℕ, (k.1 : ℝ) * (k.2 : ℝ) ∂pairedExposurePhotocountLaw ν) =
      ∫ x : NNReal × NNReal, (x.1 : ℝ) * (x.2 : ℝ) ∂ν := by
  unfold pairedExposurePhotocountLaw
  rw [integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall fun k : ℕ × ℕ => mul_nonneg (Nat.cast_nonneg k.1) (Nat.cast_nonneg k.2)) (by fun_prop),
    integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall fun x : NNReal × NNReal => mul_nonneg x.1.coe_nonneg x.2.coe_nonneg) (by fun_prop),
    Measure.lintegral_bind pairedExposurePoissonKernel.aemeasurable (by fun_prop)]
  congr 1
  apply lintegral_congr
  intro x
  rw [pairedExposurePoissonKernel_apply]
  simp_rw [ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  have hNat : Measurable (fun k : ℕ => ENNReal.ofReal (k : ℝ)) := Measurable.of_discrete
  rw [lintegral_prod_mul hNat.aemeasurable hNat.aemeasurable, poisson_first_nonnegative_integral,
    poisson_first_nonnegative_integral, ← ENNReal.ofReal_mul x.1.coe_nonneg]

/-- The two rates may differ at every exposure. The covariance of the counts
equals the covariance of the rates in the actual product-kernel mixture. -/
theorem pairedExposurePhotocount_moments (ν : Measure (NNReal × NNReal)) [IsProbabilityMeasure ν]
    (hQ₁ : MemLp (fun x : NNReal × NNReal => (x.1 : ℝ)) 2 ν)
    (hQ₂ : MemLp (fun x : NNReal × NNReal => (x.2 : ℝ)) 2 ν) :
    let ρ := pairedExposurePhotocountLaw ν
    let Q₁ := fun x : NNReal × NNReal => (x.1 : ℝ)
    let Q₂ := fun x : NNReal × NNReal => (x.2 : ℝ)
    let N₁ := fun k : ℕ × ℕ => (k.1 : ℝ)
    let N₂ := fun k : ℕ × ℕ => (k.2 : ℝ)
    (∫ k, N₁ k ∂ρ) = (∫ x, Q₁ x ∂ν) ∧ (∫ k, N₂ k ∂ρ) = (∫ x, Q₂ x ∂ν) ∧
    Var[N₁; ρ] = (∫ x, Q₁ x ∂ν) + Var[Q₁; ν] ∧ Var[N₂; ρ] = (∫ x, Q₂ x ∂ν) + Var[Q₂; ν] ∧
    cov[N₁, N₂; ρ] = cov[Q₁, Q₂; ν] := by
  let ρ := pairedExposurePhotocountLaw ν
  letI := Measure.isProbabilityMeasure_map (μ := ν) (measurable_fst : Measurable (Prod.fst : NNReal × NNReal → NNReal)).aemeasurable
  letI := Measure.isProbabilityMeasure_map (μ := ν) (measurable_snd : Measurable (Prod.snd : NNReal × NNReal → NNReal)).aemeasurable
  have hMap₁ : ρ.map Prod.fst = mixedPoissonMeasure (ν.map Prod.fst) := by
    unfold ρ pairedExposurePhotocountLaw pairedExposurePoissonKernel
    rw [Measure.map_comp _ _ measurable_fst, ← Kernel.fst_eq, Kernel.fst_prod,
      ← Kernel.comp_deterministic_eq_comap, ← Measure.comp_assoc, Measure.deterministic_comp_eq_map]
    exact unitExposurePoisson_mixed _
  have hMap₂ : ρ.map Prod.snd = mixedPoissonMeasure (ν.map Prod.snd) := by
    unfold ρ pairedExposurePhotocountLaw pairedExposurePoissonKernel
    rw [Measure.map_comp _ _ measurable_snd, ← Kernel.snd_eq, Kernel.snd_prod,
      ← Kernel.comp_deterministic_eq_comap, ← Measure.comp_assoc, Measure.deterministic_comp_eq_map]
    exact unitExposurePoisson_mixed _
  obtain ⟨hLp₁, hMean₁, hVar₁⟩ := paired_count_marginal_moments ρ Prod.fst Prod.fst
    measurable_fst measurable_fst hMap₁ hQ₁
  obtain ⟨hLp₂, hMean₂, hVar₂⟩ := paired_count_marginal_moments ρ Prod.snd Prod.snd
    measurable_snd measurable_snd hMap₂ hQ₂
  refine ⟨hMean₁, hMean₂, hVar₁, hVar₂, ?_⟩
  rw [covariance_eq_sub hLp₁ hLp₂, covariance_eq_sub hQ₁ hQ₂]
  change (∫ k : ℕ × ℕ, (k.1 : ℝ) * (k.2 : ℝ) ∂ρ) - _ = _
  rw [pairedExposurePhotocount_cross, hMean₁, hMean₂]
  rfl

variable {Ω : Type*} [MeasurableSpace Ω]

private def sumDifferencePortRates (a : ℂ) (Z : Ω → ℂ) (ω : Ω) : NNReal × NNReal :=
  (Real.toNNReal (sumDifferencePortExposure a Z ω), Real.toNNReal (sumDifferencePortExposure (-a) Z ω))

/-- The two shot-counts using the sum and difference of the same actual field. -/
def sumDifferencePhotocountLaw (μ : Measure Ω) (a : ℂ) (Z : Ω → ℂ) : Measure (ℕ × ℕ) :=
  pairedExposurePhotocountLaw (μ.map (sumDifferencePortRates a Z))

/-- Math Workspace anchor: h-d748ede42d0cb855.
Math Workspace anchor: h-3a9bb561ee31850f.
Exercise 15.3, for the actual two exposures and their conditionally independent counts. -/
theorem sumDifferencePhotocount_exercise {μ : Measure Ω} {Z : Ω → ℂ} (hZ : HasGaussianLaw Z μ)
    (hZ₀ : ∫ ω, Z ω ∂μ = 0) (hJ : opticalPseudoCorrelation μ Z Z = 0) (hI : intensity μ Z = 2)
    (a : ℂ) (ha : ‖a‖ ^ 2 = 3) :
    let Q₁ := sumDifferencePortExposure a Z
    let Q₂ := sumDifferencePortExposure (-a) Z
    let ρ := sumDifferencePhotocountLaw μ a Z
    let N₁ := fun k : ℕ × ℕ => (k.1 : ℝ)
    let N₂ := fun k : ℕ × ℕ => (k.2 : ℝ)
    (∫ ω, Q₁ ω ∂μ) = 5 / 2 ∧ (∫ ω, Q₂ ω ∂μ) = 5 / 2 ∧
    Var[Q₁; μ] = 4 ∧ Var[Q₂; μ] = 4 ∧ cov[Q₁, Q₂; μ] = -2 ∧
    (∫ k, N₁ k ∂ρ) = 5 / 2 ∧ (∫ k, N₂ k ∂ρ) = 5 / 2 ∧
    Var[N₁; ρ] = 13 / 2 ∧ Var[N₂; ρ] = 13 / 2 ∧ cov[N₁, N₂; ρ] = -2 := by
  letI := hZ.isProbabilityMeasure
  let Q₁ := sumDifferencePortExposure a Z
  let Q₂ := sumDifferencePortExposure (-a) Z
  let r := sumDifferencePortRates a Z
  let ν := μ.map r
  let R₁ (x : NNReal × NNReal) : ℝ := x.1
  let R₂ (x : NNReal × NNReal) : ℝ := x.2
  have hLp₁ : MemLp Q₁ 2 μ := sumDifferencePortExposure_memLp hZ a
  have hLp₂ : MemLp Q₂ 2 μ := sumDifferencePortExposure_memLp hZ (-a)
  have hr : AEMeasurable r μ :=
    (continuous_real_toNNReal.measurable.comp_aemeasurable hLp₁.aemeasurable).prodMk
      (continuous_real_toNNReal.measurable.comp_aemeasurable hLp₂.aemeasurable)
  letI : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map hr
  have hId₁ : R₁ ∘ r = Q₁ :=
    funext fun ω => Real.coe_toNNReal _ (by dsimp [Q₁, sumDifferencePortExposure]; positivity)
  have hId₂ : R₂ ∘ r = Q₂ :=
    funext fun ω => Real.coe_toNNReal _ (by dsimp [Q₂, sumDifferencePortExposure]; positivity)
  have hMeas₁ : StronglyMeasurable R₁ := by fun_prop
  have hMeas₂ : StronglyMeasurable R₂ := by fun_prop
  have hLr₁ := (memLp_map_measure_iff hMeas₁.aestronglyMeasurable hr).mpr (hId₁.symm ▸ hLp₁)
  have hLr₂ := (memLp_map_measure_iff hMeas₂.aestronglyMeasurable hr).mpr (hId₂.symm ▸ hLp₂)
  have hNegA : ‖-a‖ ^ 2 = 3 := by rw [norm_neg, ha]
  have hExpected₁ : (∫ ω, Q₁ ω ∂μ) = 5 / 2 := by rw [sumDifferencePortExposure_mean hZ hZ₀, hI, ha]; norm_num
  have hExpected₂ : (∫ ω, Q₂ ω ∂μ) = 5 / 2 := by rw [sumDifferencePortExposure_mean hZ hZ₀, hI, hNegA]; norm_num
  have hVar₁ : Var[Q₁; μ] = 4 := by rw [sumDifferencePortExposure_variance hZ hZ₀ hJ (by norm_num) hI, ha]; norm_num
  have hVar₂ : Var[Q₂; μ] = 4 := by rw [sumDifferencePortExposure_variance hZ hZ₀ hJ (by norm_num) hI, hNegA]; norm_num
  have hCov : cov[Q₁, Q₂; μ] = -2 := by
    rw [(sumDifferencePortExposure_covariance_source hZ hZ₀ hJ (by norm_num) hI a).1, ha]
    norm_num
  have hM := pairedExposurePhotocount_moments ν hLr₁ hLr₂
  dsimp only [ν] at hM
  rw [integral_map hr hMeas₁.aestronglyMeasurable, integral_map hr hMeas₂.aestronglyMeasurable,
    variance_map hMeas₁.measurable.aemeasurable hr, variance_map hMeas₂.measurable.aemeasurable hr,
    covariance_map hMeas₁.aestronglyMeasurable hMeas₂.aestronglyMeasurable hr] at hM
  change _ = (∫ ω, (R₁ ∘ r) ω ∂μ) ∧ _ = (∫ ω, (R₂ ∘ r) ω ∂μ) ∧
    _ = (∫ ω, (R₁ ∘ r) ω ∂μ) + Var[R₁ ∘ r; μ] ∧
    _ = (∫ ω, (R₂ ∘ r) ω ∂μ) + Var[R₂ ∘ r; μ] ∧ _ = cov[R₁ ∘ r, R₂ ∘ r; μ] at hM
  rw [hId₁, hId₂, hExpected₁, hExpected₂, hVar₁, hVar₂, hCov] at hM
  exact ⟨hExpected₁, hExpected₂, hVar₁, hVar₂, hCov, by norm_num at hM ⊢; exact hM⟩

end MathLibrary.OpticalCoherence
