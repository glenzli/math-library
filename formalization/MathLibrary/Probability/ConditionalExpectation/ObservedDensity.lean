import Mathlib.Probability.Kernel.WithDensity
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

open MeasureTheory ProbabilityTheory Set
open scoped MeasureTheory ENNReal ProbabilityTheory

namespace MathLibrary.Probability

noncomputable section

local notation "λ₁" => (volume : Measure ℝ)

/-- The marginal density obtained by integrating the unobserved coordinate. -/
def observation_marginal (f : ℝ × ℝ → ℝ≥0∞) (y : ℝ) : ℝ≥0∞ :=
  ∫⁻ x, f (x, y) ∂λ₁

private theorem measurable_observation_marginal {f : ℝ × ℝ → ℝ≥0∞} (hf : Measurable f) :
    Measurable (observation_marginal f) :=
  hf.lintegral_prod_left' (μ := λ₁)

private def valid_observation (f : ℝ × ℝ → ℝ≥0∞) : Set ℝ :=
  {y | observation_marginal f y ≠ 0 ∧ observation_marginal f y ≠ ∞}

private theorem measurableSet_valid_observation {f : ℝ × ℝ → ℝ≥0∞} (hf : Measurable f) :
    MeasurableSet (valid_observation f) := by
  have hg := measurable_observation_marginal hf
  exact (measurableSet_eq_fun hg measurable_const).compl.inter (measurableSet_eq_fun hg measurable_const).compl

private theorem measurable_normalized_density {f : ℝ × ℝ → ℝ≥0∞} (hf : Measurable f) :
    Measurable (Function.uncurry fun y x ↦ f (x, y) / observation_marginal f y) :=
  (hf.comp measurable_swap).div ((measurable_observation_marginal hf).comp measurable_fst)

/-- The density-ratio conditional kernel, with a fixed point mass at unusable observations. -/
def observed_density_kernel (f : ℝ × ℝ → ℝ≥0∞) (hf : Measurable f) : Kernel ℝ ℝ := by
  classical
  exact Kernel.piecewise (measurableSet_valid_observation hf)
    (Kernel.withDensity (Kernel.const ℝ λ₁) fun y x ↦ f (x, y) / observation_marginal f y)
    (Kernel.const ℝ (Measure.dirac 0))

/-- At every observation with positive finite marginal, this kernel is the normalized density. -/
theorem observed_density_kernel_of_valid {f : ℝ × ℝ → ℝ≥0∞} (hf : Measurable f) (y : ℝ)
    (h0 : observation_marginal f y ≠ 0) (hTop : observation_marginal f y ≠ ∞) :
    observed_density_kernel f hf y =
      λ₁.withDensity (fun x ↦ f (x, y) / observation_marginal f y) := by
  classical
  have hy : y ∈ valid_observation f := ⟨h0, hTop⟩
  unfold observed_density_kernel
  rw [Kernel.piecewise_apply, if_pos hy,
    Kernel.withDensity_apply _ (measurable_normalized_density hf), Kernel.const_apply]

/-- At zero or infinite marginal, the chosen version is the point mass at zero. -/
theorem observed_density_kernel_of_invalid {f : ℝ × ℝ → ℝ≥0∞} (hf : Measurable f) (y : ℝ)
    (h : observation_marginal f y = 0 ∨ observation_marginal f y = ∞) :
    observed_density_kernel f hf y = Measure.dirac 0 := by
  classical
  have hy : y ∉ valid_observation f := fun hyv ↦ h.elim hyv.1 hyv.2
  unfold observed_density_kernel
  rw [Kernel.piecewise_apply, if_neg hy, Kernel.const_apply]

/-- The density-ratio construction is a probability kernel at every observation. -/
theorem isMarkovKernel_observed_density_kernel {f : ℝ × ℝ → ℝ≥0∞} (hf : Measurable f) :
    IsMarkovKernel (observed_density_kernel f hf) := by
  refine ⟨fun y ↦ ⟨?_⟩⟩
  by_cases h0 : observation_marginal f y = 0
  · rw [observed_density_kernel_of_invalid hf y (Or.inl h0)]
    exact measure_univ
  by_cases hTop : observation_marginal f y = ∞
  · rw [observed_density_kernel_of_invalid hf y (Or.inr hTop)]
    exact measure_univ
  rw [observed_density_kernel_of_valid hf y h0 hTop, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ]
  simp only [div_eq_mul_inv]
  have hSection : Measurable (fun x : ℝ ↦ f (x, y)) := hf.comp measurable_prodMk_right
  rw [lintegral_mul_const _ hSection]
  exact ENNReal.mul_inv_cancel h0 hTop

/-- The law of the observed coordinate integrates the joint density over the other coordinate. -/
theorem map_snd_withDensity_eq_observation_marginal {f : ℝ × ℝ → ℝ≥0∞}
    (hf : Measurable f) :
    ((λ₁.prod λ₁).withDensity f).map Prod.snd = λ₁.withDensity (observation_marginal f) := by
  classical
  ext B hB
  have hpre : MeasurableSet (Prod.snd ⁻¹' B : Set (ℝ × ℝ)) := measurable_snd hB
  rw [Measure.map_apply measurable_snd hB, withDensity_apply _ hpre, withDensity_apply _ hB,
    ← lintegral_indicator hpre, ← lintegral_indicator hB,
    lintegral_prod_symm' _ (hf.indicator hpre)]
  apply lintegral_congr
  intro y
  by_cases hy : y ∈ B <;> simp [hy, observation_marginal, Set.indicator]

private theorem lintegral_observation_marginal {f : ℝ × ℝ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ y, observation_marginal f y ∂λ₁) = ∫⁻ z, f z ∂λ₁.prod λ₁ :=
  (lintegral_prod_symm' f hf).symm

/-- The invalid marginal values occur with probability zero under the observed law. -/
theorem ae_valid_observation_marginal {f : ℝ × ℝ → ℝ≥0∞} (hf : Measurable f)
    (hNorm : (∫⁻ z, f z ∂λ₁.prod λ₁) = 1) :
    ∀ᵐ y ∂λ₁.withDensity (observation_marginal f),
      observation_marginal f y ≠ 0 ∧ observation_marginal f y ≠ ∞ := by
  have hMeas := measurable_observation_marginal hf
  have hFinite : (∫⁻ y, observation_marginal f y ∂λ₁) ≠ ∞ := by
    rw [lintegral_observation_marginal hf, hNorm]
    exact ENNReal.one_ne_top
  apply (ae_withDensity_iff hMeas).2
  filter_upwards [ae_lt_top hMeas hFinite] with y hy h0
  exact ⟨h0, hy.ne⟩

/-- Integrating the density-ratio kernel against the observed marginal recovers the joint law,
with the observed coordinate first. -/
theorem compProd_observed_density_kernel {f : ℝ × ℝ → ℝ≥0∞} (hf : Measurable f)
    (hNorm : (∫⁻ z, f z ∂λ₁.prod λ₁) = 1) :
    (λ₁.withDensity (observation_marginal f)) ⊗ₘ observed_density_kernel f hf =
      ((λ₁.prod λ₁).withDensity f).map Prod.swap := by
  classical
  have hMarginalIntegral : (∫⁻ y, observation_marginal f y ∂λ₁) = 1 := by
    rw [lintegral_observation_marginal hf, hNorm]
  haveI : IsProbabilityMeasure (λ₁.withDensity (observation_marginal f)) :=
    ⟨by rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, hMarginalIntegral]⟩
  haveI : IsMarkovKernel (observed_density_kernel f hf) := isMarkovKernel_observed_density_kernel hf
  have hMarginalMeas := measurable_observation_marginal hf
  have hFinite : ∀ᵐ y ∂λ₁, observation_marginal f y < ∞ :=
    ae_lt_top hMarginalMeas (by rw [hMarginalIntegral]; exact ENNReal.one_ne_top)
  ext s hs
  have hSwap : MeasurableSet (Prod.swap ⁻¹' s : Set (ℝ × ℝ)) := measurable_swap hs
  have hKernel : Measurable (fun y ↦ observed_density_kernel f hf y (Prod.mk y ⁻¹' s)) :=
    Kernel.measurable_kernel_prodMk_left hs
  rw [Measure.compProd_apply hs,
    lintegral_withDensity_eq_lintegral_mul _ hMarginalMeas hKernel,
    Measure.map_apply measurable_swap hs, withDensity_apply _ hSwap, ← lintegral_indicator hSwap,
    lintegral_prod_symm' _ (hf.indicator hSwap)]
  apply lintegral_congr_ae
  filter_upwards [hFinite] with y hy
  let sectionSet : Set ℝ := Prod.mk y ⁻¹' s
  have ht : MeasurableSet sectionSet := measurable_prodMk_left hs
  have hIndicator : (fun x ↦ (Prod.swap ⁻¹' s).indicator f (x, y)) =
      sectionSet.indicator (fun x ↦ f (x, y)) := by
    funext x
    by_cases hx : (y, x) ∈ s <;> simp [sectionSet, hx]
  change observation_marginal f y * observed_density_kernel f hf y sectionSet =
    ∫⁻ x, (Prod.swap ⁻¹' s).indicator f (x, y) ∂λ₁
  rw [hIndicator, lintegral_indicator ht]
  by_cases h0 : observation_marginal f y = 0
  · have hLe : (∫⁻ x in sectionSet, f (x, y) ∂λ₁) ≤ observation_marginal f y :=
      setLIntegral_le_lintegral sectionSet (fun x ↦ f (x, y))
    have hz : (∫⁻ x in sectionSet, f (x, y) ∂λ₁) = 0 :=
      le_antisymm (h0 ▸ hLe) (zero_le _)
    rw [h0, zero_mul, hz]
  rw [observed_density_kernel_of_valid hf y h0 hy.ne, withDensity_apply _ ht]
  have hSlice : Measurable (fun x : ℝ ↦ f (x, y)) := hf.comp measurable_prodMk_right
  simp only [div_eq_mul_inv]
  rw [lintegral_mul_const _ hSlice]
  calc
    _ = (∫⁻ x in sectionSet, f (x, y) ∂λ₁) *
          (observation_marginal f y * (observation_marginal f y)⁻¹) := by ac_rfl
    _ = _ := by rw [ENNReal.mul_inv_cancel h0 hy.ne, mul_one]

/-- The explicit density-ratio kernel agrees with the conditional distribution almost everywhere
for any realization of the specified joint density. -/
theorem observed_density_kernel_ae_eq_condDistrib {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X Y : Ω → ℝ}
    {f : ℝ × ℝ → ℝ≥0∞} (hf : Measurable f) (hX : Measurable X) (hY : Measurable Y)
    (hLaw : μ.map (fun ω ↦ (X ω, Y ω)) = (λ₁.prod λ₁).withDensity f) :
    observed_density_kernel f hf =ᵐ[μ.map Y] condDistrib X Y μ := by
  have hMass := congrArg (fun ν : Measure (ℝ × ℝ) ↦ ν univ) hLaw
  change μ.map (fun ω ↦ (X ω, Y ω)) univ = ((λ₁.prod λ₁).withDensity f) univ at hMass
  rw [Measure.map_apply (hX.prodMk hY) MeasurableSet.univ, preimage_univ, measure_univ,
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at hMass
  have hMarginal : μ.map Y = λ₁.withDensity (observation_marginal f) := by
    rw [← map_snd_withDensity_eq_observation_marginal hf, ← hLaw,
      Measure.map_map measurable_snd (hX.prodMk hY)]
    rfl
  haveI : IsMarkovKernel (observed_density_kernel f hf) := isMarkovKernel_observed_density_kernel hf
  apply Kernel.ae_eq_of_compProd_eq
  rw [compProd_map_condDistrib hX.aemeasurable, hMarginal,
    compProd_observed_density_kernel hf hMass.symm, ← hLaw,
    Measure.map_map measurable_swap (hX.prodMk hY)]
  rfl

/-- The density kernel evaluated on a Borel set gives its conditional event probability. -/
theorem condExp_indicator_ae_eq_observed_density_kernel {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X Y : Ω → ℝ}
    {f : ℝ × ℝ → ℝ≥0∞} (hf : Measurable f) (hX : Measurable X) (hY : Measurable Y)
    (hLaw : μ.map (fun ω ↦ (X ω, Y ω)) = (λ₁.prod λ₁).withDensity f)
    {A : Set ℝ} (hA : MeasurableSet A) :
    μ[(X ⁻¹' A).indicator (fun _ ↦ (1 : ℝ)) | (borel ℝ).comap Y] =ᵐ[μ]
      fun ω ↦ (observed_density_kernel f hf (Y ω) A).toReal := by
  have hVersions := ae_of_ae_map hY.aemeasurable
    (observed_density_kernel_ae_eq_condDistrib hf hX hY hLaw)
  refine (condDistrib_ae_eq_condExp hY hX hA).symm.trans ?_
  filter_upwards [hVersions] with ω hω
  rw [hω, measureReal_def]

/-- The conditional mean of an integrable function is its mean under the explicit density kernel.
The kernel integrals are absolutely integrable at almost every realized observation. -/
theorem condExp_ae_eq_integral_observed_density_kernel {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X Y : Ω → ℝ}
    {f : ℝ × ℝ → ℝ≥0∞} (hf : Measurable f) (hX : Measurable X) (hY : Measurable Y)
    (hLaw : μ.map (fun ω ↦ (X ω, Y ω)) = (λ₁.prod λ₁).withDensity f)
    {g : ℝ → ℝ} (hg : Measurable g) (hgInt : Integrable (g ∘ X) μ) :
    (∀ᵐ ω ∂μ, Integrable g (observed_density_kernel f hf (Y ω))) ∧
      μ[g ∘ X | (borel ℝ).comap Y] =ᵐ[μ]
        fun ω ↦ ∫ x, g x ∂observed_density_kernel f hf (Y ω) := by
  have hVersions := ae_of_ae_map hY.aemeasurable
    (observed_density_kernel_ae_eq_condDistrib hf hX hY hLaw)
  have hJoint : Integrable (fun xy : ℝ × ℝ ↦ g xy.2) (μ.map (fun ω ↦ (Y ω, X ω))) := by
    change Integrable (g ∘ Prod.snd) (μ.map (fun ω ↦ (Y ω, X ω)))
    rw [integrable_map_measure (hg.comp measurable_snd).aestronglyMeasurable
      (hY.prodMk hX).aemeasurable]
    exact hgInt
  have hRows := (hJoint.aestronglyMeasurable.ae_integrable_condDistrib_map_iff
    hX.aemeasurable).mpr hJoint
  constructor
  · filter_upwards [hVersions, ae_of_ae_map hY.aemeasurable hRows.1] with ω hω hInt
    rw [hω]
    exact hInt
  · refine (condExp_ae_eq_integral_condDistrib hY hX.aemeasurable hg.stronglyMeasurable hgInt).trans ?_
    filter_upwards [hVersions] with ω hω
    rw [hω]

end

end MathLibrary.Probability
