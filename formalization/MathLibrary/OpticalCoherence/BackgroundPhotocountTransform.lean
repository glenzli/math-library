import MathLibrary.OpticalCoherence.CountableThermalPhotocount
import MathLibrary.OpticalCoherence.DisplacedGaussianExposureCumulants

open MeasureTheory ProbabilityTheory Filter Set InnerProductSpace
open scoped NNReal ProbabilityTheory Topology

noncomputable section
namespace MathLibrary.OpticalCoherence

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- The ideal count law for an actual exposure and a fixed dark rate. -/
def backgroundPhotocountLaw (Q : Ω → ℝ) (hQ : AEMeasurable Q μ) (η dark : NNReal) : Measure ℕ :=
  let R := fun ω => dark + η * Real.toNNReal (Q ω)
  let hR : AEMeasurable R μ := aemeasurable_const.add
    (aemeasurable_const.mul (continuous_real_toNNReal.measurable.comp_aemeasurable hQ))
  letI := Measure.isProbabilityMeasure_map hR
  mixedPoissonMeasure (μ.map R)

instance backgroundPhotocountLaw_prob (Q : Ω → ℝ) (hQ : AEMeasurable Q μ) (η dark : NNReal) :
    IsProbabilityMeasure (backgroundPhotocountLaw Q hQ η dark) := by
  unfold backgroundPhotocountLaw
  infer_instance

theorem backgroundPhotocount_pgf_exposure (Q : Ω → ℝ) (hQ : AEMeasurable Q μ) (h₀ : ∀ᵐ ω ∂μ, 0 ≤ Q ω)
    (η dark : NNReal) (z : ℝ) (hz : 0 ≤ z) :
    photocountPGF (backgroundPhotocountLaw Q hQ η dark) z =
      Real.exp ((dark : ℝ) * (z - 1)) * mgf Q μ ((η : ℝ) * (z - 1)) := by
  let R := fun ω => dark + η * Real.toNNReal (Q ω)
  have hR : AEMeasurable R μ := aemeasurable_const.add
    (aemeasurable_const.mul (continuous_real_toNNReal.measurable.comp_aemeasurable hQ))
  letI : IsProbabilityMeasure (μ.map R) := Measure.isProbabilityMeasure_map hR
  change photocountPGF (mixedPoissonMeasure (μ.map R)) z = _
  rw [mixedPoisson_pgf_energy _ z hz, integral_map hR (by fun_prop)]
  unfold mgf
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [h₀] with ω hω
  change Real.exp ((R ω : ℝ) * (z - 1)) = Real.exp ((dark : ℝ) * (z - 1)) *
    Real.exp (((η : ℝ) * (z - 1)) * Q ω)
  rw [← Real.exp_add]
  congr 1
  change ((↑(dark + η * Real.toNNReal (Q ω)) : ℝ) * (z - 1)) = _
  rw [NNReal.coe_add, NNReal.coe_mul, Real.coe_toNNReal _ hω]
  ring

/-- Math Workspace anchor: h-5b4b3fb2b4bd0e73.
Equation (16.2), with actual integrable exposure and factorial count moments
on a neighborhood of zero. -/
theorem backgroundPhotocount_factorialMGF_source (Q : Ω → ℝ) (hQ : AEMeasurable Q μ)
    (h₀ : ∀ᵐ ω ∂μ, 0 ≤ Q ω) (hInt : 0 ∈ interior (integrableExpSet Q μ)) (η dark : NNReal) :
    ∀ᶠ s : ℝ in 𝓝 0,
      Integrable (fun ω => Real.exp (((η : ℝ) * s) * Q ω)) μ ∧
      Integrable (fun k : ℕ => (1 + s) ^ k) (backgroundPhotocountLaw Q hQ η dark) ∧
      photocountPGF (backgroundPhotocountLaw Q hQ η dark) (1 + s) =
        Real.exp ((dark : ℝ) * s) * mgf Q μ ((η : ℝ) * s) := by
  have hScale : Tendsto (fun s : ℝ => (η : ℝ) * s) (𝓝 0) (𝓝 0) := by
    have hCont : Continuous (fun s : ℝ => (η : ℝ) * s) := by fun_prop
    simpa only [mul_zero] using (hCont.continuousAt (x := (0 : ℝ))).tendsto
  have hNear : ∀ᶠ s : ℝ in 𝓝 0, (-1 : ℝ) < s := Ioi_mem_nhds (by norm_num)
  filter_upwards [hScale.eventually (mem_interior_iff_mem_nhds.mp hInt), hNear] with s hs hNear
  have hExp : Integrable (fun ω => Real.exp (((η : ℝ) * s) * Q ω)) μ := hs
  have h := backgroundPhotocount_pgf_exposure Q hQ h₀ η dark (1 + s) (by linarith)
  rw [add_sub_cancel_left] at h
  refine ⟨hExp, ?_, h⟩
  by_contra hbad
  unfold photocountPGF at h
  rw [integral_undef hbad] at h
  exact (mul_pos (Real.exp_pos _) (mgf_pos hExp)).ne' h.symm

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] [IsProbabilityMeasure μ] in
theorem displaced_exposure_aeMeasurable {A : Ω → H} (hA : ProperHilbertGaussian μ A) (m : H) :
    AEMeasurable (fun ω => ‖m + A ω‖ ^ 2) μ :=
  (aestronglyMeasurable_const.add hA.memLp.aestronglyMeasurable).norm.aemeasurable.pow_const _

/-- Math Workspace anchor: h-5b4b3fb2b4bd0e73.
The finite-dimensional displaced Gaussian exposure in (16.2) has the needed
exponential integrability and the stated factorial generating function. -/
theorem displaced_backgroundPhotocount_factorialMGF_source {ι : Type*} [Fintype ι]
    (b : HilbertBasis ι ℂ H) {A : Ω → H} (hA : ProperHilbertGaussian μ A) (lam : ι → ℝ)
    (he : ∀ i, covariance μ A (b i) = (lam i : ℂ) • b i) (m : H) (η dark : NNReal) :
    let Q := fun ω => ‖m + A ω‖ ^ 2
    let ρ := backgroundPhotocountLaw Q (displaced_exposure_aeMeasurable hA m) η dark
    ∀ᶠ s : ℝ in 𝓝 0,
      Integrable (fun ω => Real.exp (((η : ℝ) * s) * Q ω)) μ ∧
      Integrable (fun k : ℕ => (1 + s) ^ k) ρ ∧
      photocountPGF ρ (1 + s) = Real.exp ((dark : ℝ) * s) * mgf Q μ ((η : ℝ) * s) :=
  backgroundPhotocount_factorialMGF_source _ (displaced_exposure_aeMeasurable hA m)
    (Eventually.of_forall fun _ => sq_nonneg _) (displaced_gaussian_exposure_integrableExpSet b hA lam he m) η dark

private theorem single_displaced_background_count_pgf (b : HilbertBasis Unit ℂ H)
    {A : Ω → H} (hA : ProperHilbertGaussian μ A) {lam : ℝ} (hlam : 0 < lam)
    (he : ∀ i, covariance μ A (b i) = (lam : ℂ) • b i) (m : H) (η dark : NNReal)
    (z : ℝ) (hz : z ∈ Icc (0 : ℝ) 1) :
    photocountPGF (backgroundPhotocountLaw (fun ω => ‖m + A ω‖ ^ 2) (displaced_exposure_aeMeasurable hA m) η dark) z =
      (1 - ((η : ℝ) * lam) * (z - 1))⁻¹ *
        Real.exp ((dark : ℝ) * (z - 1) + ((η : ℝ) * ‖m‖ ^ 2) * (z - 1) / (1 - ((η : ℝ) * lam) * (z - 1))) := by
  have hNorm := (hilbert_parseval_hasSum b m).tsum_eq
  rw [tsum_fintype, Fintype.sum_unique] at hNorm
  have hParam : (η : ℝ) * (z - 1) * lam < 1 := by
    apply lt_of_le_of_lt _ zero_lt_one
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos η.coe_nonneg (sub_nonpos.mpr hz.2)) hlam.le
  rw [backgroundPhotocount_pgf_exposure _ _ (Eventually.of_forall fun _ => sq_nonneg _) η dark z hz.1,
    displaced_gaussian_exposure_transform_spectral b hA (fun _ => lam) he m _ (fun _ => hParam)]
  rw [Fintype.prod_unique, Fintype.sum_unique, hNorm, mul_left_comm, ← Real.exp_add]
  have hDen : (η : ℝ) * (z - 1) * lam = (η : ℝ) * lam * (z - 1) := by ring
  rw [hDen]
  congr 3
  ring

/-- Math Workspace anchor: h-336c0a396c121392.
Math Workspace anchor: h-313488b30dcc7f61.
Exercise 16.2. The count distributions coincide exactly, although the actual
unscaled exposure means are five and five halves. -/
theorem single_displaced_photocount_scale_exercise (b : HilbertBasis Unit ℂ H)
    {A B : Ω → H} (hA : ProperHilbertGaussian μ A) (hB : ProperHilbertGaussian μ B)
    (heA : ∀ i, covariance μ A (b i) = (2 : ℂ) • b i) (heB : ∀ i, covariance μ B (b i) = (1 : ℂ) • b i)
    (m₁ m₂ : H) (hm₁ : ‖m₁‖ ^ 2 = 3) (hm₂ : ‖m₂‖ ^ 2 = 3 / 2) :
    let Q₁ := fun ω => ‖m₁ + A ω‖ ^ 2
    let Q₂ := fun ω => ‖m₂ + B ω‖ ^ 2
    backgroundPhotocountLaw Q₁ (displaced_exposure_aeMeasurable hA m₁) 1 0 =
      backgroundPhotocountLaw Q₂ (displaced_exposure_aeMeasurable hB m₂) 2 0 ∧
    (∫ ω, Q₁ ω ∂μ) = 5 ∧ (∫ ω, Q₂ ω ∂μ) = 5 / 2 := by
  have hMean₁ := (displaced_gaussian_exposure_mean_variance b hA (fun _ => 2) (by simpa using heA) m₁).1
  have hMean₂ := (displaced_gaussian_exposure_mean_variance b hB (fun _ => 1) (by simpa using heB) m₂).1
  norm_num [Fintype.sum_unique, hm₁] at hMean₁
  norm_num [Fintype.sum_unique, hm₂] at hMean₂
  refine ⟨?_, hMean₁, hMean₂⟩
  apply photocountPGF_determines
  intro z hz
  rw [single_displaced_background_count_pgf b hA (show (0 : ℝ) < 2 by norm_num) (by simpa using heA) m₁ 1 0 z hz,
    single_displaced_background_count_pgf b hB (show (0 : ℝ) < 1 by norm_num) (by simpa using heB) m₂ 2 0 z hz,
    hm₁, hm₂]
  norm_num

end MathLibrary.OpticalCoherence
